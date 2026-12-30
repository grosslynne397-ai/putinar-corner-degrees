import HDBase
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Separation of the cone of positive semidefinite forms plus allowed
edge terms, using finitely many evaluations in the open orthant. -/
noncomputable section
open Finset Set
namespace HD
variable {κ : Type} [Fintype κ]
abbrev Mat (κ : Type) := κ → κ → ℝ

def form (A : Mat κ) (v : κ → ℝ) : ℝ := ∑ i, ∑ j, A i j * v i * v j

def Symm (A : Mat κ) : Prop := ∀ i j, A i j = A j i
def Positive (A : Mat κ) : Prop := ∀ v, 0 ≤ form A v

def Matches (E : κ → κ → Prop) (A : Mat κ) (r : ℝ) (B : Mat κ) : Prop :=
  Symm B ∧ Positive B ∧ (∀ i j, B i j ≤ A i j + r) ∧
  (∀ i j, ¬ E i j → A i j ≤ B i j + r)

def InCone (E : κ → κ → Prop) (A : Mat κ) : Prop := ∃ B, Matches E A 0 B

def pairing (A : Mat κ) (u v : κ → ℝ) : ℝ := ∑ i, ∑ j, A i j * u i * v j

lemma pair_add_left (A : Mat κ) (u v w : κ → ℝ) :
    pairing A (u+v) w = pairing A u w + pairing A v w := by
  simp only [pairing,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma pair_add_right (A : Mat κ) (u v w : κ → ℝ) :
    pairing A w (u+v) = pairing A w u + pairing A w v := by
  simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma form_plus (A : Mat κ) (u v : κ → ℝ) :
    form A (u+v) = form A u + form A v + pairing A u v + pairing A v u := by
  change pairing A (u+v) (u+v) = pairing A u u + pairing A v v + pairing A u v + pairing A v u
  rw [pair_add_left,pair_add_right,pair_add_right]
  ring

lemma form_diff (A : Mat κ) (u v : κ → ℝ) :
    form A (u-v) = form A u + form A v - pairing A u v - pairing A v u := by
  simp only [form,pairing,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
  ring

open scoped Classical in
def spike (i : κ) : κ → ℝ := fun j => if j=i then 1 else 0

lemma spike_pair (A : Mat κ) (i j : κ) : pairing A (spike i) (spike j) = A i j := by
  classical
  simp [pairing, spike, mul_ite, Finset.sum_ite_eq']

lemma spike_form (A : Mat κ) (i : κ) : form A (spike i) = A i i :=
  spike_pair A i i

lemma gap {E : κ → κ → Prop} {A : Mat κ} (h : ¬ InCone E A) :
    ∃ r : ℝ, 0 < r ∧ ∀ B, ¬ Matches E A r B := by
  let D : Mat κ := fun i j => (A i i + A j j + 2)/2
  let S := Set.Icc (-D) D
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : Set (ℝ × S) := {x | Matches E A x.1 x.2.val}
  have closed : IsClosed F := by
    have proj (i j : κ) : Continuous (fun x : ℝ × S => x.2.val i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    unfold F Matches Symm Positive
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (proj i j) (proj j i)) ?_
    refine IsClosed.inter (isClosed_iInter fun v => isClosed_le continuous_const ?_) ?_
    · unfold form
      exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        ((proj i j).mul continuous_const).mul continuous_const))
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (proj i j) (continuous_const.add continuous_fst)) ?_
    exact isClosed_iInter (fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((proj i j).add continuous_fst))
  have pcl : IsClosed (Prod.fst '' F) := isClosedMap_fst_of_compactSpace F closed
  have hz : (0 : ℝ) ∈ (Prod.fst '' F)ᶜ := by
    rintro ⟨⟨r,B⟩,hb,he⟩
    change r = 0 at he
    subst r
    exact h ⟨B.val,hb⟩
  obtain ⟨d,hd,ball⟩ := Metric.isOpen_iff.mp pcl.isOpen_compl 0 hz
  let r := min (d/2) 1
  have rp : 0 < r := by unfold r; positivity
  have rl : r ≤ 1 := min_le_right _ _
  refine ⟨r,rp,fun B hb => ?_⟩
  have bounds : B ∈ S := by
    have bnd (i j : κ) : -D i j ≤ B i j ∧ B i j ≤ D i j := by
      have hi := hb.2.2.1 i i
      have hj := hb.2.2.1 j j
      have plus := hb.2.1 (spike i + spike j)
      have minus := hb.2.1 (spike i - spike j)
      rw [form_plus,spike_form,spike_form,spike_pair,spike_pair,hb.1 j i] at plus
      rw [form_diff,spike_form,spike_form,spike_pair,spike_pair,hb.1 j i] at minus
      unfold D
      constructor <;> linarith
    exact ⟨fun i j => (bnd i j).1, fun i j => (bnd i j).2⟩
  have rd : r ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rp]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ball rd ⟨(r,⟨B,bounds⟩),hb,rfl⟩

def baseVec (κ : Type) : κ → ℝ := fun _ => 1
def firstPt (i : κ) := baseVec κ + spike i
def secondPt (i j : κ) := firstPt i + spike j

lemma entry {A : Mat κ} (hs : Symm A) (i j : κ) :
    form A (secondPt i j) + form A (baseVec κ) -
      form A (firstPt i) - form A (firstPt j) = 2 * A i j := by
  rw [secondPt,form_plus,firstPt,firstPt,pair_add_left,pair_add_right,
    spike_pair,spike_pair,hs j i,form_plus A (baseVec κ) (spike j)]
  ring

def tests (κ : Type) [Fintype κ] : Finset (κ → ℝ) := by
  classical
  exact insert (baseVec κ) ((Finset.univ.image firstPt) ∪
    (Finset.univ.image (fun w : κ × κ => secondPt w.1 w.2)))

lemma test_pos {v : κ → ℝ} (hv : v ∈ tests κ) (i : κ) : 0 < v i := by
  classical
  simp only [tests,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hv
  rcases hv with rfl|⟨j,_,rfl⟩|⟨⟨j,k⟩,_,rfl⟩ <;>
    simp [secondPt,firstPt,baseVec,spike] <;> split_ifs <;> norm_num

theorem separation {A : Mat κ} {E : κ → κ → Prop} (hs : Symm A) (h : ¬ InCone E A) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : Mat κ, InCone E B → Symm B →
      ¬ ∀ v ∈ tests κ, |form A v - form B v| ≤ r := by
  classical
  obtain ⟨r,rp,hr⟩ := gap h
  refine ⟨r/2,by positivity,fun B ⟨P,hp⟩ hB hclose => hr P ⟨hp.1,hp.2.1,?_,?_⟩⟩
  all_goals
    intro i j
    have x0 := abs_le.mp (hclose (baseVec κ) (by simp [tests]))
    have xi := abs_le.mp (hclose (firstPt i) (by
      unfold tests
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))))
    have xj := abs_le.mp (hclose (firstPt j) (by
      unfold tests
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))))
    have xij := abs_le.mp (hclose (secondPt i j) (by
      unfold tests
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))))
    have err : |A i j - B i j| ≤ r := by
      rw [abs_le]
      constructor <;> linarith only [x0.1,x0.2,xi.1,xi.2,xj.1,xj.2,xij.1,xij.2,entry hs i j, entry hB i j]
  · linarith [(abs_le.mp err).2,(abs_le.mp err).1,hp.2.2.1 i j]
  · intro hij
    linarith [(abs_le.mp err).2,hp.2.2.2 i j hij]
end HD
