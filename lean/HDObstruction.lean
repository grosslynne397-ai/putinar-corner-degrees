import HDGap
import HDImage
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# A quadratic obstruction on an open family of inward directions

All linear and quadratic terms here are Taylor coefficients on straight
lines, with no differentiability assumptions to discharge. The quadratic
coefficient is half the second directional derivative. The cone is taken
in the full space of coefficient matrices with its usual finite-dimensional
topology.
-/

noncomputable section
namespace HD
open Polynomial P13.Jet
variable {ι τ : Type} [Fintype ι] [Fintype τ]

/-- A zero and a vanishing differential, in every direction. -/
def FlatAt (o : ι → ℝ) (p : Poly ι) : Prop :=
  MvPolynomial.eval o p = 0 ∧ ∀ v, (path o spike v p).coeff 1 = 0

/-- Positive semidefinite forms plus nonnegative multiples of the quadratic
parts of constraints whose value and differential both vanish. -/
def tangentCone (h : τ → Poly ι) (o : ι → ℝ) : Set (Mat ι) :=
  {A | Symm A ∧ ∃ B : Mat ι, Symm B ∧ Positive B ∧
     ∃ c : τ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ¬ FlatAt o (h i) → c i = 0) ∧
     ∀ v, form A v = form B v + ∑ i, c i * (path o spike v (h i)).coeff 2}

/-- Each ray must be feasible for a positive distance, and the first
coefficient is strictly positive at every active nonflat generator. -/
def Inward (h : τ → Poly ι) (o v : ι → ℝ) : Prop :=
  ∀ i, Near (path o spike v (h i)) ∧
    (MvPolynomial.eval o (h i) = 0 → ¬ FlatAt o (h i) →
      0 < (path o spike v (h i)).coeff 1)

namespace Obstruct

private def Quadratic (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ A : Mat ι, Symm A ∧ ∀ v, form A v = f v

variable {a b : (ι → ℝ) → ℝ}

private theorem Quadratic.congr (h : Quadratic a) (eq : ∀ v, a v = b v) : Quadratic b := by
  obtain ⟨A,hA,e⟩ := h
  exact ⟨A,hA,fun v => (e v).trans (eq v)⟩

private theorem Quadratic.zero : Quadratic (fun _ : ι → ℝ => 0) := by
  exact ⟨0,fun _ _ => rfl,fun v => by simp [form]⟩

private theorem Quadratic.add (h : Quadratic a) (g : Quadratic b) :
    Quadratic (fun v => a v+b v) := by
  obtain ⟨A,hA,ea⟩ := h
  obtain ⟨B,hB,eb⟩ := g
  refine ⟨A+B,fun i j => ?_,fun v => ?_⟩
  · simp only [Pi.add_apply,hA i j,hB i j]
  · rw [form_sum,ea,eb]

private theorem Quadratic.scale (h : Quadratic a) (c : ℝ) :
    Quadratic (fun v => c*a v) := by
  obtain ⟨A,hA,ea⟩ := h
  refine ⟨fun i j => c*A i j,fun i j => ?_,fun v => ?_⟩
  · simp only [hA i j]
  · rw [form_scale,ea]

private theorem Quadratic.all {f : τ → (ι → ℝ) → ℝ} (h : ∀ i, Quadratic (f i)) :
    Quadratic (fun v => ∑ i, f i v) := by
  classical
  suffices g : ∀ s : Finset τ, Quadratic (fun v => ∑ i ∈ s, f i v) from g _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Quadratic.zero (ι:=ι))
  | @insert i s hi ih =>
    exact ((h i).add ih).congr (fun v => by rw [Finset.sum_insert hi])

private theorem Quadratic.prod (u v : ι → ℝ) :
    Quadratic (fun w => (∑ i, u i*w i)*(∑ i, v i*w i)) := by
  let A : Mat ι := fun i j => u i*v j
  let B : Mat ι := fun i j => v i*u j
  refine ⟨fun i j => (1/2)*((A+B) i j),fun i j => ?_,fun w => ?_⟩
  · simp only [Pi.add_apply,A,B]
    ring
  · rw [form_scale,form_sum]
    unfold A B
    rw [prod_form,prod_form]
    ring

private theorem linearSq (o : ι → ℝ) (q : Poly ι) :
    Quadratic (fun v => ((path o spike v q).coeff 1)^2) := by
  obtain ⟨a,ha⟩ := path_linear o spike q
  exact (Quadratic.prod a a).congr (fun v => by rw [ha,sq])

private theorem quadraticJet (o : ι → ℝ) (p : Poly ι) :
    Quadratic (fun v => (path o spike v p).coeff 2) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact Quadratic.zero.congr (fun v => by simp)
  | add p q hp hq => exact (hp.add hq).congr (fun v => by simp)
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := path_linear o spike p
    obtain ⟨b,hb⟩ := path_linear o spike (MvPolynomial.X i)
    apply ((Quadratic.prod a b).add (hp.scale (o i))).congr
    intro v
    have z : (path o spike v (MvPolynomial.X i)).coeff 2 = 0 := by
      rw [path_X,coeff_add,coeff_C_mul]
      norm_num [coeff_X]
    rw [map_mul,mul2,z,path_zero o spike v (MvPolynomial.X i),MvPolynomial.eval_X,ha,hb]
    ring

private theorem visibleMatrix (h : τ → Poly ι) (o : ι → ℝ)
    (hpos : ∀ i, 0 ≤ MvPolynomial.eval o (h i))
    (η : τ → Type) [∀ i,Fintype (η i)] (q : ∀ i, η i → Poly ι) :
    ∃ A ∈ tangentCone h o, ∀ v, Inward h o v → form A v = visible h o spike q v := by
  classical
  let P := fun v : ι → ℝ =>
    ∑ i, MvPolynomial.eval o (h i) * ∑ j, ((path o spike v (q i j)).coeff 1)^2
  have hp : Quadratic P := by
    unfold P
    refine Quadratic.all (fun i => ?_)
    exact (Quadratic.all (fun j => linearSq o (q i j))).scale _
  obtain ⟨B,hB,eb⟩ := hp
  have hBP : Positive B := by
    intro v
    rw [eb]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hpos i) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  let c := fun i => if FlatAt o (h i) then ∑ j, (MvPolynomial.eval o (q i j))^2 else 0
  have hc (i) : 0 ≤ c i := by
    unfold c; split
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · exact le_rfl
  have hcz (i) (hi : ¬ FlatAt o (h i)) : c i = 0 := if_neg hi
  have hsum : Quadratic (fun v => P v + ∑ i, c i*(path o spike v (h i)).coeff 2) :=
    Quadratic.add ⟨B,hB,eb⟩ (Quadratic.all (fun i => (quadraticJet o (h i)).scale (c i)))
  obtain ⟨A,hA,ea⟩ := hsum
  refine ⟨A, ⟨hA,B,hB,hBP,c,hc,hcz,fun v => by rw [ea,eb]⟩,?_⟩
  intro v hv
  rw [ea]
  simp only [P,visible,path_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h0 : FlatAt o (h i)
  · rw [if_pos ⟨h0.1,h0.2 v⟩]
    unfold c
    rw [if_pos h0,mul_comm]
  · have g : ¬ (MvPolynomial.eval o (h i) = 0 ∧ (path o spike v (h i)).coeff 1 = 0) :=
      fun he => ((hv i).2 he.1 h0).ne' he.2
    rw [hcz i h0,zero_mul,if_neg g]

end Obstruct

/-- Existence of the symmetric matrix representing the quadratic jet. -/
theorem jetMatrix (o : ι → ℝ) (p : Poly ι) :
    ∃ A : Mat ι, Symm A ∧ ∀ v, form A v = (path o spike v p).coeff 2 :=
  Obstruct.quadraticJet o p

namespace Obstruct

private def pt (w : ι → ℝ) (r : ℝ) (i : ι) := w + r • spike i

private def grid (w : ι → ℝ) (r : ℝ) : Finset (ι → ℝ) := by
  classical
  exact insert w ((Finset.univ.image (pt w r)) ∪
    (Finset.univ.image (fun p : ι × ι => pt (pt w r p.1) r p.2)))

private lemma grid_subset {U : Set (ι → ℝ)} (hU : IsOpen U) {w : ι → ℝ} (hw : w ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ grid w r, v ∈ U := by
  classical
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp hU w hw
  let r := d/3
  have hr : 0 < r := by unfold r; positivity
  have hh (z : ι → ℝ) (i : ι) : dist (pt z r i) z ≤ r := by
    rw [dist_pi_le_iff hr.le]
    intro j
    simp only [pt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.dist_eq,spike]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨r,hr,?_⟩
  intro v hv
  rw [grid,Finset.mem_insert,Finset.mem_union] at hv
  rcases hv with rfl | h | h
  · exact hw
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    apply hb
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (hh w i) (by unfold r; linarith)
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    apply hb
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ (pt w r i) _) ?_
    exact lt_of_le_of_lt (add_le_add (hh (pt w r i) j) (hh w i))
      (by unfold r; linarith)

private lemma pairScaled (A : Mat ι) (r : ℝ) (i j : ι) :
    pairing A (r • spike i) (r • spike j) = r^2*A i j := by
  rw [← spike_pair A i j]
  simp only [pairing, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma gridEntry {A : Mat ι} (hs : Symm A) (w : ι → ℝ) (r : ℝ) (i j : ι) :
    form A (pt (pt w r i) r j) + form A w -
      form A (pt w r i) - form A (pt w r j) = 2*r^2*A i j := by
  unfold pt
  rw [form_plus, pair_add_left, pair_add_right, pairScaled, pairScaled, hs j i,
    form_plus A w (r • spike j)]
  ring

/-- Entrywise distance from a closed cone is detected by at most
1+n+n² evaluations, all in the prescribed open set. -/
theorem finiteWitness {U : Set (ι → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {K : Set (Mat ι)} {A : Mat ι} (hs : Symm A) (hout : A ∉ closure K) :
    ∃ W : Finset (ι → ℝ), (∀ v ∈ W, v ∈ U) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, Symm B →
        ¬ ∀ v ∈ W, |form A v - form B v| ≤ c := by
  classical
  obtain ⟨w,hw⟩ := hne
  obtain ⟨r,hr,hrw⟩ := grid_subset hU hw
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp
    (isClosed_closure (s:=K)).isOpen_compl A hout
  let c := r^2*d/4
  refine ⟨grid w r,hrw,c,by unfold c; positivity,?_⟩
  intro B hB hsB hclose
  apply hb (show B ∈ Metric.ball A d from ?_) (subset_closure hB)
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ?_ (show d/2 < d by linarith)
  rw [dist_pi_le_iff (by positivity : (0:ℝ) ≤ d/2)]
  intro i
  rw [dist_pi_le_iff (by positivity : (0:ℝ) ≤ d/2)]
  intro j
  rw [Real.dist_eq,abs_sub_comm,abs_le]
  have h0 := abs_le.mp (hclose w (by simp [grid]))
  have h1 (k : ι) := abs_le.mp (hclose (pt w r k) (by
    unfold grid
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))))
  have h2 := abs_le.mp (hclose (pt (pt w r i) r j) (by
    unfold grid
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))))
  have hi := h1 i
  have hj := h1 j
  unfold c at h0 h2 hi hj
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < 2*r^2 by positivity) <;>
    linarith only [h0.1,h0.2,hi.1,hi.2,hj.1,hj.2,h2.1,h2.2,gridEntry hs w r i j,
      gridEntry hsB w r i j]
end Obstruct

/-- Local obstruction for all finite lists of generators, including
higher-order active terms and any number of redundant generators.
An open set of strictly inward rays at the base point suffices. -/
theorem generalObstruction {h : τ → Poly ι} {o : ι → ℝ} {f t : Poly ι}
    (hOne : (1 : Poly ι) ∈ Set.range h)
    {U : Set (ι → ℝ)} (hop : IsOpen U) (hne : U.Nonempty)
    (hir : ∀ v ∈ U, Inward h o v)
    (hf : FlatAt o f) (ht : MvPolynomial.eval o t = 0)
    {A : Mat ι} (hs : Symm A) (ha : ∀ v, form A v = (path o spike v f).coeff 2)
    (hout : A ∉ closure (tangentCone h o)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (e δ : ℝ), 0 ≤ e → 0 ≤ δ →
      Cert (Set.range h) d (f + MvPolynomial.C e * t + MvPolynomial.C δ) →
      c < ((d:ℝ)+1)^2 * (e+Real.sqrt δ) := by
  classical
  have hpos (i : τ) : 0 ≤ MvPolynomial.eval o (h i) := by
    obtain ⟨w,hw⟩ := hne
    obtain ⟨b,hb,h⟩ := (hir w hw i).1
    have hr := h 0 le_rfl hb.le
    rwa [← coeff_zero_eq_eval_zero,path_zero] at hr
  obtain ⟨W,hw,r,hr,hgap⟩ := Obstruct.finiteWitness hop hne hs hout
  apply jetGap (V:=spike) hOne W _ r hr
  · intro η inst q hclose
    obtain ⟨B,hB,eB⟩ := Obstruct.visibleMatrix h o hpos η q
    apply hgap B hB hB.1
    intro v hv
    rw [ha v,eB v (hir v (hw v hv))]
    exact hclose v hv
  · intro v hv
    refine ⟨?_,by rw [path_zero,hf.1],hf.2 v,by rw [path_zero,ht]⟩
    intro i
    obtain ⟨near,g⟩ := hir v (hw v hv) i
    rw [path_zero]
    refine ⟨near,hpos i,?_⟩
    intro h0
    by_cases hi : FlatAt o (h i)
    · exact (hi.2 v).symm.le
    · exact (g h0 hi).le

#print axioms jetMatrix
#print axioms Obstruct.finiteWitness
#print axioms generalObstruction
end HD


