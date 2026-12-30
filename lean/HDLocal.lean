import JetData
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial
namespace HD
variable {ι : Type} [Fintype ι]

lemma commonUpper (v : ι → ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i, v i ≤ C := by
  refine ⟨1+∑ i, |v i|, le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _)), ?_⟩
  intro i
  have z : |v i| ≤ ∑ j, |v j| :=
    Finset.single_le_sum (f:=fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (v i)]

lemma commonPos (v : ι → ℝ) (h : ∀ i, 0 < v i) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ i, d ≤ v i := by
  obtain ⟨C,h1,hu⟩ := commonUpper (fun i => 1/v i)
  have cp : 0 < C := by linarith
  refine ⟨1/C,by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h1 |>.trans (by norm_num),?_⟩
  intro i
  rw [div_le_iff₀ cp, mul_comm]
  exact (div_le_iff₀ (h i)).mp (hu i)

lemma boundUnit (p : ℝ[X]) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |p.eval s| ≤ K := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨|c|+1,by positivity, fun s _ _ => ?_⟩
    rw [eval_C]; linarith
  | add p q ip iq =>
    obtain ⟨a,ha,pa⟩ := ip
    obtain ⟨b,hb,pb⟩ := iq
    refine ⟨a+b,by positivity,fun s l r => ?_⟩
    rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (pa s l r) (pb s l r))
  | monomial n c _ =>
    refine ⟨|c|+1,by positivity,fun s l r => ?_⟩
    rw [eval_mul,eval_pow,eval_C,eval_X,abs_mul,abs_pow,abs_of_nonneg l]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ l r)).trans (by linarith)

lemma stepDiv (p : ℝ[X]) (s : ℝ) : s * p.divX.eval s + p.coeff 0 = p.eval s := by
  simpa only [eval_add,eval_mul,eval_C,eval_X] using
    congrArg (Polynomial.eval s) (X_mul_divX_add p)

lemma nearPos (p : ℝ[X]) (hp : 0 < p.coeff 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, 0 ≤ s → s ≤ b → p.coeff 0/2 ≤ p.eval s := by
  obtain ⟨M,hm,hu⟩ := boundUnit p.divX
  refine ⟨min 1 (p.coeff 0 / 2 / M),by positivity,fun s hs h => ?_⟩
  have hu' := (abs_le.mp (hu s hs (le_min_iff.mp h).1)).1
  linarith only [stepDiv p s,mul_le_mul_of_nonneg_left hu' hs,
    (le_div_iff₀ hm).mp (le_min_iff.mp h).2]

def Strong (p : ℝ[X]) (b K : ℝ) : Prop :=
  (0 < p.coeff 0 → ∀ s : ℝ, 0 ≤ s → s ≤ b → 1 ≤ K*p.eval s) ∧
  (p.coeff 0 = 0 → 0 < p.coeff 1 → (1 ≤ K*p.coeff 1 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ b → s ≤ K*p.eval s)) ∧
  ∀ i, i ≤ 2 → |p.coeff i| ≤ K

lemma singleStrong (p : ℝ[X]) : ∃ b K : ℝ, 0 < b ∧ 1 ≤ K ∧ Strong p b K := by
  let B := |p.coeff 0| + |p.coeff 1| + |p.coeff 2| + 1
  have hb : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg (p.coeff 0),abs_nonneg (p.coeff 1),abs_nonneg (p.coeff 2)]
  have aux : ∀ K, B ≤ K → ∀ i : ℕ, i ≤ 2 → |p.coeff i| ≤ K := by
    intro K hk i hi
    dsimp [B] at hk
    have o : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases o with rfl|rfl|rfl <;> linarith [abs_nonneg (p.coeff 0),abs_nonneg (p.coeff 1),abs_nonneg (p.coeff 2)]
  by_cases p0 : 0 < p.coeff 0
  · obtain ⟨b,h,lo⟩ := nearPos p p0
    let K := max B (2/p.coeff 0)
    have bk : B ≤ K := le_max_left _ _
    have kp : 0 ≤ K := by linarith
    refine ⟨b,K,h,hb.trans bk,fun _ s hs h' => ?_,fun he => (p0.ne' he).elim,aux K bk⟩
    have hh := (div_le_iff₀ p0).mp (show 2/p.coeff 0 ≤ K from le_max_right _ _)
    linarith only [hh,mul_le_mul_of_nonneg_left (lo s hs h') kp]
  by_cases p1 : 0 < p.coeff 1
  · obtain ⟨b,h,lo⟩ := nearPos p.divX (by simpa [coeff_divX] using p1)
    let K := max B (2/p.coeff 1)
    have bk : B ≤ K := le_max_left _ _
    have kp : 0 ≤ K := by linarith
    have hh := (div_le_iff₀ p1).mp (show 2/p.coeff 1 ≤ K from le_max_right _ _)
    refine ⟨b,K,h,hb.trans bk,fun he => (p0 he).elim,fun eq _ => ⟨by linarith,?_⟩,aux K bk⟩
    intro s hs h'
    have hq := lo s hs h'
    rw [coeff_divX,zero_add] at hq
    have key : 1 ≤ K*p.divX.eval s := by linarith only [hh,mul_le_mul_of_nonneg_left hq kp]
    rw [← stepDiv,eq,add_zero,mul_left_comm]
    exact le_mul_of_one_le_right hs key
  exact ⟨1,B,one_pos,hb,fun he => (p0 he).elim,fun _ he => (p1 he).elim,aux B le_rfl⟩

theorem rayData (h : ι → ℝ[X]) (f T : ℝ[X]) (b : ℝ) (hb : 0 < b)
    (h0 : ∀ i, 0 ≤ (h i).coeff 0)
    (h1 : ∀ i, (h i).coeff 0 = 0 → 0 ≤ (h i).coeff 1)
    (pos : ∀ i s, 0 ≤ s → s ≤ b → 0 ≤ (h i).eval s)
    (f0 : f.coeff 0=0) (f1 : f.coeff 1=0) (t0 : T.coeff 0=0) :
    ∃ b K, P13.Jet.Data h f T b K := by
  choose d A hd hA hq using fun i => singleStrong (h i)
  obtain ⟨c,hc,hc1,cl⟩ := commonPos d hd
  obtain ⟨k,hk,kA⟩ := commonUpper A
  obtain ⟨fB,_,fb⟩ := boundUnit f.divX.divX
  obtain ⟨tB,_,tb⟩ := boundUnit T.divX
  let K := max (max (max k fB) tB) (max |T.coeff 1| |T.coeff 2|)
  have kk : k ≤ K := le_trans (le_max_left k fB) ((le_max_left _ tB).trans (le_max_left _ _))
  have ff : fB ≤ K := le_trans (le_max_right _ _) ((le_max_left _ tB).trans (le_max_left _ _))
  have tt : tB ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have le (i) : A i ≤ K := (kA i).trans kk
  refine ⟨min c b,K,lt_min hc hb,(min_le_left _ _).trans hc1,hk.trans kk,h0,h1,
    fun i s l r => pos i s l (r.trans (min_le_right _ _)),?_,?_,?_,?_,f0,f1,t0,
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    fun i j hj => ((hq i).2.2 j hj).trans (le i),?_⟩
  · intro i h' s l r
    exact ((hq i).1 h' s l ((r.trans (min_le_left _ _)).trans (cl i))).trans
      (mul_le_mul_of_nonneg_right (le i) (pos i s l (r.trans (min_le_right _ _))))
  · intro i h' h'' s l r
    exact ((hq i).2.1 h' h'').2 s l ((r.trans (min_le_left _ _)).trans (cl i)) |>.trans
      (mul_le_mul_of_nonneg_right (le i) (pos i s l (r.trans (min_le_right _ _))))
  · intro s l r
    rw [← stepDiv f, f0, add_zero,← stepDiv f.divX,coeff_divX,zero_add,f1,add_zero,
      ← mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((fb s l ((r.trans (min_le_left _ _)).trans hc1)).trans ff) (sq_nonneg _)
  · intro s l r
    rw [← stepDiv T, t0, add_zero,abs_mul,abs_of_nonneg l,mul_comm]
    exact mul_le_mul_of_nonneg_right ((tb s l ((r.trans (min_le_left _ _)).trans hc1)).trans tt) l
  · intro i h' h''
    exact ((hq i).2.1 h' h'').1.trans (mul_le_mul_of_nonneg_right (le i) h''.le)
end HD
