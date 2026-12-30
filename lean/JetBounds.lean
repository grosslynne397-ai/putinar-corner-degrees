import Extrapolate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp

/-!
# Dimension-free bounds for the first two jets of square multipliers

On an inward ray the weighted sums of squares are small away from the
endpoint. To extrapolate a norm bound without factors depending on the
number of squares we pair each polynomial with its own value at zero.
All estimates below are uniform in the finite indexing type.
-/

open Polynomial

noncomputable section
namespace P13.Jet

variable {ι : Type*} [Fintype ι] {N : ℕ} {b K : ℝ}

private lemma interval (hn : 1 ≤ N) (hb : 0 < b) :
    0 < b / (10*(N:ℝ)^2) ∧ b / (10*(N:ℝ)^2) < b ∧
    8*(N:ℝ)^2*(b / (10*(N:ℝ)^2) - 0) ≤ b - b / (10*(N:ℝ)^2) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  have h3 : b ≤ b * (N:ℝ)^2 := by simpa using mul_le_mul_of_nonneg_left h2 hb.le
  have h4 : 0 < (N:ℝ) := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [hb,h3]
  · rw [sub_zero, ← mul_div_assoc]
    field_simp
    nlinarith

/-- Endpoint control independent of the number of squares. -/
theorem endpoint (p : ι → ℝ[X]) (hn : 1 ≤ N) (hb : 0 < b)
    (hd : ∀ i, (p i).natDegree ≤ N)
    (h : ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).eval s)^2) ≤ K) :
    (∑ i, ((p i).coeff 0)^2) ≤ 4*K := by
  obtain ⟨ha,hab,hnear⟩ := interval hn hb
  have hK : 0 ≤ K := (Finset.sum_nonneg (fun i _ => sq_nonneg _)).trans (h b hab.le le_rfl)
  let R := ∑ i, C ((p i).eval 0) * p i
  have hR : R.natDegree ≤ N := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (hd i)
  have ev (s : ℝ) : R.eval s = ∑ i, (p i).eval 0 * (p i).eval s := by
    simp only [R, eval_finsetSum, eval_mul, eval_C]
  have ev0 : R.eval 0 = ∑ i, ((p i).eval 0)^2 := by simp only [ev,sq]
  have pos : 0 ≤ R.eval 0 := by rw [ev0]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have h' : |R.eval 0| ≤ 2*(R.eval 0/4+K) := by
    refine extrap hn hR hab ha.le hnear (by positivity) ?_
    intro s hs hs'
    have hu : ∑ i, (p i).eval 0 * (p i).eval s ≤
        ∑ i, (((p i).eval 0)^2/4 + ((p i).eval s)^2) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [sq_nonneg ((p i).eval 0 - 2*(p i).eval s)]
    have hl : ∑ i, -((p i).eval 0 * (p i).eval s) ≤
        ∑ i, (((p i).eval 0)^2/4 + ((p i).eval s)^2) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [sq_nonneg ((p i).eval 0 + 2*(p i).eval s)]
    rw [Finset.sum_add_distrib,← Finset.sum_div,← ev0,← ev] at hu
    rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_div,← ev0,← ev] at hl
    exact abs_le.mpr ⟨by linarith only [hl,h s hs hs'], by linarith only [hu,h s hs hs']⟩
  rw [abs_of_nonneg pos] at h'
  simp only [coeff_zero_eq_eval_zero]
  rw [← ev0]
  linarith only [h']

/-- First divided differences on the punctured interval. -/
private lemma divided (p : ι → ℝ[X]) {s : ℝ} (hs : 0 < s)
    (h0 : (∑ i, ((p i).coeff 0)^2) ≤ K*s^2)
    (h : (∑ i, ((p i).eval s)^2) ≤ K*s^2) :
    (∑ i, ((p i).divX.eval s)^2) ≤ 4*K := by
  have step (i : ι) : s*(p i).divX.eval s + (p i).coeff 0 = (p i).eval s := by
    have e := congrArg (Polynomial.eval s) (X_mul_divX_add (p i))
    simpa only [eval_add,eval_mul,eval_X,eval_C] using e
  have hsum : (∑ i, s^2*((p i).divX.eval s)^2) ≤
      ∑ i, 2 * (((p i).coeff 0)^2 + ((p i).eval s)^2) := by
    apply Finset.sum_le_sum
    intro i _
    rw [← step i]
    linarith only [sq_nonneg (s*(p i).divX.eval s + 2*(p i).coeff 0)]
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [h0,h,hsum]

private lemma divided_bounds (p : ι → ℝ[X]) (hn : 1 ≤ N) (hb : 0 < b)
    (hd : ∀ i, (p i).natDegree ≤ N)
    (h : ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).coeff 0)^2) ≤ K*s^2 ∧ (∑ i, ((p i).eval s)^2) ≤ K*s^2) :
    (∑ i, ((p i).coeff 1)^2) ≤ 16*K ∧
    ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).divX.eval s)^2) ≤ 4*K := by
  have ha := (interval hn hb).1
  have B (s : ℝ) (hs : b/(10*(N:ℝ)^2) ≤ s) (hs' : s ≤ b) :=
    divided p (ha.trans_le hs) (h s hs hs').1 (h s hs hs').2
  refine ⟨?_, B⟩
  have e := endpoint (fun i => (p i).divX) hn hb
    (fun i => natDegree_divX_le.trans (hd i)) B
  simpa only [coeff_divX, zero_add, ← mul_assoc, show (4:ℝ)*4=16 by norm_num] using e

/-- A uniform choice for the squared coefficient estimates in both regimes. -/
def cost (b K : ℝ) : ℝ := 16*((10/b)^2*K) + 256*(10/b)^4*K

theorem cost_nonneg (b : ℝ) (hK : 0 ≤ K) : 0 ≤ cost b K := by
  unfold cost; positivity

private lemma factor (hn : 1 ≤ N) (hb : 0 < b) (hb1 : b ≤ 1)
    {s : ℝ} (hs : b/(10*(N:ℝ)^2) ≤ s) :
    1 ≤ 10/b ∧ 1 ≤ (10/b)*s*(N:ℝ)^2 ∧ 1 ≤ (10/b)^2*s^2*(N:ℝ)^4 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have ht := (div_le_iff₀ (by positivity)).mp hs
  have g : 1 ≤ 10/b*s*(N:ℝ)^2 := by
    field_simp
    linarith
  refine ⟨(le_div_iff₀ hb).mpr (by linarith only [hb1]),g,?_⟩
  linarith only [one_le_pow₀ g (n:=2)]

/-- Bounds for the first two jets of an inactive square multiplier. -/
theorem inactive (p : ι → ℝ[X]) (hn : 1 ≤ N) (hb : 0 < b) (hb1 : b ≤ 1)
    (hK : 0 ≤ K) (hd : ∀ i, (p i).natDegree ≤ N)
    (hzero : (∑ i, ((p i).coeff 0)^2) ≤ K / (N:ℝ)^4)
    (h : ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).eval s)^2) ≤ K*s^2) :
    (∑ i, ((p i).coeff 1)^2) ≤ cost b K ∧
    (∑ i, ((p i).coeff 2)^2) ≤ cost b K * (N:ℝ)^4 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  let B := (10/b)^2*K
  have hB : 0 ≤ B := by unfold B; positivity
  have bound (s : ℝ) (hs : b/(10*(N:ℝ)^2) ≤ s) (hs' : s ≤ b) :
      (∑ i, ((p i).coeff 0)^2) ≤ B*s^2 ∧ (∑ i, ((p i).eval s)^2) ≤ B*s^2 := by
    obtain ⟨g,_,r⟩ := factor hn hb hb1 hs
    refine ⟨hzero.trans ((div_le_iff₀ (by positivity)).mpr ?_), (h s hs hs').trans ?_⟩
    · unfold B
      linarith only [mul_le_mul_of_nonneg_left r hK]
    · unfold B
      have g2 : 1 ≤ (10/b)^2 := one_le_pow₀ g
      linarith only [mul_le_mul_of_nonneg_right g2 (mul_nonneg hK (sq_nonneg s))]
  obtain ⟨h1,hh⟩ := divided_bounds p hn hb hd bound
  constructor
  · exact h1.trans (le_add_of_nonneg_right (by positivity))
  have bound2 (s : ℝ) (hs : b/(10*(N:ℝ)^2) ≤ s) (hs' : s ≤ b) :
      (∑ i, ((p i).divX.coeff 0)^2) ≤ (16*B*(10/b)^2*(N:ℝ)^4)*s^2 ∧
      (∑ i, ((p i).divX.eval s)^2) ≤ (16*B*(10/b)^2*(N:ℝ)^4)*s^2 := by
    have f := (factor hn hb hb1 hs).2.2
    have u := mul_le_mul_of_nonneg_left f hB
    simp only [coeff_divX,zero_add]
    constructor <;> linarith only [u,h1,hh s hs hs',hB]
  have h2 := (divided_bounds (fun i => (p i).divX) hn hb
    (fun i => natDegree_divX_le.trans (hd i)) bound2).1
  simp only [coeff_divX] at h2
  change (∑ i, ((p i).coeff 2)^2) ≤ 16*(16*B*(10/b)^2*(N:ℝ)^4) at h2
  unfold cost
  unfold B at h2 hB
  linarith only [h2,mul_nonneg hB (show 0 ≤ (N:ℝ)^4 by positivity)]

/-- First coefficient of an active square multiplier. -/
theorem active (p : ι → ℝ[X]) (hn : 1 ≤ N) (hb : 0 < b) (hb1 : b ≤ 1)
    (hK : 0 ≤ K) (hd : ∀ i, (p i).natDegree ≤ N)
    (hzero : (∑ i, ((p i).coeff 0)^2) ≤ K / (N:ℝ)^2)
    (h : ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).eval s)^2) ≤ K*s) :
    (∑ i, ((p i).coeff 1)^2) ≤ cost b K * (N:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  let B := (10/b)^2*K
  have bound (s : ℝ) (hs : b/(10*(N:ℝ)^2) ≤ s) (hs' : s ≤ b) :
      (∑ i, ((p i).coeff 0)^2) ≤ (B*(N:ℝ)^2)*s^2 ∧ (∑ i, ((p i).eval s)^2) ≤ (B*(N:ℝ)^2)*s^2 := by
    obtain ⟨g,q,r⟩ := factor hn hb hb1 hs
    have ps : 0 ≤ s := ((interval hn hb).1.trans_le hs).le
    refine ⟨hzero.trans ((div_le_iff₀ (by positivity)).mpr ?_), (h s hs hs').trans ?_⟩
    · unfold B
      linarith only [mul_le_mul_of_nonneg_left r hK]
    · unfold B
      have ge := one_le_mul_of_one_le_of_one_le g q
      linarith only [mul_le_mul_of_nonneg_right ge (mul_nonneg hK ps)]
  have h1 := (divided_bounds p hn hb hd bound).1
  unfold B at h1
  unfold cost
  linarith only [h1, show 0 ≤ (10/b)^4*K*(N:ℝ)^2 by positivity]


/-- The weighted constant, linear and quadratic coefficients when multiplying
a univariate polynomial by a sum of squares. -/
theorem mul0 (f g : ℝ[X]) : (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp only [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

theorem mul1 (f g : ℝ[X]) :
    (f*g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ (n:=0),
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

theorem mul2 (f g : ℝ[X]) :
    (f*g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 +
      f.coeff 2 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ (n:=1),
    Finset.Nat.sum_antidiagonal_succ (n:=0), Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

theorem quad0 (p : ι → ℝ[X]) :
    (∑ i, (p i)^2).coeff 0 = ∑ i, ((p i).coeff 0)^2 := by
  rw [finsetSum_coeff]
  simp only [sq,mul0]

theorem quad1 (p : ι → ℝ[X]) :
    (∑ i, (p i)^2).coeff 1 = 2 * ∑ i, (p i).coeff 0 * (p i).coeff 1 := by
  rw [finsetSum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq,mul1]
  ring

theorem quad2 (p : ι → ℝ[X]) :
    (∑ i, (p i)^2).coeff 2 = (∑ i, ((p i).coeff 1)^2) +
      2 * ∑ i, (p i).coeff 0 * (p i).coeff 2 := by
  rw [finsetSum_coeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq,mul2]
  ring

theorem quad1_sq (p : ι → ℝ[X]) :
    ((∑ i, (p i)^2).coeff 1)^2 ≤
      4 * (∑ i, ((p i).coeff 0)^2) * (∑ i, ((p i).coeff 1)^2) := by
  rw [quad1]
  linarith only [Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (p i).coeff 0) (fun i => (p i).coeff 1)]

theorem quad2_sq (p : ι → ℝ[X]) :
    ((∑ i, (p i)^2).coeff 2 - (∑ i, ((p i).coeff 1)^2))^2 ≤
      4 * (∑ i, ((p i).coeff 0)^2) * (∑ i, ((p i).coeff 2)^2) := by
  rw [quad2,add_sub_cancel_left]
  linarith only [Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (p i).coeff 0) (fun i => (p i).coeff 2)]

end P13.Jet

