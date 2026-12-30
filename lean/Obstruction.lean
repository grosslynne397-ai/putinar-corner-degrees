import Extrapolate
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FieldSimp

/-! The three-ray lower bound. The two axial polynomials and the diagonal
polynomial are constrained by the same positive semidefinite quadratic jet.
No derivative inequality or bound on the number of squares is assumed. -/
open Polynomial
namespace P13
theorem eval_step (p : ℝ[X]) (t : ℝ) :
    t * p.divX.eval t + p.eval 0 = p.eval t := by
  have h := congrArg (Polynomial.eval t) (X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] using h

private theorem val_bound {q : ℝ[X]} {M s : ℝ}
    (hs : 0 < s) (hl : 0 ≤ s^2*q.eval s)
    (hu : s^2*q.eval s ≤ s^2*M) : |q.eval s| ≤ M := by
  have h0 := nonneg_of_mul_nonneg_right hl (sq_pos_of_pos hs)
  rw [abs_of_nonneg h0]
  exact le_of_mul_le_mul_left hu (sq_pos_of_pos hs)

theorem obstruction {n : ℕ} {e : ℝ} (hn : 1 ≤ n)
    (a b c : ℝ[X]) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n)
    (hjet : c.eval 0 ≤ 2 * a.eval 0 + 2 * b.eval 0)
    (hax : ∀ s : ℝ, 0 < s → s ≤ 1/100 → 0 ≤ s^2*a.eval s ∧ s^2*a.eval s ≤ s^3 + e*s)
    (hay : ∀ s : ℝ, 0 < s → s ≤ 1/100 → 0 ≤ s^2*b.eval s ∧ s^2*b.eval s ≤ s^3 + e*s)
    (hdi : ∀ s : ℝ, 0 < s → s ≤ 1/100 →
      0 ≤ s^2*c.eval s ∧ s^2*c.eval s ≤ s^2+2*s^3+2*e*s)
    (hneg : ∀ s : ℝ, s < 0 → s^2+2*s^3+2*e*s ≤ s^2*c.eval s) :
    1 < 10240000 * (n : ℝ)^2 * e := by
  by_contra! bad
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  let d := 1 / (10000*(n:ℝ)^2)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : 10000*(n:ℝ)^2*d = 1 := by
    unfold d
    exact mul_one_div_cancel (by positivity)
  have hd2 : d ≤ 1/10000 := by nlinarith only [hd1,mul_le_mul_of_nonneg_right hn2 hd.le]
  have he : e ≤ d/1024 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10000 * (n:ℝ)^2 by positivity)
    linarith only [bad,hd1]
  have hi : d < 1/100 := by linarith
  have hn0 : 8*(n:ℝ)^2*(d-0) ≤ 1/100 - d := by linarith only [hd1,hd2]
  have axis (q : ℝ[X]) (hq : q.natDegree ≤ n)
      (h : ∀ s : ℝ, 0 < s → s ≤ 1/100 → 0 ≤ s^2*q.eval s ∧ s^2*q.eval s ≤ s^3 + e*s) :
      q.eval 0 ≤ 1/32 := by
    have bd : |q.eval 0| ≤ 2*(1/64) := by
      apply extrap hn hq hi hd.le hn0 (by norm_num)
      intro s ds hs
      have p := hd.trans_le ds
      obtain ⟨l,u⟩ := h s p hs
      apply val_bound p l
      have f : e ≤ s/1024 := by linarith only [he,ds]
      linarith only [u,mul_le_mul_of_nonneg_right f p.le,
        mul_le_mul_of_nonneg_right hs (sq_nonneg s),sq_nonneg s]
    linarith [le_abs_self (q.eval 0)]
  have h0 : c.eval 0 ≤ 1/8 := by linarith only [hjet,axis a ha hax,axis b hb hay]
  have bound (s : ℝ) (ds : d ≤ s) (hs : s ≤ 1/100) : |c.eval s| ≤ 2 := by
    have p := hd.trans_le ds
    obtain ⟨l,u⟩ := hdi s p hs
    apply val_bound p l
    have f : e ≤ s/1024 := by linarith only [he,ds]
    linarith only [u,mul_le_mul_of_nonneg_right f p.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg s),sq_nonneg s]
  have hz := extrap hn hc hi hd.le hn0 (by norm_num : (0:ℝ) ≤ 2) bound
  have hh : 8 * (n:ℝ)^2 * (d - (-d/32)) ≤ 1/100-d := by linarith only [hd1,hd2]
  have hext : |c.divX.eval (-d/32)| ≤ 2 * (6/d) := by
    apply extrap hn (natDegree_divX_le.trans hc) hi (by linarith) hh (by positivity)
    intro s ds hs
    rw [le_div_iff₀ hd]
    have p := hd.trans_le ds
    have m : |s*c.divX.eval s| ≤ 6 := by
      rw [abs_le] at hz ⊢
      have h := abs_le.mp (bound s ds hs)
      constructor <;> linarith only [h.1,h.2,hz.1,hz.2,eval_step c s]
    rw [abs_mul, abs_of_pos p] at m
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right ds (abs_nonneg _)) m
  have hc0 : c.eval (-d/32) ≤ 1/2 := by
    rw [← mul_div_assoc,le_div_iff₀ hd] at hext
    have haux := mul_le_mul_of_nonneg_right (neg_le_abs (c.divX.eval (-d/32))) hd.le
    linarith only [hext,haux,eval_step c (-d/32),h0]
  have hsq : 0 < d^2 := sq_pos_of_pos hd
  have hu := mul_le_mul_of_nonneg_left hc0 (sq_nonneg (-d/32))
  have hl := hneg (-d/32) (by linarith)
  linarith only [hl,hu,mul_le_mul_of_nonneg_right he hd.le,
    mul_le_mul_of_nonneg_right hd2 hsq.le,hsq]
end P13

