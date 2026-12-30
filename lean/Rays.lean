import Base
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Evaluation and restriction of a bivariate real polynomial to a ray. -/
noncomputable section
namespace P13

open Polynomial

def valAt (a b : ℝ) : R →+* ℝ :=
  MvPolynomial.eval fun i => if i = 0 then a else b

@[simp] theorem valAt_x (a b : ℝ) : valAt a b x = a := by
  simp [valAt, x]

@[simp] theorem valAt_y (a b : ℝ) : valAt a b y = b := by
  simp [valAt, y]

@[simp] theorem valAt_C (a b c : ℝ) : valAt a b (MvPolynomial.C c) = c := by
  simp [valAt]

def ray (p : R) (a b : ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom C (fun i => C (if i = 0 then a else b) * X) p

theorem ray_eval (p : R) (a b t : ℝ) :
    (ray p a b).eval t = valAt (a*t) (b*t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add p q hp hq =>
    unfold ray at *
    rw [map_add, eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    unfold ray at *
    rw [map_mul, eval_mul, hp, MvPolynomial.eval₂Hom_X', eval_mul, eval_C, eval_X,
      map_mul]
    by_cases hi : i = 0 <;> simp [valAt, hi]

theorem ray_deg (p : R) (a b : ℝ) : (ray p a b).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  unfold ray
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (natDegree_C_mul_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  unfold Finsupp.prod Finsupp.sum
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine natDegree_pow_le.trans ?_
  have hx : (C (if i = 0 then a else b) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ hx).trans (Nat.mul_one _).le

private lemma ray_mul_X (p : R) (i : Fin 2) (a b : ℝ) :
    (ray (p * MvPolynomial.X i) a b).coeff 1 =
      valAt 0 0 p * (if i = 0 then a else b) := by
  have hx : ray (p * MvPolynomial.X i) a b =
      ray p a b * C (if i = 0 then a else b) * X := by
    rw [mul_assoc]
    simp only [ray, map_mul, MvPolynomial.eval₂Hom_X']
  rw [hx, coeff_mul_X _ 0, coeff_mul_C, coeff_zero_eq_eval_zero, ray_eval, mul_zero, mul_zero]

theorem ray_linear (p : R) :
    (ray p 1 1).coeff 1 = (ray p 1 0).coeff 1 + (ray p 0 1).coeff 1 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add p q hp hq =>
    simp only [ray, map_add, coeff_add] at *
    linarith only [hp, hq]
  | mul_X p i _ =>
    by_cases hi : i = 0 <;> simp [ray_mul_X, hi]

end P13

