import Upper
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Pass from dyadic orders to the square-root scale, uniformly on (0,1]. -/

namespace P13

/-- The certificate degree is at most 4/√e for every 0 < e ≤ 1. -/
theorem upper_rate (e : ℝ) (he : 0 < e) (h1 : e ≤ 1) :
    ∃ n : ℕ, QM n (obj e) ∧ (n : ℝ)^2 * e ≤ 16 := by
  have hinv : 1 ≤ 1 / e := (le_div_iff₀ he).mpr (by rwa [one_mul])
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hinv (show (1:ℝ) < 2^2 by norm_num)
  rw [pow_succ] at hhi
  have hmin := (div_lt_iff₀ he).mp hhi
  have hmax := (le_div_iff₀ he).mp hlo
  have hcert : 1 ≤ 16 * (2:ℝ)^(2*k) * e := by
    rw [pow_mul]
    linarith only [hmin]
  refine ⟨2 * 2^k + 2, upper k e hcert, ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hD : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (4 * (2:ℝ)^k)^2 * e := by
      apply mul_le_mul_of_nonneg_right _ he.le
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hD]) 2
    _ = 16 * (((2:ℝ)^2)^k * e) := by
      rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
      ring
    _ ≤ 16 := by linarith only [hmax]

#print axioms upper_rate

end P13

