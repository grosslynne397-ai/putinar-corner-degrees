import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.Linarith

/-!
A real polynomial bounded on [a,b] remains bounded within twice the same
bound a distance (b-a)/(8 n²) to the left. Only the zeroth derivative
case of the extremal property of Chebyshev polynomials is needed.
-/

open Polynomial Polynomial.Chebyshev

namespace P13

private noncomputable def chebVal (d : ℝ) (m : ℕ) : ℝ :=
  (T ℝ m).eval (1 + d)

private lemma cheb_step (d : ℝ) (k : ℕ) :
    chebVal d (k + 2) = 2 * (1 + d) * chebVal d (k + 1) - chebVal d k := by
  simp only [chebVal, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two,
    eval_sub, eval_mul, eval_ofNat, eval_X]

private lemma small_size {m : ℕ} {d : ℝ}
    (h : 4 * (m : ℝ) ^ 2 * d ≤ 1) (hd : 0 ≤ d) (hm : 1 ≤ m) :
    1 + 2 * d * m * ((m : ℝ) + 1) ≤ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have aux := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * d * m by positivity)
  linarith only [h, aux]

/-- Summing successive increments, each bounded by 4 d (m+1), controls
the growth of T_m up to the point at which the bound reaches 2. -/
private lemma small_cheb {d : ℝ} (hd : 0 ≤ d) (m : ℕ)
    (h : 4 * (m : ℝ) ^ 2 * d ≤ 1) :
    chebVal d m ≤ 1 + 2 * d * m * ((m : ℝ) + 1) ∧
    chebVal d (m + 1) - chebVal d m ≤ 4 * d * ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    simp only [chebVal, Nat.cast_zero, Nat.zero_add, Nat.cast_one, T_zero, T_one,
      eval_one, eval_X]
    constructor <;> linarith only [hd]
  | succ k ih =>
    have prev : 4 * (k : ℝ) ^ 2 * d ≤ 1 := by
      refine le_trans ?_ h
      gcongr
      omega
    obtain ⟨value, step⟩ := ih prev
    have next : chebVal d (k + 1) ≤ 1 + 2 * d * (k + 1 : ℕ) * ((↑(k + 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [value, step]
    have bound : chebVal d (k + 1) ≤ 2 := next.trans (small_size h hd (by omega))
    refine ⟨next, ?_⟩
    change chebVal d (k + 2) - chebVal d (k + 1) ≤ 4 * d * ((↑(k + 1 : ℕ) : ℝ) + 1)
    rw [cheb_step, Nat.cast_add, Nat.cast_one]
    linarith only [step, mul_le_mul_of_nonneg_left bound hd]

private lemma extremal_two {q : ℝ[X]} {n : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (hd : 0 ≤ d) (hnear : 4 * (n : ℝ)^2 * d ≤ 1)
    (hq : q.natDegree ≤ n)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ 1) :
    |q.eval (1 + d)| ≤ 2 := by
  have hT : chebVal d n ≤ 2 :=
    (small_cheb hd n hnear).1.trans (small_size hnear hd hn)
  have hx : (1 : ℝ) ≤ 1 + d := le_add_of_nonneg_right hd
  have pointwise (f : ℝ[X]) (hf : f.natDegree ≤ n)
      (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1) :
      f.eval (1 + d) ≤ 2 := by
    have aux : f.eval (1 + d) ≤ chebVal d n :=
      eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx
        (degree_le_of_natDegree_le hf) hb
    exact aux.trans hT
  refine abs_le.mpr ⟨?_, pointwise q hq h⟩
  have lower := pointwise (-q) (by simpa using hq) (by
    intro x hmem
    simpa using h x hmem)
  rw [eval_neg] at lower
  exact neg_le.mp lower

/-- Extrapolation from a closed interval across a short left extension. -/
theorem extrap {p : Polynomial ℝ} {n : ℕ} {a b z M : ℝ}
    (hn : 1 ≤ n) (hd : p.natDegree ≤ n) (hab : a < b) (hz : z ≤ a)
    (hnear : 8 * (n:ℝ)^2 * (a-z) ≤ b-a) (hm : 0 ≤ M)
    (h : ∀ t : ℝ, a ≤ t → t ≤ b → |p.eval t| ≤ M) : |p.eval z| ≤ 2*M := by
  -- A strict intermediate bound avoids dividing by M in the zero case.
  by_contra! hbad
  let K : ℝ := (|p.eval z| + 2 * M) / 4
  have hK : 0 < K := by dsimp [K]; linarith
  have hMK : M ≤ K := by dsimp [K]; linarith
  have hlen : 0 < b - a := sub_pos.mpr hab
  let d : ℝ := 2 * (a - z) / (b - a)
  have hdn : 0 ≤ d := div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hz)) hlen.le
  have hn' : 4 * (n : ℝ)^2 * d ≤ 1 := by
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ hlen]
    linarith only [hnear]
  let L : ℝ[X] := C ((a+b)/2) - C ((b-a)/2) * X
  let q : ℝ[X] := C K⁻¹ * p.comp L
  have hL : L.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hq : q.natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    exact (Nat.mul_le_mul hd hL).trans (by simp)
  have ev (t : ℝ) : |q.eval t| = |p.eval ((a+b)/2 - (b-a)/2 * t)| / K := by
    simp only [q, L, eval_mul, eval_C, eval_comp, eval_sub, eval_X, abs_mul, abs_inv,
      abs_of_pos hK, div_eq_inv_mul]
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |q.eval t| ≤ 1 := by
    rw [ev, div_le_iff₀ hK, one_mul]
    apply le_trans _ hMK
    apply h
    · linarith only [mul_le_mul_of_nonneg_left ht.2 hlen.le]
    · linarith only [mul_le_mul_of_nonneg_left ht.1 hlen.le]
  have h2 := extremal_two hn hdn hn' hq hb
  have hz' : (a+b)/2 - (b-a)/2 * (1+d) = z := by
    have aux : (b-a) * d = 2 * (a-z) := mul_div_cancel₀ _ hlen.ne'
    linarith only [aux]
  rw [ev, hz', div_le_iff₀ hK] at h2
  dsimp [K] at h2
  linarith only [h2, hbad]

end P13

