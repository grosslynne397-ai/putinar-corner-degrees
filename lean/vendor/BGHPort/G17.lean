-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G16Extra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Funext
import BGHPort.G11
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.MvPolynomial.Monad

-- Source module OptimalConvergenceRates.SlotLaurent2022.JacksonKernel
section
/-
  OptimalConvergenceRates/SlotLaurent2022/JacksonKernel.lean

  Jackson kernel coefficients, positivity, polynomial form, and quadrature reproducing identities.
-/






open Real Finset Set MvPolynomial

noncomputable section

namespace OptimalConvergenceRates

/-! ## Jackson kernel parameters -/

/-- θ_r = π / (r + 2), the Jackson kernel angle parameter -/
noncomputable def jacksonTheta (r : ℕ) : ℝ :=
  Real.pi / (r + 2 : ℝ)

/-- The Jackson coefficient `λ_k^r`.
    For k = 0 we set λ_0^r = 1.
    For 1 ≤ k ≤ r:
      λ_k^r = (1/(r+2)) · ((r+2-k) · cos(k·θ_r) + sin(k·θ_r)/sin(θ_r) · cos(θ_r))
    For k > r we set λ_k^r = 0. -/
noncomputable def jacksonCoeff (k r : ℕ) : ℝ :=
  if k = 0 then 1
  else if k ≤ r then
    let θ := jacksonTheta r
    (1 / (r + 2 : ℝ)) *
      ((r + 2 - k : ℝ) * Real.cos (k * θ) +
       Real.sin (k * θ) / Real.sin θ * Real.cos θ)
  else 0

/-- Multivariate Jackson coefficient: λ_κ^r = ∏_i λ_{κ_i}^r -/
noncomputable def jacksonCoeffMulti {n : ℕ} (κ : Fin n → ℕ) (r : ℕ) : ℝ :=
  ∏ i : Fin n, jacksonCoeff (κ i) r

/-! ## Jackson kernel as a real-valued function -/

/-- The univariate Jackson kernel as a function:
    K^ja_r(x,y) = 1 + 2 ∑_{k=1}^r λ_k^r T_k(x) T_k(y) -/
noncomputable def jacksonKernelUni (r : ℕ) (x y : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range r, jacksonCoeff (k + 1) r *
    (chebyshevT (k + 1)).eval x *
    (chebyshevT (k + 1)).eval y

/-! ## Helper lemmas about `jacksonTheta` -/

private lemma r_plus_two_pos (r : ℕ) : (0 : ℝ) < (r : ℝ) + 2 := by positivity

private lemma jacksonTheta_pos (r : ℕ) : 0 < jacksonTheta r := by
  unfold jacksonTheta
  exact div_pos pi_pos (r_plus_two_pos r)

private lemma jacksonTheta_lt_pi (r : ℕ) : jacksonTheta r < π := by
  unfold jacksonTheta
  rw [div_lt_iff₀ (r_plus_two_pos r)]
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith [pi_pos]

private lemma sin_jacksonTheta_pos (r : ℕ) : 0 < Real.sin (jacksonTheta r) :=
  sin_pos_of_pos_of_lt_pi (jacksonTheta_pos r) (jacksonTheta_lt_pi r)

private lemma jacksonTheta_le_pi_div_two (r : ℕ) : jacksonTheta r ≤ π / 2 := by
  unfold jacksonTheta
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h2 : (0 : ℝ) < (r : ℝ) + 2 := by linarith
  rw [div_le_div_iff₀ h2 (show (0:ℝ) < 2 from by positivity)]
  nlinarith [pi_pos]

private lemma cos_jacksonTheta_nonneg (r : ℕ) : 0 ≤ Real.cos (jacksonTheta r) := by
  apply cos_nonneg_of_mem_Icc
  exact ⟨by linarith [jacksonTheta_pos r, pi_pos], jacksonTheta_le_pi_div_two r⟩

/-! ## Spectral factorization definitions for nonnegativity proof -/

/-- G(t) = 1/2 + ∑_{k=1}^r λ_k cos(kt), the half-kernel in angle space. -/
noncomputable def jacksonG (r : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + ∑ k ∈ Finset.range r, jacksonCoeff (k + 1) r * Real.cos ((k + 1) * t)

/-- Spectral factor coefficient c_k = sin((k+1)·θ_r). -/
noncomputable def jacksonC (r : ℕ) (k : ℕ) : ℝ :=
  Real.sin ((k + 1) * jacksonTheta r)

/-- Cosine component A(t) = ∑_{k=0}^r c_k cos(kt). -/
noncomputable def jacksonA (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), jacksonC r k * Real.cos (k * t)

/-- Sine component B(t) = ∑_{k=0}^r c_k sin(kt). -/
noncomputable def jacksonB (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), jacksonC r k * Real.sin (k * t)

/-! ## Additional helper lemmas for Jackson coefficient positivity -/

/-- For `0 < a < b ≤ π`, `sin` is strictly concave on `[0, π]` with `sin 0 = 0`, so
    `sin(a)/a > sin(b)/b`, equivalently `b * sin a > a * sin b`. -/
private lemma mul_sin_gt_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π) :
    a * Real.sin b < b * Real.sin a := by
  -- From strict concavity: sin(t*b) > t*sin(b) for t = a/b ∈ (0,1)
  -- i.e., sin(a) > (a/b)*sin(b), i.e., b*sin(a) > a*sin(b)
  have hb_pos : (0 : ℝ) < b := lt_trans ha hab
  have hab_ratio : a / b < 1 := (div_lt_one hb_pos).mpr hab
  have ha_ratio : 0 < a / b := div_pos ha hb_pos
  have hb_ratio : 0 < 1 - a / b := by linarith
  have hsum : a / b + (1 - a / b) = 1 := by ring
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_refl _, pi_pos.le⟩
  have hb_mem : b ∈ Set.Icc 0 π := ⟨hb_pos.le, hb⟩
  have hne : b ≠ 0 := ne_of_gt hb_pos
  -- Apply strict concavity: (a/b) * sin(b) + (1 - a/b) * sin(0) < sin((a/b)*b + (1-a/b)*0)
  have hsc := strictConcaveOn_sin_Icc.2 hb_mem h0_mem hne ha_ratio hb_ratio hsum
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, div_mul_cancel₀ _ hne] at hsc
  -- hsc : a/b * sin(b) < sin(a)
  have := (div_lt_iff₀ hb_pos).mp (by rwa [div_mul_eq_mul_div] at hsc)
  linarith

/-! ## Proposition 3: Key properties of the Jackson kernel -/

/-! ### Step 1: Kernel decomposition K(cos α, cos β) = G(α-β) + G(α+β) -/

private lemma jacksonKernelUni_eq_trig (r : ℕ) (α β : ℝ) :
    jacksonKernelUni r (Real.cos α) (Real.cos β) =
    jacksonG r (α - β) + jacksonG r (α + β) := by
  unfold jacksonKernelUni jacksonG
  simp_rw [chebyshevT_cos]
  -- Each term: 2 * λ_k * cos(kα) * cos(kβ) = λ_k * (cos(k(α-β)) + cos(k(α+β)))
  have hterm : ∀ k ∈ Finset.range r,
      2 * (jacksonCoeff (k + 1) r * Real.cos ((↑k + 1) * α) *
        Real.cos ((↑k + 1) * β)) =
      jacksonCoeff (k + 1) r * Real.cos ((↑k + 1) * (α - β)) +
      jacksonCoeff (k + 1) r * Real.cos ((↑k + 1) * (α + β)) := by
    intro k _
    have h := Real.two_mul_cos_mul_cos ((↑k + 1) * α) ((↑k + 1) * β)
    have h1 : (↑k + 1) * α - (↑k + 1) * β = (↑k + 1) * (α - β) := by ring
    have h2 : (↑k + 1) * α + (↑k + 1) * β = (↑k + 1) * (α + β) := by ring
    rw [h1, h2] at h
    -- h : 2 * cos(A) * cos(B) = cos(C) + cos(D)
    -- goal: 2 * (λ * cos(A) * cos(B)) = λ * cos(C) + λ * cos(D)
    have : 2 * (jacksonCoeff (k + 1) r * Real.cos ((↑k + 1) * α) *
        Real.cos ((↑k + 1) * β)) =
      jacksonCoeff (k + 1) r * (2 * Real.cos ((↑k + 1) * α) * Real.cos ((↑k + 1) * β)) := by ring
    rw [this, h]; ring
  -- Distribute 2 * Σ into Σ (2 * ...)
  simp_rw [Finset.mul_sum]
  -- Now use hterm: need to match the right cast pattern
  have hterm' : ∀ k ∈ Finset.range r,
      2 * (jacksonCoeff (k + 1) r * Real.cos (↑(k + 1) * α) *
        Real.cos (↑(k + 1) * β)) =
      jacksonCoeff (k + 1) r * Real.cos (↑(k + 1) * (α - β)) +
      jacksonCoeff (k + 1) r * Real.cos (↑(k + 1) * (α + β)) := by
    intro k hk
    have h := Real.two_mul_cos_mul_cos (↑(k + 1) * α) (↑(k + 1) * β)
    have h1 : ↑(k + 1) * α - ↑(k + 1) * β = ↑(k + 1) * (α - β) := by ring
    have h2 : ↑(k + 1) * α + ↑(k + 1) * β = ↑(k + 1) * (α + β) := by ring
    rw [h1, h2] at h
    have : 2 * (jacksonCoeff (k + 1) r * Real.cos (↑(k + 1) * α) *
        Real.cos (↑(k + 1) * β)) =
      jacksonCoeff (k + 1) r * (2 * Real.cos (↑(k + 1) * α) * Real.cos (↑(k + 1) * β)) := by ring
    rw [this, h]; ring
  rw [Finset.sum_congr rfl hterm']
  simp only [Finset.sum_add_distrib]
  -- The goal now is: 1 + (∑...) + (∑...) = (1/2 + ∑...) + (1/2 + ∑...)
  norm_num
  ring

/-! ### Step 2: Trigonometric sum helpers -/

/-- Roots-of-unity cosine sum: Σ_{j=0}^{N-2} cos(2(j+1)π/N) = -1 for N ≥ 2.
    Proved by telescoping with 2sin(π/N). -/
private lemma cos_sum_eq_neg_one (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.range (N - 1),
      Real.cos (2 * (↑j + 1) * Real.pi / ↑N) = -1 := by
  have hN_pos : (0 : ℝ) < ↑N := by positivity
  have hN_ne : (↑N : ℝ) ≠ 0 := ne_of_gt hN_pos
  -- sin(π/N) > 0 since 0 < π/N < π
  have hα_pos : 0 < Real.pi / ↑N := div_pos Real.pi_pos hN_pos
  have hα_lt_pi : Real.pi / ↑N < Real.pi := by
    have : (1 : ℝ) < ↑N := by exact_mod_cast (show 1 < N by omega)
    rw [div_lt_iff₀ hN_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / ↑N) :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  -- Suffices: 2·sin(π/N)·S = -2·sin(π/N), then S = -1
  suffices hkey : 2 * Real.sin (Real.pi / ↑N) *
      ∑ j ∈ Finset.range (N - 1),
        Real.cos (2 * (↑j + 1) * Real.pi / ↑N) =
      -(2 * Real.sin (Real.pi / ↑N)) by
    have h2sin_ne : (2 * Real.sin (Real.pi / ↑N)) ≠ 0 := by positivity
    have hmul : (2 * Real.sin (Real.pi / ↑N)) *
        (∑ j ∈ Finset.range (N - 1),
          Real.cos (2 * (↑j + 1) * Real.pi / ↑N)) =
      (2 * Real.sin (Real.pi / ↑N)) * (-1) := by linarith
    exact mul_left_cancel₀ h2sin_ne hmul
  rw [Finset.mul_sum]
  -- Each term telescopes via 2sin(B)cos(A) = sin(A+B) - sin(A-B)
  have hterm : ∀ j ∈ Finset.range (N - 1),
      2 * Real.sin (Real.pi / ↑N) * Real.cos (2 * (↑j + 1) * Real.pi / ↑N) =
      Real.sin ((2 * ↑j + 3) * Real.pi / ↑N) -
        Real.sin ((2 * ↑j + 1) * Real.pi / ↑N) := by
    intro j _
    have h := Real.sin_add (2 * (↑j + 1) * Real.pi / ↑N) (Real.pi / ↑N)
    have h' := Real.sin_sub (2 * (↑j + 1) * Real.pi / ↑N) (Real.pi / ↑N)
    have heq_add : 2 * (↑j + 1) * Real.pi / ↑N + Real.pi / ↑N =
        (2 * ↑j + 3) * Real.pi / ↑N := by field_simp; ring
    have heq_sub : 2 * (↑j + 1) * Real.pi / ↑N - Real.pi / ↑N =
        (2 * ↑j + 1) * Real.pi / ↑N := by field_simp; ring
    rw [heq_add] at h; rw [heq_sub] at h'; linarith
  rw [Finset.sum_congr rfl hterm]
  -- Telescope by induction
  have htel : ∀ p : ℕ, ∑ j ∈ Finset.range p,
      (Real.sin ((2 * ↑j + 3) * Real.pi / ↑N) -
       Real.sin ((2 * ↑j + 1) * Real.pi / ↑N)) =
      Real.sin ((2 * ↑p + 1) * Real.pi / ↑N) -
        Real.sin (Real.pi / ↑N) := by
    intro p; induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
  rw [htel]
  -- sin((2(N-1)+1)π/N) = sin((2N-1)π/N) = sin(2π - π/N) = -sin(π/N)
  have harg : (2 * (↑(N - 1) : ℝ) + 1) * Real.pi / ↑N = 2 * Real.pi - Real.pi / ↑N := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]; field_simp; ring
  rw [harg, Real.sin_two_pi_sub]; ring

/-- Sum of sin²((k+1)θ_r) = (r+2)/2 for the spectral factorization. -/
private lemma sin_sq_sum (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1),
      jacksonC r k ^ 2 = (r + 2 : ℝ) / 2 := by
  unfold jacksonC
  -- sin²(x) = (1 - cos(2x))/2
  have hrewrite : ∀ k ∈ Finset.range (r + 1),
      Real.sin ((↑k + 1) * jacksonTheta r) ^ 2 =
      1 / 2 - Real.cos (2 * ((↑k + 1) * jacksonTheta r)) / 2 := by
    intro k _
    have hcos2 := Real.cos_two_mul ((↑k + 1) * jacksonTheta r)
    -- cos(2x) = 2cos²x - 1, so cos²x = (1+cos(2x))/2
    -- sin²x = 1 - cos²x = 1 - (1+cos(2x))/2 = (1-cos(2x))/2 = 1/2 - cos(2x)/2
    have h := Real.sin_sq_add_cos_sq ((↑k + 1) * jacksonTheta r)
    nlinarith
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Now: (r+1) * (1/2) - Σ cos(2(k+1)θ) / 2 = (r+2)/2
  -- θ = π/(r+2), so 2(k+1)θ = 2(k+1)π/(r+2)
  have hθ : jacksonTheta r = Real.pi / (↑r + 2) := rfl
  have hcos_rewrite : ∀ k ∈ Finset.range (r + 1),
      Real.cos (2 * ((↑k + 1) * jacksonTheta r)) / 2 =
      Real.cos (2 * (↑k + 1) * Real.pi / (↑r + 2)) / 2 := by
    intro k _
    have h : (2 : ℝ) * ((↑k + 1) * jacksonTheta r) = 2 * (↑k + 1) * Real.pi / (↑r + 2) := by
      rw [hθ]; field_simp
    rw [h]
  rw [Finset.sum_congr rfl hcos_rewrite]
  -- Factor out /2 from sum
  have h_div : ∑ k ∈ Finset.range (r + 1),
      Real.cos (2 * (↑k + 1) * Real.pi / (↑r + 2)) / 2 =
    (∑ k ∈ Finset.range (r + 1),
      Real.cos (2 * (↑k + 1) * Real.pi / (↑r + 2))) / 2 := by
    rw [Finset.sum_div]
  rw [h_div]
  -- Goal: ↑(r+1) * (1/2) - (∑ k in range(r+1), cos(2*(↑k+1)*π/(↑r+2))) / 2 = (↑r+2)/2
  -- Apply cos_sum_eq_neg_one with N = r+2
  have hN : r + 1 = (r + 2) - 1 := by omega
  rw [hN]
  have hcast : ∀ k ∈ Finset.range ((r + 2) - 1),
      Real.cos (2 * (↑k + 1) * Real.pi / (↑r + 2)) =
      Real.cos (2 * (↑k + 1) * Real.pi / ↑(r + 2)) := by
    intro k _; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hcast, cos_sum_eq_neg_one (r + 2) (by omega)]
  push_cast; ring

/-- Telescoping cosine sum for the autocorrelation identity.
    For 1 ≤ m ≤ r: Σ_{k=0}^{r-m} cos((2k+m+2)θ) = -sin((m+1)θ)/sin(θ)
    where θ = π/(r+2). -/
private lemma arithmetic_cos_sum (r m : ℕ) (_hm : 1 ≤ m) (hmr : m ≤ r) :
    ∑ k ∈ Finset.range (r + 1 - m),
      Real.cos ((2 * ↑k + ↑m + 2) * jacksonTheta r) =
    -Real.sin ((↑m + 1) * jacksonTheta r) / Real.sin (jacksonTheta r) := by
  set θ := jacksonTheta r with hθ_def
  have hθ_pos : 0 < θ := jacksonTheta_pos r
  have hsin_pos : 0 < Real.sin θ := sin_jacksonTheta_pos r
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hNθ : ((r : ℝ) + 2) * θ = Real.pi := by
    simp [hθ_def, jacksonTheta]; field_simp
  -- Suffices: 2sin(θ) · S = -2sin((m+1)θ)
  suffices hkey : 2 * Real.sin θ *
      ∑ k ∈ Finset.range (r + 1 - m),
        Real.cos ((2 * ↑k + ↑m + 2) * θ) =
      -(2 * Real.sin ((↑m + 1) * θ)) by
    have h2sin_ne : (2 * Real.sin θ) ≠ 0 := by positivity
    have h : 2 * Real.sin θ * (-Real.sin ((↑m + 1) * θ) / Real.sin θ) =
        -(2 * Real.sin ((↑m + 1) * θ)) := by
      field_simp
    have hmul := hkey.trans h.symm
    exact mul_left_cancel₀ h2sin_ne hmul
  rw [Finset.mul_sum]
  -- Each term: 2sin(θ)cos(A) = sin(A+θ) - sin(A-θ)
  have hterm : ∀ k ∈ Finset.range (r + 1 - m),
      2 * Real.sin θ * Real.cos ((2 * ↑k + ↑m + 2) * θ) =
      Real.sin ((2 * ↑k + ↑m + 3) * θ) -
        Real.sin ((2 * ↑k + ↑m + 1) * θ) := by
    intro k _
    have h := Real.sin_add ((2 * ↑k + ↑m + 2) * θ) θ
    have h' := Real.sin_sub ((2 * ↑k + ↑m + 2) * θ) θ
    have heq_add : (2 * ↑k + ↑m + 2) * θ + θ = (2 * ↑k + ↑m + 3) * θ := by ring
    have heq_sub : (2 * ↑k + ↑m + 2) * θ - θ = (2 * ↑k + ↑m + 1) * θ := by ring
    rw [heq_add] at h; rw [heq_sub] at h'; linarith
  rw [Finset.sum_congr rfl hterm]
  -- Telescope by induction
  have htel : ∀ p : ℕ, ∑ j ∈ Finset.range p,
      (Real.sin ((2 * ↑j + ↑m + 3) * θ) -
       Real.sin ((2 * ↑j + ↑m + 1) * θ)) =
      Real.sin ((2 * ↑p + ↑m + 1) * θ) -
        Real.sin ((↑m + 1) * θ) := by
    intro p; induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
  rw [htel]
  -- sin((2(r+1-m) + m + 1)θ) = sin((2r+3-m)θ) = sin((2(r+2)-(m+1))θ)
  -- = sin(2π - (m+1)θ) = -sin((m+1)θ)
  have harg : (2 * (↑(r + 1 - m) : ℝ) + ↑m + 1) * θ =
      2 * ((↑r + 2) * θ) - (↑m + 1) * θ := by
    rw [Nat.cast_sub (by omega : m ≤ r + 1)]; push_cast; ring
  rw [harg, hNθ, Real.sin_two_pi_sub]; ring

/-! ### Step 3: Autocorrelation identity -/

/-- Autocorrelation identity: (2/N) Σ_{k=0}^{r-m} c_{k+m} c_k = λ_m for 1 ≤ m ≤ r.
    Here c_k = sin((k+1)θ) and λ_m = jacksonCoeff m r. -/
private lemma autocorrelation_sum (r m : ℕ) (hm : 1 ≤ m) (hmr : m ≤ r) :
    (2 / (r + 2 : ℝ)) * ∑ k ∈ Finset.range (r + 1 - m),
      jacksonC r (k + m) * jacksonC r k = jacksonCoeff m r := by
  set θ := jacksonTheta r with hθ_def
  set N := (r : ℝ) + 2 with hN_def
  have hN_pos : (0 : ℝ) < N := r_plus_two_pos r
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hsin_pos : 0 < Real.sin θ := sin_jacksonTheta_pos r
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  unfold jacksonC
  -- Apply product-to-sum: 2sin(A)sin(B) = cos(A-B) - cos(A+B)
  have hprod : ∀ k ∈ Finset.range (r + 1 - m),
      2 * (Real.sin ((↑(k + m) + 1) * θ) * Real.sin ((↑k + 1) * θ)) =
      Real.cos ((↑m : ℝ) * θ) - Real.cos ((2 * ↑k + ↑m + 2) * θ) := by
    intro k _
    have h := Real.two_mul_sin_mul_sin ((↑(k + m) + 1) * θ) ((↑k + 1) * θ)
    have h1 : (↑(k + m) + 1) * θ - (↑k + 1) * θ = (↑m : ℝ) * θ := by push_cast; ring
    have h2 : (↑(k + m) + 1) * θ + (↑k + 1) * θ = (2 * ↑k + ↑m + 2) * θ := by push_cast; ring
    rw [h1, h2] at h; linarith
  -- 2 * Σ c_{k+m} c_k = Σ (cos(mθ) - cos((2k+m+2)θ))
  have hsum : 2 * ∑ k ∈ Finset.range (r + 1 - m),
      Real.sin ((↑(k + m) + 1) * θ) * Real.sin ((↑k + 1) * θ) =
    (↑(r + 1 - m) : ℝ) * Real.cos ((↑m : ℝ) * θ) -
      ∑ k ∈ Finset.range (r + 1 - m),
        Real.cos ((2 * ↑k + ↑m + 2) * θ) := by
    rw [Finset.mul_sum]
    have : ∀ k ∈ Finset.range (r + 1 - m),
        2 * (Real.sin ((↑(k + m) + 1) * θ) * Real.sin ((↑k + 1) * θ)) =
        Real.cos ((↑m : ℝ) * θ) - Real.cos ((2 * ↑k + ↑m + 2) * θ) :=
      fun k hk => hprod k hk
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Apply arithmetic_cos_sum
  have hcos_sum := arithmetic_cos_sum r m hm hmr
  -- sin((m+1)θ) = sin(mθ)cos(θ) + cos(mθ)sin(θ)
  have hsin_add : Real.sin ((↑m + 1) * θ) =
      Real.sin (↑m * θ) * Real.cos θ + Real.cos (↑m * θ) * Real.sin θ := by
    rw [show (↑m + 1) * θ = ↑m * θ + θ from by ring]; exact Real.sin_add _ _
  have hrm_cast : (↑(r + 1 - m) : ℝ) = ↑r + 1 - ↑m := by
    rw [Nat.cast_sub (by omega : m ≤ r + 1)]; push_cast; ring
  -- From hsum + hcos_sum: 2*Σ = (r+1-m)*cos(mθ) + sin((m+1)θ)/sin(θ)
  have hsum2 : 2 * ∑ k ∈ Finset.range (r + 1 - m),
      Real.sin ((↑(k + m) + 1) * θ) * Real.sin ((↑k + 1) * θ) =
    (↑(r + 1 - m) : ℝ) * Real.cos ((↑m : ℝ) * θ) +
      Real.sin ((↑m + 1) * θ) / Real.sin θ := by
    rw [hsum, hcos_sum]; ring
  -- sin((m+1)θ)/sin(θ) = sin(mθ)cos(θ)/sin(θ) + cos(mθ)
  have hsin_ratio : Real.sin ((↑m + 1) * θ) / Real.sin θ =
      Real.sin (↑m * θ) * Real.cos θ / Real.sin θ + Real.cos (↑m * θ) := by
    rw [hsin_add, add_div, mul_div_cancel_of_imp (fun h => absurd h hsin_ne)]
  -- So 2*Σ = (r+1-m)*cos(mθ) + sin(mθ)*cos(θ)/sin(θ) + cos(mθ)
  --        = (r+2-m)*cos(mθ) + sin(mθ)*cos(θ)/sin(θ)
  -- And (2/N)*Σ = (1/N)*((r+2-m)*cos(mθ) + sin(mθ)/sin(θ)*cos(θ))
  -- which is exactly jacksonCoeff m r.
  unfold jacksonCoeff
  simp only [show m ≠ 0 from by omega, ite_false, hmr, ite_true]
  -- Goal: (2/(r+2)) * Σ = (1/(r+2)) * (...)
  -- i.e., 2*Σ = (r+2-m)*cos(mθ) + sin(mθ)/sin(θ)*cos(θ)
  -- From hsum2: 2*Σ = (r+1-m)*cos(mθ) + sin((m+1)θ)/sin(θ)
  --           = (r+1-m)*cos(mθ) + sin(mθ)*cos(θ)/sin(θ) + cos(mθ)
  --           = (r+2-m)*cos(mθ) + sin(mθ)*cos(θ)/sin(θ)
  -- Both sides have factor 1/(r+2), so suffices: 2*Σ = (r+2-m)*cos(mθ) + sin(mθ)/sin(θ)*cos(θ)
  -- First, show the 2*Σ equals the RHS expression, then the fractions match.
  suffices hsuff : 2 * ∑ k ∈ Finset.range (r + 1 - m),
      Real.sin ((↑(k + m) + 1) * θ) * Real.sin ((↑k + 1) * θ) =
    (↑r + 2 - ↑m) * Real.cos ((↑m : ℝ) * θ) +
      Real.sin ((↑m : ℝ) * θ) / Real.sin θ * Real.cos θ by
    simp only [hN_def, hθ_def] at *
    rw [show (2 : ℝ) / (↑r + 2) *
      ∑ k ∈ Finset.range (r + 1 - m),
        Real.sin ((↑(k + m) + 1) * jacksonTheta r) *
          Real.sin ((↑k + 1) * jacksonTheta r) =
      (2 * ∑ k ∈ Finset.range (r + 1 - m),
        Real.sin ((↑(k + m) + 1) * jacksonTheta r) *
          Real.sin ((↑k + 1) * jacksonTheta r)) / (↑r + 2) from by ring]
    rw [hsuff]
    ring
  -- Now prove: 2*Σ = (r+2-m)*cos(mθ) + sin(mθ)/sin(θ)*cos(θ)
  -- From hsum2: 2*Σ = (r+1-m)*cos(mθ) + sin((m+1)θ)/sin(θ)
  -- From hsin_ratio: sin((m+1)θ)/sin(θ) = sin(mθ)*cos(θ)/sin(θ) + cos(mθ)
  rw [hsum2, hsin_ratio, hrm_cast]
  ring

/-! ### Step 4: Spectral factorization G = (1/N)(A² + B²) -/

/-- A² + B² expanded as a double sum using cos(a-b) identity. -/
private lemma ABsq_eq_double_sum (r : ℕ) (t : ℝ) :
    jacksonA r t ^ 2 + jacksonB r t ^ 2 =
    ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
      jacksonC r k * jacksonC r l * Real.cos ((↑k - ↑l) * t) := by
  have hA : jacksonA r t ^ 2 = ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
      jacksonC r k * Real.cos (↑k * t) * (jacksonC r l * Real.cos (↑l * t)) := by
    unfold jacksonA; simp_rw [sq, Finset.sum_mul_sum]
  have hB : jacksonB r t ^ 2 = ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
      jacksonC r k * Real.sin (↑k * t) * (jacksonC r l * Real.sin (↑l * t)) := by
    unfold jacksonB; simp_rw [sq, Finset.sum_mul_sum]
  calc jacksonA r t ^ 2 + jacksonB r t ^ 2
      = (∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
          jacksonC r k * Real.cos (↑k * t) * (jacksonC r l * Real.cos (↑l * t))) +
        (∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
          jacksonC r k * Real.sin (↑k * t) * (jacksonC r l * Real.sin (↑l * t))) := by rw [hA, hB]
    _ = ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
        (jacksonC r k * Real.cos (↑k * t) * (jacksonC r l * Real.cos (↑l * t)) +
         jacksonC r k * Real.sin (↑k * t) * (jacksonC r l * Real.sin (↑l * t))) := by
      simp only [← Finset.sum_add_distrib]
    _ = ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
        jacksonC r k * jacksonC r l * Real.cos ((↑k - ↑l) * t) := by
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      have hcos := Real.cos_sub (↑k * t) (↑l * t)
      rw [show ↑k * t - ↑l * t = (↑k - ↑l) * t from by ring] at hcos
      -- hcos : cos(kt)*cos(lt) + sin(kt)*sin(lt) = cos((k-l)*t)
      -- Goal: c_k*cos(kt)*(c_l*cos(lt)) + c_k*sin(kt)*(c_l*sin(lt)) = c_k*c_l*cos((k-l)*t)
      have : jacksonC r k * Real.cos (↑k * t) * (jacksonC r l * Real.cos (↑l * t)) +
             jacksonC r k * Real.sin (↑k * t) * (jacksonC r l * Real.sin (↑l * t)) =
             jacksonC r k * jacksonC r l * (Real.cos (↑k * t) * Real.cos (↑l * t) +
               Real.sin (↑k * t) * Real.sin (↑l * t)) := by ring
      rw [this, hcos]

/-- Double sum reorganization: diagonal extraction and off-diagonal grouping.
    Splits ∑_k ∑_l c_k c_l cos((k-l)t) into diagonal + off-diagonal terms.

    The key identity:
    ∑_{k=0}^n ∑_{l=0}^n c_k c_l cos((k-l)t) =
      ∑_{k=0}^n c_k² + 2 ∑_{d=0}^{n-1} (∑_{j=0}^{n-1-d} c_{j+d+1} c_j) cos((d+1)t)
-/
private lemma double_sum_reorganize (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      c k * c l * Real.cos ((↑k - ↑l) * t) =
    ∑ k ∈ Finset.range (n + 1), c k ^ 2 +
    2 * ∑ d ∈ Finset.range n,
      (∑ j ∈ Finset.range (n - d), c (j + d + 1) * c j) *
        Real.cos ((↑d + 1) * t) := by
  induction n with
  | zero =>
    simp [sq, mul_comm]
  | succ n ih =>
    -- Write n+1+1 = n+2 throughout
    change ∑ k ∈ Finset.range (n + 2), ∑ l ∈ Finset.range (n + 2),
        c k * c l * Real.cos ((↑k - ↑l) * t) =
      ∑ k ∈ Finset.range (n + 2), c k ^ 2 +
      2 * ∑ d ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1 - d), c (j + d + 1) * c j) *
          Real.cos ((↑d + 1) * t)
    -- Peel outer sum on LHS
    rw [Finset.sum_range_succ (f := fun k =>
      ∑ l ∈ Finset.range (n + 2),
        c k * c l * Real.cos ((↑k - ↑l) * t))]
    -- Peel each inner sum for k ≤ n
    have hinner_peel : ∀ k ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (n + 2),
          c k * c l * Real.cos ((↑k - ↑l) * t) =
        (∑ l ∈ Finset.range (n + 1),
          c k * c l * Real.cos ((↑k - ↑l) * t)) +
        c k * c (n + 1) * Real.cos ((↑k - ↑(n + 1)) * t) := by
      intro k _; rw [Finset.sum_range_succ]
    rw [Finset.sum_congr rfl hinner_peel, Finset.sum_add_distrib]
    -- Apply IH to ∑_{k<n+1} ∑_{l<n+1}
    rw [ih]
    -- Peel the last inner sum (for k = n+1)
    rw [Finset.sum_range_succ (f := fun l =>
      c (n + 1) * c l * Real.cos ((↑(n + 1) - ↑l) * t))]
    -- Simplify the diagonal term c(n+1)*c(n+1)*cos(0) = c(n+1)^2
    have hdiag : c (n + 1) * c (n + 1) *
        Real.cos ((↑(n + 1) - ↑(n + 1)) * t) = c (n + 1) ^ 2 := by
      simp [sub_self, Real.cos_zero, sq]
    rw [hdiag]
    -- Use cos(-x) = cos(x) to match the two cross-term sums
    have hcos_neg : ∀ k ∈ Finset.range (n + 1),
        c k * c (n + 1) * Real.cos ((↑k - ↑(n + 1)) * t) =
        c (n + 1) * c k * Real.cos ((↑(n + 1) - ↑k) * t) := by
      intro k _
      have : (↑k - ↑(n + 1)) * t = -((↑(n + 1) - ↑k) * t) := by ring
      rw [this, Real.cos_neg]; ring
    rw [Finset.sum_congr rfl hcos_neg]
    -- RHS: peel diagonal and off-diagonal sums
    rw [Finset.sum_range_succ (f := fun k => c k ^ 2)]
    rw [Finset.sum_range_succ (f := fun d =>
      (∑ j ∈ Finset.range (n + 1 - d),
        c (j + d + 1) * c j) * Real.cos ((↑d + 1) * t))]
    -- Split inner sums on RHS for d ≤ n-1: range(n+1-d) = range(n-d) ++ [n-d]
    have hsplit_inner : ∀ d ∈ Finset.range n,
        (∑ j ∈ Finset.range (n + 1 - d), c (j + d + 1) * c j) *
          Real.cos ((↑d + 1) * t) =
        ((∑ j ∈ Finset.range (n - d), c (j + d + 1) * c j) *
          Real.cos ((↑d + 1) * t) +
        c (n + 1) * c (n - d) * Real.cos ((↑d + 1) * t)) := by
      intro d hd
      have hd_lt : d < n := Finset.mem_range.mp hd
      rw [show n + 1 - d = (n - d) + 1 from by omega, Finset.sum_range_succ]
      rw [show n - d + d + 1 = n + 1 from by omega]; ring
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
    -- The d = n term: inner sum over range(n+1-n) = range(1)
    rw [show n + 1 - n = 1 from by omega, Finset.sum_range_one]
    -- The cross sum ∑_{k<n+1} c(n+1)*c(k)*cos((n+1-k)*t) appears twice.
    -- Re-index via k ↦ n-k: ∑_{k=0}^{n} f(k) = ∑_{d=0}^{n} f(n-d) =
    -- ∑_{d=0}^{n} c(n+1)*c(n-d)*cos((d+1)*t)
    -- This is sum_range_reflect.
    have hreindex :
        ∑ k ∈ Finset.range (n + 1), c (n + 1) * c k *
          Real.cos ((↑(n + 1) - ↑k) * t) =
        ∑ d ∈ Finset.range (n + 1), c (n + 1) * c (n - d) *
          Real.cos ((↑d + 1) * t) := by
      set g : ℕ → ℝ := fun k => c (n + 1) * c k * Real.cos ((↑(n + 1) - ↑k) * t)
      have hrefl := Finset.sum_range_reflect g (n + 1)
      rw [← hrefl]
      apply Finset.sum_congr rfl; intro k hk
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hk_le_n : k ≤ n := by omega
      -- g(n+1-1-k) = g(n-k) = c(n+1)*c(n-k)*cos((↑(n+1)-↑(n-k))*t)
      -- Need: ↑(n+1) - ↑(n-k) = ↑k + 1 in ℝ
      change g (n + 1 - 1 - k) = c (n + 1) * c (n - k) * Real.cos ((↑k + 1) * t)
      simp only [g, show n + 1 - 1 - k = n - k from by omega]
      have h1 : (↑(n - k) : ℝ) = ↑n - ↑k := Nat.cast_sub hk_le_n
      have h2 : (↑(n + 1) : ℝ) = ↑n + 1 := by push_cast; ring
      have h3 : (↑(n + 1) - ↑(n - k) : ℝ) = ↑k + 1 := by linarith
      rw [show (↑(n + 1) - ↑(n - k)) * t = (↑k + 1) * t from by rw [h3]]
    -- Rewrite the two cross sums using hreindex
    simp only [hreindex]
    -- Peel d=n from the reindexed sum: ∑_{d<n+1} = ∑_{d<n} + (d=n term)
    simp only [Finset.sum_range_succ_comm (f := fun d =>
      c (n + 1) * c (n - d) * Real.cos ((↑d + 1) * t))]
    simp only [show n - n = 0 from by omega]
    -- Peel the RHS diagonal sum: ∑_{k<n+2} c(k)^2 = ∑_{k<n} c(k)^2 + c(n)^2 + c(n+1)^2
    rw [show n + 2 = (n + 1) + 1 from by omega,
        Finset.sum_range_succ (f := fun k => c k ^ 2),
        Finset.sum_range_succ (f := fun k => c k ^ 2)]
    -- Normalize 0+n+1 to n+1
    simp only [show 0 + n + 1 = n + 1 from by omega]
    -- Both sides now have identical atomic summands, just reordered; close by linarith
    linarith

/-- The key spectral factorization: G(t) = (1/(r+2)) · (A(t)² + B(t)²).
    Proof strategy: multiply both sides by N = r+2 and show N·G = A²+B²
    by matching constant and cosine terms using sin_sq_sum and autocorrelation_sum. -/
private lemma jacksonG_eq_sq (r : ℕ) (t : ℝ) :
    jacksonG r t = (1 / (r + 2 : ℝ)) * (jacksonA r t ^ 2 + jacksonB r t ^ 2) := by
  set N := (r : ℝ) + 2 with hN_def
  have hN_pos : (0 : ℝ) < N := r_plus_two_pos r
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  -- Suffices: N * G = A² + B²
  suffices hsuff : N * jacksonG r t = jacksonA r t ^ 2 + jacksonB r t ^ 2 by
    field_simp; linarith
  -- Step 1: Expand N * G
  have hNG : N * jacksonG r t = N / 2 +
      ∑ k ∈ Finset.range r, N * jacksonCoeff (k + 1) r * Real.cos ((↑k + 1) * t) := by
    unfold jacksonG
    rw [mul_add, mul_one_div, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hNG]
  -- Step 2: Expand A² + B² using the double sum
  rw [ABsq_eq_double_sum]
  -- Step 3: Reorganize the double sum using double_sum_reorganize
  rw [double_sum_reorganize r (jacksonC r) t]
  -- Now goal: N/2 + ∑_{k<r} N*λ_{k+1}*cos((k+1)t)
  --         = ∑_{k<r+1} c_k² + 2*∑_{d<r} (∑_{j<r-d} c(j+d+1)c(j)) cos((d+1)t)
  -- Match constant terms: N/2 = ∑ c_k² by sin_sq_sum
  -- Match cosine terms: N*λ_{k+1} = 2*∑_{j<r-k} c(j+k+1)c(j) by autocorrelation_sum
  have hconst : (N : ℝ) / 2 = ∑ k ∈ Finset.range (r + 1), jacksonC r k ^ 2 := by
    rw [sin_sq_sum]
  rw [hconst]
  -- Now goal: ∑ c_k^2 + ∑_{k<r} N*λ_{k+1}*cos((k+1)t)
  --         = ∑ c_k^2 + 2*∑_{d<r} (∑_{j<r-d} c(j+d+1)c(j)) cos((d+1)t)
  -- Cancel the diagonal sums
  congr 1
  -- Match cosine coefficients: need to pull the 2 inside and match term by term
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_lt : k < r := Finset.mem_range.mp hk
  -- Need: N * jacksonCoeff (k+1) r * cos((k+1)t)
  --     = 2 * (∑_{j<r-k} c(j+k+1)c(j)) * cos((k+1)t)
  -- i.e., N * λ_{k+1} = 2 * ∑_{j<r-k} c(j+k+1)*c(j)
  -- From autocorrelation_sum: (2/N) * ∑_{j<r+1-(k+1)} c(j+(k+1))*c(j) = λ_{k+1}
  -- i.e., 2 * ∑ = N * λ_{k+1}
  have hac := autocorrelation_sum r (k + 1) (by omega) (by omega)
  -- hac : (2 / N) * ∑_{j<r+1-(k+1)} c(j+(k+1))*c(j) = jacksonCoeff (k+1) r
  have hrange_eq : r + 1 - (k + 1) = r - k := by omega
  -- From hac: N * jacksonCoeff (k+1) r = 2 * ∑ ...
  have hcoeff : N * jacksonCoeff (k + 1) r =
      2 * ∑ j ∈ Finset.range (r - k), jacksonC r (j + k + 1) * jacksonC r j := by
    -- hac : (2 / (r + 2 : ℝ)) * ∑ ... = jacksonCoeff (k+1) r
    rw [hrange_eq] at hac
    simp_rw [show ∀ j, j + (k + 1) = j + k + 1 from fun j => by omega] at hac
    have hN_eq : N = (r : ℝ) + 2 := rfl
    rw [hN_eq]
    field_simp at hac ⊢
    linarith
  -- Now multiply by cos and wrap with 2*
  calc N * jacksonCoeff (k + 1) r * Real.cos ((↑k + 1) * t)
      = (N * jacksonCoeff (k + 1) r) * Real.cos ((↑k + 1) * t) := by ring
    _ = (2 * ∑ j ∈ Finset.range (r - k),
          jacksonC r (j + k + 1) * jacksonC r j) *
          Real.cos ((↑k + 1) * t) := by rw [hcoeff]
    _ = 2 * ((∑ j ∈ Finset.range (r - k),
          jacksonC r (j + k + 1) * jacksonC r j) *
          Real.cos ((↑k + 1) * t)) := by ring

/-- Nonnegativity of G: G(t) ≥ 0 follows from G = (1/N)(A²+B²). -/
private lemma jacksonG_nonneg (r : ℕ) (t : ℝ) : 0 ≤ jacksonG r t := by
  rw [jacksonG_eq_sq]
  apply mul_nonneg
  · apply div_nonneg one_pos.le; exact (r_plus_two_pos r).le
  · exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### Step 5: Final assembly -/

/-- Proposition 3(i): The Jackson kernel is nonneg on [-1,1]². -/
theorem jackson_nonneg (r : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacksonKernelUni r x y := by
  set α := Real.arccos x
  set β := Real.arccos y
  have hx_eq : x = Real.cos α := (Real.cos_arccos hx.1 hx.2).symm
  have hy_eq : y = Real.cos β := (Real.cos_arccos hy.1 hy.2).symm
  rw [hx_eq, hy_eq, jacksonKernelUni_eq_trig]
  exact add_nonneg (jacksonG_nonneg r _) (jacksonG_nonneg r _)

/-- Product-to-sum identity: 2 cos(A) sin(B) = sin(A+B) - sin(A-B) -/
private lemma two_cos_mul_sin (A B : ℝ) :
    2 * Real.cos A * Real.sin B = Real.sin (A + B) - Real.sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- For k ≤ r with k ≠ 0, the inner expression of the Jackson coefficient is positive.
    Uses the identity 2 sin(θ) E = (m+2) sin(mθ) - m sin((m+2)θ) where m = r+1-k,
    combined with the strict decrease of sinc on (0, π]. -/
private lemma jackson_inner_pos {k r : ℕ} (hk : k ≤ r) (hk0 : k ≠ 0) :
    0 < ((r : ℝ) + 2 - (k : ℝ)) * Real.cos ((k : ℝ) * jacksonTheta r) +
      Real.sin ((k : ℝ) * jacksonTheta r) / Real.sin (jacksonTheta r) *
        Real.cos (jacksonTheta r) := by
  set θ := jacksonTheta r with hθ_def
  set N := (r : ℝ) + 2 with hN_def
  -- It suffices to show that 2 * sin(θ) * E > 0 (since sin(θ) > 0)
  have hsinθ : 0 < Real.sin θ := sin_jacksonTheta_pos r
  -- Suffices to show the numerator is positive after clearing sin(θ) > 0
  suffices hsuff : 0 < (N - ↑k) * Real.cos (↑k * θ) * Real.sin θ +
      Real.sin (↑k * θ) * Real.cos θ by
    have heq : (N - ↑k) * Real.cos (↑k * θ) +
        Real.sin (↑k * θ) / Real.sin θ * Real.cos θ =
      ((N - ↑k) * Real.cos (↑k * θ) * Real.sin θ +
        Real.sin (↑k * θ) * Real.cos θ) / Real.sin θ := by
      field_simp
    rw [heq]; exact div_pos hsuff hsinθ
  -- Step 1: Use sin_add to rewrite sin(kθ)*cos(θ) + cos(kθ)*sin(θ) = sin((k+1)θ)
  -- So the expression = (N - k - 1)*cos(kθ)*sin(θ) + sin((k+1)*θ)
  have hsin_add : Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ =
      Real.sin (((k : ℝ) + 1) * θ) := by
    rw [← Real.sin_add]; ring_nf
  -- Step 2: Use the product-to-sum: 2*cos(kθ)*sin(θ) = sin((k+1)θ) - sin((k-1)θ)
  have hprod : 2 * Real.cos ((k : ℝ) * θ) * Real.sin θ =
      Real.sin (((k : ℝ) + 1) * θ) - Real.sin (((k : ℝ) - 1) * θ) := by
    have := two_cos_mul_sin ((k : ℝ) * θ) θ
    convert this using 2 <;> ring_nf
  -- Step 3: Therefore 2*sin(θ)*E = (N-k+1)*sin((k+1)*θ) - (N-k-1)*sin((k-1)*θ)
  -- But we use the sin_pi_sub identity to rewrite.
  -- sin((k+1)*θ) = sin(π - (k+1)*θ) = sin((N-k-1)*θ) since (k+1+N-k-1)*θ = N*θ = π
  -- sin((k-1)*θ) = sin(π - (k-1)*θ) = sin((N-k+1)*θ)
  have hNθ : N * θ = π := by simp only [hN_def, hθ_def, jacksonTheta]; field_simp
  have hsin_sym1 : Real.sin (((k : ℝ) + 1) * θ) = Real.sin ((N - (k : ℝ) - 1) * θ) := by
    conv_lhs => rw [show ((k : ℝ) + 1) * θ = π - (N - (k : ℝ) - 1) * θ by nlinarith]
    exact Real.sin_pi_sub _
  have hsin_sym2 : Real.sin (((k : ℝ) - 1) * θ) = Real.sin ((N - (k : ℝ) + 1) * θ) := by
    conv_lhs => rw [show ((k : ℝ) - 1) * θ = π - (N - (k : ℝ) + 1) * θ by nlinarith]
    exact Real.sin_pi_sub _
  -- Set m = N - k - 1 = r + 1 - k (as real)
  set m := N - (k : ℝ) - 1 with hm_def
  -- Then N - k + 1 = m + 2 (as reals)
  have hm2 : N - (k : ℝ) + 1 = m + 2 := by simp only [hm_def]; ring
  -- Now the key inequality via mul_sin_gt_of_lt:
  -- We need (m+2) * sin(m*θ) > m * sin((m+2)*θ)
  -- This follows from mul_sin_gt_of_lt with a = m*θ, b = (m+2)*θ
  have hm_pos : 0 < m := by
    simp only [hm_def, hN_def]
    have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    linarith
  have hmθ_pos : 0 < m * θ := mul_pos hm_pos (jacksonTheta_pos r)
  have hm2θ_pos : 0 < (m + 2) * θ := mul_pos (by linarith) (jacksonTheta_pos r)
  have hmθ_lt : m * θ < (m + 2) * θ := by
    apply mul_lt_mul_of_pos_right _ (jacksonTheta_pos r)
    linarith
  have hm2θ_le_pi : (m + 2) * θ ≤ π := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
    calc (m + 2) * θ = (N - (k : ℝ) + 1) * θ := by rw [hm2]
      _ ≤ N * θ := by
          apply mul_le_mul_of_nonneg_right _ (jacksonTheta_pos r).le
          linarith
      _ = π := hNθ
  -- Apply mul_sin_gt_of_lt
  have hkey : m * θ * Real.sin ((m + 2) * θ) < (m + 2) * θ * Real.sin (m * θ) :=
    mul_sin_gt_of_lt hmθ_pos hmθ_lt hm2θ_le_pi
  -- Divide by θ > 0 to get: m * sin((m+2)*θ) < (m+2) * sin(m*θ)
  have hθ_pos := jacksonTheta_pos r
  have hkey2 : m * Real.sin ((m + 2) * θ) < (m + 2) * Real.sin (m * θ) := by
    have h1 : m * θ * Real.sin ((m + 2) * θ) = θ * (m * Real.sin ((m + 2) * θ)) := by ring
    have h2 : (m + 2) * θ * Real.sin (m * θ) = θ * ((m + 2) * Real.sin (m * θ)) := by ring
    nlinarith
  -- Now we need to connect this to our original goal
  -- Goal: 0 < (N - k)*cos(kθ)*sin(θ) + sin(kθ)*cos(θ)
  -- We showed: (m+2)*sin(mθ) > m*sin((m+2)θ), i.e.,
  --   (N-k+1)*sin((N-k-1)*θ) > (N-k-1)*sin((N-k+1)*θ)
  -- Using hsin_sym1: sin((k+1)*θ) = sin((N-k-1)*θ) = sin(m*θ)
  -- Using hsin_sym2: sin((k-1)*θ) = sin((N-k+1)*θ) = sin((m+2)*θ)
  -- So: (m+2)*sin((k+1)*θ) > m*sin((k-1)*θ)
  -- i.e., (N-k+1)*sin((k+1)*θ) > (N-k-1)*sin((k-1)*θ)
  rw [hsin_sym1, hsin_sym2, hm2] at hprod
  -- Now use hprod and hkey2 to conclude
  -- 2*sin(θ)*(N-k)*cos(kθ) = (N-k)*[sin((k+1)θ) - sin((k-1)θ)]
  --                         = (N-k)*[sin(mθ) - sin((m+2)θ)]
  -- And 2*[sin(kθ)*cos(θ)] = 2*sin(kθ)*cos(θ)
  -- So 2*sin(θ)*E = 2*(N-k)*cos(kθ)*sin(θ) + 2*sin(kθ)*cos(θ)
  -- We need 0 < (N-k)*cos(kθ)*sin(θ) + sin(kθ)*cos(θ)
  -- which is the same as 0 < 2*[(N-k)*cos(kθ)*sin(θ) + sin(kθ)*cos(θ)] / 2
  -- 2*[(N-k)*cos(kθ)*sin(θ)] = (N-k)*[sin((k+1)θ) - sin((k-1)θ)]
  -- and 2*sin(kθ)*cos(θ) = sin((k+1)θ) + sin((k-1)θ)
  -- (from sin_add and sin_sub)
  have hprod2 : 2 * Real.sin ((k : ℝ) * θ) * Real.cos θ =
      Real.sin (((k : ℝ) + 1) * θ) + Real.sin (((k : ℝ) - 1) * θ) := by
    have h := Real.sin_add ((k : ℝ) * θ) θ
    have h' := Real.sin_sub ((k : ℝ) * θ) θ
    have heq1 : ((k : ℝ) * θ + θ) = ((k : ℝ) + 1) * θ := by ring
    have heq2 : ((k : ℝ) * θ - θ) = ((k : ℝ) - 1) * θ := by ring
    rw [heq1] at h; rw [heq2] at h'
    linarith
  -- Now compute 2 * goal:
  suffices h : 0 < 2 * ((N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) * Real.sin θ +
      Real.sin ((k : ℝ) * θ) * Real.cos θ) by linarith
  -- 2 * goal = (N-k)*2*cos(kθ)*sin(θ) + 2*sin(kθ)*cos(θ)
  --          = (N-k)*[sin((k+1)θ) - sin((k-1)θ)] + sin((k+1)θ) + sin((k-1)θ)
  --          = (N-k+1)*sin((k+1)θ) + (1-N+k)*sin((k-1)θ)
  --          = (N-k+1)*sin((k+1)θ) - (N-k-1)*sin((k-1)θ)
  -- Rewriting with sym identities:
  --          = (m+2)*sin(mθ) - m*sin((m+2)θ)
  -- which is > 0 by hkey2
  -- Goal: 0 < 2 * ((N - k) * cos(kθ) * sin(θ) + sin(kθ) * cos(θ))
  -- = (N-k) * [sin((k+1)θ) - sin((k-1)θ)] + sin((k+1)θ) + sin((k-1)θ)  (using hprod, hprod2)
  -- = (N-k+1)*sin((k+1)θ) - (N-k-1)*sin((k-1)θ)
  -- = (m+2)*sin(mθ) - m*sin((m+2)θ)  (using hsin_sym1, hsin_sym2, hm2)
  -- > 0 by hkey2
  nlinarith [hprod, hprod2, hsin_sym1, hsin_sym2, hm2, hkey2]

/-- Proposition 3(ii): Jackson coefficients are positive for k ≤ r -/
theorem jackson_coeff_pos {k r : ℕ} (hk : k ≤ r) :
    0 < jacksonCoeff k r := by
  unfold jacksonCoeff
  split_ifs with hk0
  · -- k = 0: coefficient is 1
    norm_num
  · -- 1 ≤ k ≤ r: use jackson_inner_pos
    apply mul_pos (div_pos one_pos (r_plus_two_pos r))
    exact jackson_inner_pos hk hk0

/-- For k ∈ ℕ with k ≥ 1, θ > 0, and k*θ ≤ π, we have sin(k*θ) ≤ k*sin(θ).
    Proof: sin is concave on [0, π] with sin(0) = 0, so by concavity
    sin(θ) = sin((1/k)·(kθ)) ≥ (1/k)·sin(kθ), giving sin(kθ) ≤ k·sin(θ). -/
private lemma sin_mul_le_mul_sin {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hθ : 0 < θ)
    (hkθ : (k : ℝ) * θ ≤ π) :
    Real.sin ((k : ℝ) * θ) ≤ (k : ℝ) * Real.sin θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hkθ_nonneg : (0 : ℝ) ≤ (k : ℝ) * θ := mul_nonneg hk_pos.le hθ.le
  have hkθ_mem : (k : ℝ) * θ ∈ Set.Icc 0 π := ⟨hkθ_nonneg, hkθ⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_refl _, pi_pos.le⟩
  -- Apply concavity of sin on [0,π] at x = kθ, y = 0, with weights a = 1/k, b = 1-1/k
  have ha : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; exact Nat.one_le_cast.mpr hk
  have hab : 1 / (k : ℝ) + (1 - 1 / (k : ℝ)) = 1 := by ring
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 hkθ_mem h0_mem ha hb hab
  -- hconc : 1/k • sin(kθ) + (1-1/k) • sin(0) ≤ sin(1/k • kθ + (1-1/k) • 0)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at hconc
  -- hconc : 1/k * sin(kθ) ≤ sin(1/k * (kθ))
  -- Note: 1/k * (kθ) = θ
  have hsimp : 1 / (k : ℝ) * ((k : ℝ) * θ) = θ := by field_simp
  rw [hsimp] at hconc
  -- hconc : 1/k * sin(kθ) ≤ sin(θ)
  -- Multiply both sides by k > 0
  have := mul_le_mul_of_nonneg_left hconc hk_pos.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hk_ne, one_mul] at this

/-- Proposition 3(ii): Jackson coefficients are at most 1.
    For 1 ≤ k ≤ r: use sin(kθ) ≤ k·sin(θ) and cos ≤ 1. -/
theorem jackson_coeff_le_one (k r : ℕ) :
    jacksonCoeff k r ≤ 1 := by
  unfold jacksonCoeff
  split_ifs with hk0 hkr
  · -- k = 0: coefficient is 1
    linarith
  · -- 1 ≤ k ≤ r
    -- Need: (1/(r+2)) * ((r+2-k)*cos(kθ) + sin(kθ)/sin(θ)*cos(θ)) ≤ 1
    -- i.e., (r+2-k)*cos(kθ) + sin(kθ)/sin(θ)*cos(θ) ≤ r+2
    set θ := jacksonTheta r
    set N := (r : ℝ) + 2
    have hN_pos : (0 : ℝ) < N := r_plus_two_pos r
    have hsinθ_pos : 0 < Real.sin θ := sin_jacksonTheta_pos r
    have hcosθ_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hcoskθ_le : Real.cos ((k : ℝ) * θ) ≤ 1 := Real.cos_le_one _
    have hk_le_N : (k : ℝ) ≤ N := by
      have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
      simp only [N]; linarith
    have hNk_nonneg : (0 : ℝ) ≤ N - (k : ℝ) := by linarith
    -- sin(kθ)/sin(θ) ≤ k
    have hk_ge_1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkθ_le_pi : (k : ℝ) * θ ≤ π := by
      calc (k : ℝ) * θ ≤ N * θ := by
            apply mul_le_mul_of_nonneg_right hk_le_N (jacksonTheta_pos r).le
        _ = π := by simp [N, θ, jacksonTheta]; field_simp
    have hsinkθ_le : Real.sin ((k : ℝ) * θ) ≤ (k : ℝ) * Real.sin θ :=
      sin_mul_le_mul_sin hk_ge_1 (jacksonTheta_pos r) hkθ_le_pi
    -- sin(kθ)/sin(θ) ≤ k
    have hdiv_le : Real.sin ((k : ℝ) * θ) / Real.sin θ ≤ (k : ℝ) :=
      (div_le_iff₀ hsinθ_pos).mpr hsinkθ_le
    -- Now bound the expression: (1/N) * E ≤ 1, i.e., E ≤ N
    rw [show (1 : ℝ) / N * ((N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
        Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ) ≤ 1 ↔
      (N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
        Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ ≤ N from by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hN_pos]]
    -- Goal: (N-k)*cos(kθ) + sin(kθ)/sin(θ)*cos(θ) ≤ N
    have hcosθ_nonneg : 0 ≤ Real.cos θ := cos_jacksonTheta_nonneg r
    calc (N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
          Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ
        ≤ (N - (k : ℝ)) * 1 + (k : ℝ) * 1 := by
          gcongr
        _ = N := by ring
  · -- k > r: coefficient is 0
    linarith

/-- Proposition 3(iii): Approximation bound |1 - λ_k^r| ≤ π²d²/(r+2)² for k ≤ d ≤ r.
    Uses cos(x) ≥ 1 - x²/2, sin(x) > x - x³/4 (for 0 < x ≤ 1), and sin(x) < x. -/
theorem jackson_coeff_approx {k d r : ℕ} (hk : k ≤ d) (hd : d ≤ r) :
    |1 - jacksonCoeff k r| ≤ Real.pi ^ 2 * d ^ 2 / (r + 2 : ℝ) ^ 2 := by
  have hkr : k ≤ r := le_trans hk hd
  have hcoeff_pos : 0 < jacksonCoeff k r := jackson_coeff_pos hkr
  have hcoeff_le : jacksonCoeff k r ≤ 1 := jackson_coeff_le_one k r
  rw [abs_of_nonneg (by linarith)]
  have hN_pos : (0 : ℝ) < (r : ℝ) + 2 := r_plus_two_pos r
  have hRHS_nonneg : (0 : ℝ) ≤ Real.pi ^ 2 * (d : ℝ) ^ 2 / ((r : ℝ) + 2) ^ 2 := by positivity
  -- Case k = 0
  by_cases hk0 : k = 0
  · subst hk0; simp only [jacksonCoeff, ite_true, sub_self]; exact hRHS_nonneg
  -- Case k ≥ 1: suffices 1 - λ_k ≤ π²k²/(r+2)² then use k ≤ d
  have hk_ge_1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  suffices h : 1 - jacksonCoeff k r ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 / ((r : ℝ) + 2) ^ 2 by
    calc 1 - jacksonCoeff k r ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 / ((r : ℝ) + 2) ^ 2 := h
      _ ≤ Real.pi ^ 2 * (d : ℝ) ^ 2 / ((r : ℝ) + 2) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) 2) (by positivity)
  -- Setup
  set θ := jacksonTheta r with hθ_def
  set N := (r : ℝ) + 2 with hN_def
  have hθ_pos : 0 < θ := jacksonTheta_pos r
  have hsinθ_pos : 0 < Real.sin θ := sin_jacksonTheta_pos r
  have hkθ_pos : 0 < (k : ℝ) * θ := mul_pos (by positivity) hθ_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hNk_nonneg : (0 : ℝ) ≤ N - (k : ℝ) := by
    have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
    linarith
  -- (kθ)² = π²k²/N²
  have hkθ_sq : ((k : ℝ) * θ) ^ 2 = Real.pi ^ 2 * (k : ℝ) ^ 2 / N ^ 2 := by
    simp only [θ, jacksonTheta, N]; field_simp
  -- Suffices: 1 - λ_k ≤ (kθ)²
  suffices h : 1 - jacksonCoeff k r ≤ ((k : ℝ) * θ) ^ 2 by rwa [hkθ_sq] at h
  -- Unfold the coefficient
  have hcoeff_eq : jacksonCoeff k r =
      (1 / N) * ((N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
        Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ) := by
    unfold jacksonCoeff; simp [hk0, hkr, θ, N]
  -- If (kθ)² ≥ 1 then trivial since 1 - λ_k ≤ 1 ≤ (kθ)²
  by_cases hbig : 1 ≤ ((k : ℝ) * θ) ^ 2
  · linarith
  push Not at hbig
  have hkθ_lt_one : (k : ℝ) * θ < 1 := by
    rwa [sq_lt_one_iff_abs_lt_one, abs_of_pos hkθ_pos] at hbig
  have hθ_lt_one : θ < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_left hθ_pos.le (Nat.one_le_cast.mpr hk_ge_1)) hkθ_lt_one
  have hkθ_le_one : (k : ℝ) * θ ≤ 1 := hkθ_lt_one.le
  have hθ_le_one : θ ≤ 1 := hθ_lt_one.le
  -- Key trig bounds
  -- (A) cos(kθ) ≥ 1 - (kθ)²/2
  have hcos_lb : 1 - ((k : ℝ) * θ) ^ 2 / 2 ≤ Real.cos ((k : ℝ) * θ) :=
    Real.one_sub_sq_div_two_le_cos
  -- (B) sin(kθ) > kθ - (kθ)³/4
  have hsin_lb : (k : ℝ) * θ - ((k : ℝ) * θ) ^ 3 / 4 < Real.sin ((k : ℝ) * θ) := by
    have hsin6 := Real.sin_gt_sub_cube hkθ_pos
    have hcubepos : 0 < ((k : ℝ) * θ) ^ 3 := pow_pos hkθ_pos 3
    linarith
  -- (C) sin(θ) < θ
  have hsin_ub : Real.sin θ < θ := Real.sin_lt hθ_pos
  -- (D) cos(θ) ≥ 1 - θ²/2
  have hcos_θ_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  -- Lower bound on sin(kθ)/sin(θ)*cos(θ):
  -- Step 1: sin(kθ)*cos(θ)/sin(θ) ≥ k*(1 - k²θ²/4)*(1-θ²/2)
  -- Because: sin(kθ)/sin(θ) ≥ (kθ - (kθ)³/4)/θ = k(1-k²θ²/4) [using sin(kθ)>... and sin(θ)<θ]
  -- and cos(θ) ≥ 1-θ²/2
  have hsin_ratio_lb : (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) * (1 - θ ^ 2 / 2) ≤
      Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ := by
    have hstep1_nonneg : 0 ≤ (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) := by
      nlinarith [sq_nonneg ((k : ℝ) * θ)]
    have hstep1 : (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) ≤
        Real.sin ((k : ℝ) * θ) / Real.sin θ := by
      rw [le_div_iff₀ hsinθ_pos]
      calc (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) * Real.sin θ
          ≤ (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) * θ := by
            apply mul_le_mul_of_nonneg_left hsin_ub.le hstep1_nonneg
        _ = (k : ℝ) * θ - ((k : ℝ) * θ) ^ 3 / 4 := by ring
        _ ≤ Real.sin ((k : ℝ) * θ) := hsin_lb.le
    have hsin_div_nonneg : 0 ≤ Real.sin ((k : ℝ) * θ) / Real.sin θ := by
      apply div_nonneg
      · exact Real.sin_nonneg_of_nonneg_of_le_pi hkθ_pos.le (by linarith [two_le_pi])
      · exact hsinθ_pos.le
    have hcos_θ_lb_nonneg : 0 ≤ 1 - θ ^ 2 / 2 := by nlinarith [sq_nonneg θ]
    calc (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) * (1 - θ ^ 2 / 2)
        ≤ Real.sin ((k : ℝ) * θ) / Real.sin θ * (1 - θ ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right hstep1 hcos_θ_lb_nonneg
      _ ≤ Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ := by
          apply mul_le_mul_of_nonneg_left hcos_θ_lb hsin_div_nonneg
  -- Now the main bound. We need E ≥ N*(1 - k²θ²), where
  -- E = (N-k)*cos(kθ) + sin(kθ)/sin(θ)*cos(θ)
  -- Lower bound: E ≥ (N-k)*(1-(kθ)²/2) + k*(1-k²θ²/4)*(1-θ²/2)
  rw [hcoeff_eq]
  rw [show 1 - 1 / N * ((N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
      Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ) =
    (N - ((N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
      Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ)) / N by
      field_simp]
  rw [div_le_iff₀ hN_pos]
  -- Goal: N - E ≤ N * (kθ)²
  -- Use: E ≥ LB where LB = (N-k)*(1-(kθ)²/2) + k*(1-k²θ²/4)*(1-θ²/2)
  -- So N - E ≤ N - LB. Need N - LB ≤ N*(kθ)².
  -- N - LB = N - (N-k)(1-(kθ)²/2) - k(1-k²θ²/4)(1-θ²/2)
  --        = N - (N-k) + (N-k)(kθ)²/2 - k + k·k²θ²/4 + kθ²/2 - k·k²θ²·θ²/8
  --        = k + (N-k)k²θ²/2 - k + k³θ²/4 + kθ²/2 - k³θ⁴/8
  --        = (N-k)k²θ²/2 + k³θ²/4 + kθ²/2 - k³θ⁴/8
  -- And N*(kθ)² = Nk²θ².
  -- Need: (N-k)k²θ²/2 + k³θ²/4 + kθ²/2 - k³θ⁴/8 ≤ Nk²θ²
  -- i.e., Nk²θ² - (N-k)k²θ²/2 - k³θ²/4 - kθ²/2 + k³θ⁴/8 ≥ 0
  -- Factor out θ²/8: θ²/8 · (8Nk² - 4(N-k)k² - 2k³ - 4k + k³θ²)
  --                = θ²/8 · (8Nk² - 4Nk² + 4k³ - 2k³ - 4k + k³θ²)
  --                = θ²/8 · (4Nk² + 2k³ - 4k + k³θ²)
  --                = θ²k/8 · (4Nk + 2k² - 4 + k²θ²)
  -- Since k ≥ 1, N ≥ 2: 4Nk ≥ 8 > 4, rest nonneg. So positive.
  -- We need: N - E ≤ N*(kθ)² where E = (N-k)*cos(kθ) + sin(kθ)/sin(θ)*cos(θ)
  -- Using E ≥ (N-k)*(1-(kθ)²/2) + k*(1-k²θ²/4)*(1-θ²/2), it suffices to show:
  -- N - [(N-k)*(1-(kθ)²/2) + k*(1-k²θ²/4)*(1-θ²/2)] ≤ N*(kθ)²
  -- After algebra, this reduces to: θ²k(4Nk + 2k² - 4 + k²θ²)/8 ≥ 0
  -- which holds since k ≥ 1, N ≥ 2.
  --
  -- Step 1: Lower bound E ≥ LB
  have hE_lb : (N - (k : ℝ)) * (1 - ((k : ℝ) * θ) ^ 2 / 2) +
      (k : ℝ) * (1 - (k : ℝ) ^ 2 * θ ^ 2 / 4) * (1 - θ ^ 2 / 2) ≤
    (N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) +
      Real.sin ((k : ℝ) * θ) / Real.sin θ * Real.cos θ := by
    have h1 : (N - (k : ℝ)) * (1 - ((k : ℝ) * θ) ^ 2 / 2) ≤
        (N - (k : ℝ)) * Real.cos ((k : ℝ) * θ) :=
      mul_le_mul_of_nonneg_left hcos_lb hNk_nonneg
    linarith [hsin_ratio_lb]
  -- Step 2: Algebraic bound: N - LB ≤ N*(kθ)²
  have hN_ge : (2 : ℝ) ≤ N := by simp [N]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge_1
  nlinarith [sq_nonneg θ, sq_nonneg ((k : ℝ) * θ), sq_nonneg ((k : ℝ) * θ ^ 2),
             hE_lb, hNk_nonneg, mul_nonneg hk_pos.le (sq_nonneg θ)]

/-- Multivariate coefficients are positive -/
theorem jacksonCoeffMulti_pos {n : ℕ} {κ : Fin n → ℕ} {r : ℕ}
    (hκ : ∀ i, κ i ≤ r) :
    0 < jacksonCoeffMulti κ r := by
  unfold jacksonCoeffMulti
  exact Finset.prod_pos (fun i _ => jackson_coeff_pos (hκ i))


/-! ## Jackson kernel polynomial and quadrature reproducing identities -/

/-- Jackson kernel as a polynomial in x, for fixed y -/
noncomputable def jacksonKernelPoly (r : ℕ) (y : ℝ) : Polynomial ℝ :=
  Polynomial.C 1 + Polynomial.C 2 * ∑ k ∈ Finset.range r,
    Polynomial.C (jacksonCoeff (k+1) r * (chebyshevT (k+1)).eval y) * chebyshevT (k+1)

theorem jacksonKernelPoly_eval (r : ℕ) (x y : ℝ) :
    (jacksonKernelPoly r y).eval x = jacksonKernelUni r x y := by
  unfold jacksonKernelPoly jacksonKernelUni
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1; congr 1
  apply Finset.sum_congr rfl
  intro k _; ring

theorem jacksonKernelPoly_nonneg (r : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (jacksonKernelPoly r y).eval x := by
  rw [jacksonKernelPoly_eval]
  exact jackson_nonneg r x y hx hy

/-- The Jackson kernel polynomial has degree ≤ r -/
theorem jacksonKernelPoly_natDegree_le (r : ℕ) (y : ℝ) :
    (jacksonKernelPoly r y).natDegree ≤ r := by
  unfold jacksonKernelPoly
  set p := Polynomial.C 1 + Polynomial.C 2 *
    ∑ k ∈ Finset.range r,
      Polynomial.C (jacksonCoeff (k + 1) r *
        (chebyshevT (k + 1)).eval y) *
      chebyshevT (k + 1) with hp_def
  -- Show p ∈ degreeLT ℝ (r+1), then convert to natDegree ≤ r
  suffices hmem : p ∈ Polynomial.degreeLT ℝ (r + 1) by
    rw [Polynomial.mem_degreeLT] at hmem
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hmem
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hmem)
  apply (Polynomial.degreeLT ℝ (r + 1)).add_mem
  · exact Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos r))
  · rw [show Polynomial.C (2 : ℝ) * _ = (2 : ℝ) • _ from
      Polynomial.C_mul' _ _]
    apply (Polynomial.degreeLT ℝ (r + 1)).smul_mem
    apply (Polynomial.degreeLT ℝ (r + 1)).sum_mem
    intro k hk
    rw [show Polynomial.C _ * chebyshevT (k + 1) = _ • chebyshevT (k + 1) from
      Polynomial.C_mul' _ _]
    apply (Polynomial.degreeLT ℝ (r + 1)).smul_mem
    exact chebyshevT_mem_degreeLT (k + 1) r
      (by rw [Finset.mem_range] at hk; omega)

/-- The Jackson kernel polynomial for y ∈ [-1,1] belongs to BoxUniPreordering (r+1).
    This follows from Markov-Lukacz: it has degree ≤ r and is nonneg on [-1,1]. -/
theorem jacksonKernelPoly_in_BoxUniPreordering (r : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    jacksonKernelPoly r y ∈ BoxUniPreordering (r + 1) :=
  markov_lukacz _ (jacksonKernelPoly_natDegree_le r y)
    (fun x hx => jacksonKernelPoly_nonneg r y hy x hx)


/-! ## Quadrature representation helper lemmas -/

/-- The normalized Jackson coefficient: for k = 0 it is 1, for k ≥ 1 it is 2·λ_k.
    This arises when expanding the Jackson kernel as ∑_{k=0}^r a_k T_k(x)T_k(y). -/
noncomputable def jacksonNormCoeff (k r : ℕ) : ℝ :=
  if k = 0 then 1 else 2 * jacksonCoeff k r

/-- The Jackson kernel evaluated at (x,y) equals ∑_{k=0}^{r} a_k T_k(x) T_k(y)
    where a_0 = 1 and a_k = 2λ_k for k ≥ 1. -/
theorem jacksonKernelUni_chebyshev_sum (r : ℕ) (x y : ℝ) :
    jacksonKernelUni r x y =
    ∑ k ∈ Finset.range (r + 1),
      jacksonNormCoeff k r * (chebyshevT k).eval x * (chebyshevT k).eval y := by
  unfold jacksonKernelUni
  -- RHS: split off k=0 term
  rw [Finset.sum_range_succ']
  simp only [jacksonNormCoeff, chebyshevT_zero, Polynomial.eval_one, ite_true, mul_one]
  -- Simplify remaining sum: (if k+1=0 then 1 else 2λ_{k+1}) = 2λ_{k+1}
  have hsimpl : ∀ k ∈ Finset.range r,
      (if k + 1 = 0 then (1 : ℝ) else 2 * jacksonCoeff (k + 1) r) *
      (chebyshevT (k + 1)).eval x * (chebyshevT (k + 1)).eval y =
      2 * (jacksonCoeff (k + 1) r * (chebyshevT (k + 1)).eval x * (chebyshevT (k + 1)).eval y) :=
    fun k _ => by simp; ring
  rw [Finset.sum_congr rfl hsimpl, ← Finset.mul_sum]; ring

/-- For each coordinate i, applying discrete orthogonality and collapsing the k-sum:
    ∑_{k=0}^r a_k · T_k(x) · [(1/(r+2)) ∑_j T_k(y_j) · T_μ(y_j)] = λ_μ · T_μ(x).
    This is proved by applying discrete_chebyshev_orthogonality and noting only k = μ survives. -/
private theorem jackson_reproducing_1d (r μ : ℕ) (hμ : μ ≤ r) (x : ℝ) :
    ∑ k ∈ Finset.range (r + 1),
      jacksonNormCoeff k r * (chebyshevT k).eval x *
      ((1 / (r + 2 : ℝ)) * ∑ j ∈ Finset.range (r + 2),
        (chebyshevT k).eval (chebyNode r j) * (chebyshevT μ).eval (chebyNode r j)) =
    jacksonCoeff μ r * (chebyshevT μ).eval x := by
  -- Rewrite each inner sum using discrete orthogonality
  have hortho : ∀ k, k ≤ r →
      (1 / (r + 2 : ℝ)) * ∑ j ∈ Finset.range (r + 2),
        (chebyshevT k).eval (chebyNode r j) * (chebyshevT μ).eval (chebyNode r j) =
      if k ≠ μ then 0 else if k = 0 then 1 else 1 / 2 :=
    fun k hk => discrete_chebyshev_orthogonality r k μ hk hμ
  -- Only k = μ survives in the sum
  rw [Finset.sum_eq_single μ]
  · -- The μ-term: a_μ * T_μ(x) * ortho(μ,μ)
    rw [hortho μ hμ, if_neg (not_not.mpr rfl)]
    unfold jacksonNormCoeff
    by_cases hμ0 : μ = 0
    · simp [hμ0, jacksonCoeff]
    · simp [hμ0]; ring
  · -- For k ≠ μ: ortho(k,μ) = 0
    intro k hk hkμ
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hortho k hk_le, if_pos hkμ, mul_zero]
  · -- μ ∉ range(r+1) is impossible
    intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The multivariate reproducing property: for μ with μ_i ≤ r for all i,
    ∑_κ (∏_i a_{κ_i} T_{κ_i}(x_i)) · ∏_i [(1/(r+2)) ∑_j T_{κ_i}(y_j) T_{μ_i}(y_j)]
    = (∏_i λ_{μ_i}) · ∏_i T_{μ_i}(x_i) = λ_μ · T_μ(x).
    Proved by factoring as a product of 1D sums, each given by jackson_reproducing_1d. -/
private theorem jackson_reproducing_multi {n : ℕ} (r : ℕ) (μ : Fin n → ℕ)
    (hμ : ∀ i, μ i ≤ r) (x : Fin n → ℝ) :
    ∑ κ ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (r + 1)),
      (∏ i, jacksonNormCoeff (κ i) r * (chebyshevT (κ i)).eval (x i)) *
      (∏ i, ((1 / (r + 2 : ℝ)) * ∑ j ∈ Finset.range (r + 2),
        (chebyshevT (κ i)).eval (chebyNode r j) *
        (chebyshevT (μ i)).eval (chebyNode r j))) =
    jacksonCoeffMulti μ r * ∏ i, (chebyshevT (μ i)).eval (x i) := by
  -- Factor the product ∏_i (a * T) * ∏_i (ortho) = ∏_i (a * T * ortho)
  simp_rw [← Finset.prod_mul_distrib]
  -- Define the helper function g so that ∏ i, g i (κ i) is the body of the sum
  -- and sum_prod_piFinset can be applied
  -- Go the other way: rewrite RHS to match LHS
  -- RHS: λ_μ * ∏ T_μ(x) = ∏_i (λ_{μ_i} * T_{μ_i}(x_i))
  --     = ∏_i (jackson_reproducing_1d) = ∏_i ∑_k ...
  --     = ∑_{piFinset} ∏_i ... (by prod_univ_sum)
  symm
  unfold jacksonCoeffMulti
  rw [← Finset.prod_mul_distrib]
  simp_rw [← jackson_reproducing_1d r _ (hμ _)]
  exact Finset.prod_univ_sum _ _

/-- The core quadrature-kernel identity at the evaluation level.
    ∑_j (1/(r+2))^n · p(y_j) · ∏_i K^ja(x_i, y_{j_i})
    = ∑_{κ ∈ MI} λ_κ · c_κ · ∏_i T_{κ_i}(x_i)

    Strategy: expand p and K^ja in Chebyshev bases, factor products of sums,
    swap sum order, factor j-sum as product of 1D sums, apply discrete orthogonality
    via jackson_reproducing_multi. -/
theorem quadrature_eval_eq_kernel_eval (n r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (_hp : p.totalDegree ≤ r) (x : Fin n → ℝ) :
    ∑ j ∈ quadratureNodes n r,
      (1 / (r + 2 : ℝ)) ^ n *
      (∑ μ ∈ multiIndices n r,
        chebyCoeff n r p μ * ∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
      (∏ i, ∑ k ∈ Finset.range (r + 1),
        jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
        (chebyshevT k).eval (chebyNode r (j i))) =
    ∑ κ ∈ multiIndices n r,
      jacksonCoeffMulti κ r * chebyCoeff n r p κ *
      ∏ i, (chebyshevT (κ i)).eval (x i) := by
  -- Abbreviations
  set w := (1 / (r + 2 : ℝ)) with hw
  -- Step 1: Transform each j-summand by factoring ∏_i ∑_k as ∑_κ ∏_i,
  -- distributing products, and rearranging.
  -- After: ∑_j ∑_μ ∑_κ c_μ · ∏_i(a_{κ_i} T_{κ_i}(x_i) T_{κ_i}(y_{j_i})) · w^n ·
  -- ∏_i T_{μ_i}(y_{j_i})
  -- Then swap sums to μ, κ, j and pull c_μ out of κ,j-sum.
  -- Then factor the j-sum as a product, apply jackson_reproducing_multi.

  -- Direct approach: transform the whole expression in one go
  -- Pull the sum apart step by step using have statements
  -- so Lean can check each step.

  -- First, expand the product of sums using prod_univ_sum
  -- and rearrange the triple sum.
  -- Key fact: ∑_{j ∈ QN} ∏_i f_i(j_i) = ∏_i ∑_{k} f_i(k)
  -- (this is Finset.prod_univ_sum for piFinset)

  -- Main computation: transform LHS to ∑_μ c_μ · (jackson_reproducing_multi result)
  -- = ∑_μ c_μ · λ_μ · ∏ T_{μ_i}(x_i)
  -- = RHS

  -- Step A: Show LHS = ∑_μ c_μ · F(μ) where F(μ) is defined below
  -- F(μ) = ∑_j w^n · (∏_i T_{μ_i}(y_{j_i})) · ∏_i (∑_k a_k T_k(x_i) T_k(y_{j_i}))
  -- Note: ∏_i (∑_k a_k T_k(x_i) T_k(y_{j_i})) = jacksonKernelUni r x_i y_{j_i}
  -- evaluated at each coordinate

  -- Step B: Show F(μ) = λ_μ · ∏_i T_{μ_i}(x_i) using jackson_reproducing_multi.
  -- This requires: factor ∏_i(∑_k) = ∑_κ ∏_i, swap with j-sum, factor j-sum as ∏_i(∑_j).

  -- Let's define the intermediate expression
  -- LHS = ∑_j w^n · (∑_μ c_μ ∏ T_μ(y_j)) · K(x,y_j)
  -- = ∑_μ c_μ · ∑_j w^n · (∏ T_μ(y_j)) · K(x,y_j)   (by distributing and swapping)
  -- where K(x,y_j) = ∏_i K^ja_1d(x_i, y_{j_i})

  -- Step 1: Distribute the μ-sum and swap with j-sum
  calc ∑ j ∈ quadratureNodes n r,
      w ^ n *
      (∑ μ ∈ multiIndices n r,
        chebyCoeff n r p μ * ∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
      (∏ i, ∑ k ∈ Finset.range (r + 1),
        jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
        (chebyshevT k).eval (chebyNode r (j i)))
  -- = ∑_j ∑_μ c_μ · w^n · (∏ T_{μ_i}(y_j)) · ∏_i(∑_k ...)
    _ = ∑ j ∈ quadratureNodes n r, ∑ μ ∈ multiIndices n r,
        chebyCoeff n r p μ * (w ^ n *
        (∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
        (∏ i, ∑ k ∈ Finset.range (r + 1),
          jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
          (chebyshevT k).eval (chebyNode r (j i)))) := by
      apply Finset.sum_congr rfl; intro j _
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro μ _; ring
  -- = ∑_μ ∑_j ... (swap)
    _ = ∑ μ ∈ multiIndices n r, ∑ j ∈ quadratureNodes n r,
        chebyCoeff n r p μ * (w ^ n *
        (∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
        (∏ i, ∑ k ∈ Finset.range (r + 1),
          jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
          (chebyshevT k).eval (chebyNode r (j i)))) := by
      rw [Finset.sum_comm]
  -- = ∑_μ c_μ · ∑_j w^n · (∏ T_μ(y_j)) · ∏(∑ ...)
    _ = ∑ μ ∈ multiIndices n r,
        chebyCoeff n r p μ * ∑ j ∈ quadratureNodes n r,
        w ^ n *
        (∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
        (∏ i, ∑ k ∈ Finset.range (r + 1),
          jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
          (chebyshevT k).eval (chebyNode r (j i))) := by
      apply Finset.sum_congr rfl; intro μ _
      rw [← Finset.mul_sum]
  -- Step 2: For each μ, transform the j-sum.
  -- Factor ∏_i(∑_k) = ∑_κ ∏_i, combine products, factor j-sum as ∏_i(∑_j),
  -- apply jackson_reproducing_multi.
    _ = ∑ μ ∈ multiIndices n r,
        chebyCoeff n r p μ * (jacksonCoeffMulti μ r * ∏ i, (chebyshevT (μ i)).eval (x i)) := by
      apply Finset.sum_congr rfl; intro μ hμ
      congr 1
      have hμ_le : ∀ i, μ i ≤ r := (multiIndices_mem_iff.mp hμ).2
      -- Goal: ∑_j w^n * (∏ T_μ(y_j)) * (∏_i ∑_k a_k T_k(x_i) T_k(y_{j_i}))
      --     = λ_μ * ∏ T_μ(x)
      -- Strategy: use jackson_reproducing_multi (proved via sym + prod_univ_sum)
      -- First combine the two products
      have step1 : ∀ j ∈ quadratureNodes n r,
          w ^ n * (∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
          (∏ i, ∑ k ∈ Finset.range (r + 1),
            jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
            (chebyshevT k).eval (chebyNode r (j i))) =
          w ^ n * ∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i)) *
            (∑ k ∈ Finset.range (r + 1),
              jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
              (chebyshevT k).eval (chebyNode r (j i))) :=
        fun _ _ => by rw [mul_assoc, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl step1]
      -- Factor w^n = ∏ w and combine
      have step2 : ∀ j ∈ quadratureNodes n r,
          w ^ n * ∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i)) *
            (∑ k ∈ Finset.range (r + 1),
              jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
              (chebyshevT k).eval (chebyNode r (j i))) =
          ∏ i, w * (chebyshevT (μ i)).eval (chebyNode r (j i)) *
            (∑ k ∈ Finset.range (r + 1),
              jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
              (chebyshevT k).eval (chebyNode r (j i))) :=
        fun _ _ => by
          rw [show w ^ n = ∏ (_ : Fin n), w from by rw [Finset.prod_const, Finset.card_fin],
              ← Finset.prod_mul_distrib]; congr 1; ext i; ring
      rw [Finset.sum_congr rfl step2]
      -- Rearrange: w * T_μ(y) * ∑_k ... = ∑_k a_k T_k(x) * (w * T_k(y) * T_μ(y))
      have step3 : ∀ j ∈ quadratureNodes n r,
          ∏ i, w * (chebyshevT (μ i)).eval (chebyNode r (j i)) *
            (∑ k ∈ Finset.range (r + 1),
              jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
              (chebyshevT k).eval (chebyNode r (j i))) =
          ∏ i, ∑ k ∈ Finset.range (r + 1),
            jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
            (w * (chebyshevT k).eval (chebyNode r (j i)) *
              (chebyshevT (μ i)).eval (chebyNode r (j i))) :=
        fun _ _ => by
          apply Finset.prod_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [Finset.sum_congr rfl step3]
      -- Factor ∑_j ∏_i f(i, j_i) = ∏_i ∑_{j_i} f(i, j_i)
      -- Use trans to introduce the factored form explicitly
      trans (∏ i : Fin n, ∑ j_i ∈ Finset.range (r + 2),
        ∑ k ∈ Finset.range (r + 1),
          jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
          (w * (chebyshevT k).eval (chebyNode r j_i) *
            (chebyshevT (μ i)).eval (chebyNode r j_i)))
      · -- ∑_j ∏_i f(j_i, i) = ∏_i ∑_{j_i} f(j_i, i)
        unfold quadratureNodes
        exact (Finset.sum_prod_piFinset (κ := ℕ) (Finset.range (r + 2))
          (fun (i : Fin n) (j_i : ℕ) =>
            ∑ k ∈ Finset.range (r + 1),
              jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
              (w * (chebyshevT k).eval (chebyNode r j_i) *
                (chebyshevT (μ i)).eval (chebyNode r j_i))))
      · -- ∏_i ∑_{j_i} ∑_k ... = jacksonCoeffMulti μ r * ∏ T_μ(x)
        -- Show each factor simplifies via jackson_reproducing_1d
        suffices h : ∀ i : Fin n,
            ∑ j_i ∈ Finset.range (r + 2),
              ∑ k ∈ Finset.range (r + 1),
                jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
                (w * (chebyshevT k).eval (chebyNode r j_i) *
                  (chebyshevT (μ i)).eval (chebyNode r j_i)) =
            jacksonCoeff (μ i) r * (chebyshevT (μ i)).eval (x i) by
          simp_rw [h]; unfold jacksonCoeffMulti
          exact Finset.prod_mul_distrib
        intro i; rw [Finset.sum_comm]
        -- Rearrange: a * (w * b * c) = a * (w * (b * c))
        simp_rw [show ∀ (k j_i : ℕ),
            jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
            (w * (chebyshevT k).eval (chebyNode r j_i) *
              (chebyshevT (μ i)).eval (chebyNode r j_i)) =
            jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
            (w * ((chebyshevT k).eval (chebyNode r j_i) *
              (chebyshevT (μ i)).eval (chebyNode r j_i)))
          from fun _ _ => by ring]
        simp_rw [← Finset.mul_sum]
        exact jackson_reproducing_1d r (μ i) (hμ_le i) (x i)
  -- = ∑_μ c_μ · λ_μ · ∏ T_{μ_i}(x_i) = RHS
    _ = ∑ κ ∈ multiIndices n r,
        jacksonCoeffMulti κ r * chebyCoeff n r p κ *
        ∏ i, (chebyshevT (κ i)).eval (x i) := by
      apply Finset.sum_congr rfl; intro κ _; ring

end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.SlotLaurent2022.KernelOperator
section
/-
  OptimalConvergenceRates/SlotLaurent2022/KernelOperator.lean

  Chebyshev-diagonal Jackson kernel operator and inverse operator estimates.
-/





open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-! ## Kernel operator definition -/

/-- The kernel operator K_r: scales each Chebyshev coefficient by λ_κ.
    K_r(p) = ∑_{κ ∈ ℕ^n_r} λ_κ · chebyCoeff(p,κ) · T_κ -/
noncomputable def kernelOperator (n r : ℕ) :
    MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ :=
  fun p => ∑ κ ∈ multiIndices n r,
    MvPolynomial.C (jacksonCoeffMulti κ r * chebyCoeff n r p κ) *
    chebyshevMulti κ

/-- The inverse kernel operator K_r⁻¹: scales each coefficient by 1/λ_κ.
    K_r⁻¹(p) = ∑_{κ ∈ ℕ^n_r} (1/λ_κ) · chebyCoeff(p,κ) · T_κ -/
noncomputable def kernelOperatorInv (n r : ℕ) :
    MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ :=
  fun p => ∑ κ ∈ multiIndices n r,
    MvPolynomial.C (chebyCoeff n r p κ / jacksonCoeffMulti κ r) *
    chebyshevMulti κ

/-! ## Helper: Jackson coefficient positivity from multiIndices membership -/

private theorem jacksonCoeffMulti_pos_of_mem {κ : Fin n → ℕ} {r : ℕ}
    (hκ : κ ∈ multiIndices n r) : 0 < jacksonCoeffMulti κ r :=
  jacksonCoeffMulti_pos (fun i => (multiIndices_mem_iff.mp hκ).2 i)

/-! ## Linearity and diagonalization -/

/-- K_r is linear -/
theorem kernelOperator_linear (n r : ℕ) (a b : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    kernelOperator n r (MvPolynomial.C a * p + MvPolynomial.C b * q) =
    MvPolynomial.C a * kernelOperator n r p +
    MvPolynomial.C b * kernelOperator n r q := by
  simp only [kernelOperator, chebyCoeff_add, chebyCoeff_C_mul]
  -- Each summand splits into two terms
  have h : ∀ κ ∈ multiIndices n r,
      MvPolynomial.C (jacksonCoeffMulti κ r *
        (a * chebyCoeff n r p κ + b * chebyCoeff n r q κ)) *
      chebyshevMulti κ =
      MvPolynomial.C (a * (jacksonCoeffMulti κ r * chebyCoeff n r p κ)) *
        chebyshevMulti κ +
      MvPolynomial.C (b * (jacksonCoeffMulti κ r * chebyCoeff n r q κ)) *
        chebyshevMulti κ := by
    intro κ _
    rw [show jacksonCoeffMulti κ r *
        (a * chebyCoeff n r p κ + b * chebyCoeff n r q κ) =
      a * (jacksonCoeffMulti κ r * chebyCoeff n r p κ) +
      b * (jacksonCoeffMulti κ r * chebyCoeff n r q κ) from by ring]
    rw [MvPolynomial.C_add, add_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  -- Pull C(a), C(b) out of the sums
  congr 1 <;> {
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro κ _
    rw [map_mul, mul_assoc] }

/-- K_r diagonalizes w.r.t. the Chebyshev basis with eigenvalues λ_κ^r -/
theorem kernelOperator_diag (r : ℕ) (κ : Fin n → ℕ) (hκ : multiDegree κ ≤ r) :
    kernelOperator n r (chebyshevMulti κ) =
    MvPolynomial.C (jacksonCoeffMulti κ r) * chebyshevMulti κ := by
  have hκ_mem := multiDegree_le_mem hκ
  simp only [kernelOperator]
  -- The sum reduces to a single term at κ
  rw [Finset.sum_eq_single κ
    (fun μ hμ hμκ => by
      rw [chebyCoeff_chebyshev r μ κ hμ hκ_mem, if_neg (Ne.symm hμκ)]
      simp)
    (fun h => absurd hκ_mem h)]
  rw [chebyCoeff_chebyshev r κ κ hκ_mem hκ_mem, if_pos rfl, mul_one]

/-! ## Inverse properties -/

/-- K_r⁻¹ preserves the degree bound -/
theorem kernelOperatorInv_degree (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (_hp : p.totalDegree ≤ r) :
    (kernelOperatorInv n r p).totalDegree ≤ r := by
  unfold kernelOperatorInv
  apply MvPolynomial.totalDegree_finsetSum_le
  intro κ hκ
  have hκ_deg : multiDegree κ ≤ r := (multiIndices_mem_iff.mp hκ).1
  calc (MvPolynomial.C _ * chebyshevMulti κ).totalDegree
      ≤ (MvPolynomial.C _).totalDegree + (chebyshevMulti κ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (chebyshevMulti κ).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ multiDegree κ := chebyshevMulti_totalDegree κ
    _ ≤ r := hκ_deg

/-- K_r⁻¹ is a left inverse of K_r on polynomials of degree ≤ r -/
theorem kernelOperator_inv_left (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) :
    kernelOperatorInv n r (kernelOperator n r p) = p := by
  unfold kernelOperatorInv kernelOperator
  -- Step 1: Compute chebyCoeff of K_r(p) = ∑ C(λ_κ c_κ) T_κ
  -- Step 2: λ_μ c_μ / λ_μ = c_μ
  -- Step 3: ∑ C(c_μ) T_μ = p by Chebyshev expansion
  have h : ∀ μ ∈ multiIndices n r,
      MvPolynomial.C (chebyCoeff n r (∑ κ ∈ multiIndices n r,
        MvPolynomial.C (jacksonCoeffMulti κ r * chebyCoeff n r p κ) *
        chebyshevMulti κ) μ / jacksonCoeffMulti μ r) * chebyshevMulti μ =
      MvPolynomial.C (chebyCoeff n r p μ) * chebyshevMulti μ := by
    intro μ hμ
    congr 1; congr 1
    rw [chebyCoeff_expansion_coeff r _ μ hμ]
    exact mul_div_cancel_left₀ _ (ne_of_gt (jacksonCoeffMulti_pos_of_mem hμ))
  rw [Finset.sum_congr rfl h]
  exact (chebyshev_expansion r p hp).symm

/-- K_r⁻¹ is a right inverse of K_r on polynomials of degree ≤ r -/
theorem kernelOperator_inv_right (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) :
    kernelOperator n r (kernelOperatorInv n r p) = p := by
  unfold kernelOperator kernelOperatorInv
  have h : ∀ μ ∈ multiIndices n r,
      MvPolynomial.C (jacksonCoeffMulti μ r * chebyCoeff n r (∑ κ ∈ multiIndices n r,
        MvPolynomial.C (chebyCoeff n r p κ / jacksonCoeffMulti κ r) *
        chebyshevMulti κ) μ) * chebyshevMulti μ =
      MvPolynomial.C (chebyCoeff n r p μ) * chebyshevMulti μ := by
    intro μ hμ
    congr 1; congr 1
    rw [chebyCoeff_expansion_coeff r _ μ hμ]
    exact mul_div_cancel₀ _ (ne_of_gt (jacksonCoeffMulti_pos_of_mem hμ))
  rw [Finset.sum_congr rfl h]
  exact (chebyshev_expansion r p hp).symm

/-! ## Quadrature representation of kernel operator -/

/-- Chebyshev-Gauss quadrature representation of the kernel operator.
    K_r(p) = ∑_j C((1/(r+2))^n · p(y_j)) · ∏_i embed_i(jacksonKernelPoly r (y_{j_i}))

    Proved via discrete Chebyshev orthogonality and MvPolynomial.funext. -/
theorem kernel_quadrature_rep (n r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) :
    kernelOperator n r p =
    ∑ j ∈ quadratureNodes n r,
      MvPolynomial.C ((1 / (r + 2 : ℝ)) ^ n *
        MvPolynomial.eval (fun i => chebyNode r (j i)) p) *
      (∏ i : Fin n, embedUnivariate i (jacksonKernelPoly r (chebyNode r (j i)))) := by
  -- Reduce to pointwise evaluation equality via funext
  apply MvPolynomial.funext; intro x
  -- Evaluate LHS: unfold kernelOperator, eval distributes
  have hLHS :
    MvPolynomial.eval x (kernelOperator n r p) =
    ∑ κ ∈ multiIndices n r,
      jacksonCoeffMulti κ r * chebyCoeff n r p κ *
      ∏ i, (chebyshevT (κ i)).eval (x i) := by
    simp only [kernelOperator, map_sum, map_mul, MvPolynomial.eval_C, chebyshevMulti,
      map_prod, eval_embedUnivariate]
  -- Evaluate RHS
  have hRHS :
    MvPolynomial.eval x
      (∑ j ∈ quadratureNodes n r,
        MvPolynomial.C ((1 / (r + 2 : ℝ)) ^ n *
          MvPolynomial.eval (fun i => chebyNode r (j i)) p) *
        ∏ i : Fin n, embedUnivariate i (jacksonKernelPoly r (chebyNode r (j i)))) =
    ∑ j ∈ quadratureNodes n r,
      (1 / (r + 2 : ℝ)) ^ n *
      (∑ μ ∈ multiIndices n r,
        chebyCoeff n r p μ * ∏ i, (chebyshevT (μ i)).eval (chebyNode r (j i))) *
      (∏ i, ∑ k ∈ Finset.range (r + 1),
        jacksonNormCoeff k r * (chebyshevT k).eval (x i) *
        (chebyshevT k).eval (chebyNode r (j i))) := by
    rw [map_sum]; apply Finset.sum_congr rfl; intro j _
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    · congr 1
      conv_lhs => rw [chebyshev_expansion r p hp]
      rw [map_sum]; congr 1; ext μ
      rw [map_mul, MvPolynomial.eval_C]; congr 1
      simp only [chebyshevMulti, map_prod, eval_embedUnivariate]
    · apply Finset.prod_congr rfl; intro i _
      rw [eval_embedUnivariate, jacksonKernelPoly_eval, jacksonKernelUni_chebyshev_sum]
  rw [hLHS, hRHS]
  -- Apply the core identity
  exact (quadrature_eval_eq_kernel_eval n r p hp x).symm

/-! ## Property (P1): K_r maps P(B^n)_r into Q(B^n)_{(r+1)n} -/

/-- Property (P1): If p is nonneg on B^n with degree ≤ r, then K_r(p) ∈ Q(B^n)_{(r+1)n}.

    Proof: By the quadrature representation (kernel_quadrature_rep),
    K_r(p) = ∑_j c_j · ∏_i embed_i(K^ja(·, y_{j_i}))
    where c_j = (1/(r+2))^n · p(y_j).

    For each summand:
    - y_j ∈ B^n (Chebyshev nodes are in [-1,1]), so p(y_j) ≥ 0 (hp_nonneg)
    - c_j ≥ 0 since p(y_j) ≥ 0 and (1/(r+2))^n > 0
    - K^ja(·, y_{j_i}) ∈ BoxUniPreordering(r+1) by Markov-Lukacz (jackson_nonneg + degree bound)
    - ∏_i embed_i(K^ja(·, y_{j_i})) ∈ BoxPreordering n ((r+1)n)
      by prod_BoxUniPreordering_in_BoxPreordering
    - c_j · (that product) ∈ BoxPreordering n ((r+1)n) by BoxPreordering_nonneg_scale
    - The sum is in BoxPreordering n ((r+1)n) by BoxPreordering_sum -/
theorem kernel_property_P1 (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp_deg : p.totalDegree ≤ r) (hp_nonneg : IsNonnegOn p (Hypercube n)) :
    kernelOperator n r p ∈ BoxPreordering n ((r + 1) * n) := by
  rw [kernel_quadrature_rep n r p hp_deg]
  apply BoxPreordering_sum
  intro j _
  -- The j-th summand is C(c_j) * ∏_i embed_i(K^ja(·, y_{j_i}))
  apply BoxPreordering_nonneg_scale
  · -- c_j ≥ 0: (1/(r+2))^n * p(y_j) ≥ 0
    apply mul_nonneg
    · positivity
    · exact hp_nonneg _ (chebyNode_vec_mem_Hypercube r j)
  · -- ∏_i embed_i(K^ja(·, y_{j_i})) ∈ BoxPreordering n ((r+1)*n)
    apply box_preordering_mono (show (r + 1) * n ≤ (r + 1) * n from le_refl _)
    exact prod_BoxUniPreordering_in_BoxPreordering n
      (fun i => jacksonKernelPoly r (chebyNode r (j i)))
      (r + 1)
      (fun i => jacksonKernelPoly_in_BoxUniPreordering r (chebyNode r (j i))
        (chebyNode_mem_Icc r _))

/-! ## Property (P2): Sup-norm bound on K_r⁻¹(F̃) - F̃ -/

/-- L² ≤ L∞ bound: chebyInnerMulti(p, p) ≤ (polySupNorm p)².
    The integrand (eval(cosθ,p))² ≤ ‖p‖_∞² pointwise since cosθ ∈ Hypercube,
    and the normalized measure has total mass 1. -/
private theorem chebyInnerMulti_self_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    chebyInnerMulti p p ≤ (polySupNorm p) ^ 2 := by
  set μ := MeasureTheory.Measure.pi
    (fun _ : Fin n => MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) with hμ_def
  unfold chebyInnerMulti
  have hprefix_nonneg : (0 : ℝ) ≤ (1 / Real.pi) ^ n :=
    pow_nonneg (div_nonneg zero_le_one Real.pi_pos.le) n
  -- Pointwise bound: f(θ)² ≤ (polySupNorm p)²
  have hbound : ∀ θ : Fin n → ℝ,
      MvPolynomial.eval (fun i => Real.cos (θ i)) p *
      MvPolynomial.eval (fun i => Real.cos (θ i)) p ≤
      (polySupNorm p) ^ 2 := by
    intro θ
    have hsq : MvPolynomial.eval (fun i => Real.cos (θ i)) p *
        MvPolynomial.eval (fun i => Real.cos (θ i)) p =
        (MvPolynomial.eval (fun i => Real.cos (θ i)) p) ^ 2 := by ring
    rw [hsq, ← sq_abs]
    have hcos_hyp : (fun i => Real.cos (θ i)) ∈ Hypercube n := by
      intro i _
      exact ⟨Real.neg_one_le_cos (θ i), Real.cos_le_one (θ i)⟩
    have hbdd : BddAbove ((fun x => |MvPolynomial.eval x p|) '' Hypercube n) :=
      (Hypercube_compact.image
        (continuous_abs.comp (MvPolynomial.continuous_eval p))).bddAbove
    have hle : |MvPolynomial.eval (fun i => Real.cos (θ i)) p| ≤ polySupNorm p :=
      le_csSup hbdd ⟨_, hcos_hyp, rfl⟩
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  -- Integrability (re-derive since chebyInnerMulti_integrand_integrable is private)
  have hf_int : MeasureTheory.Integrable
      (fun θ : Fin n → ℝ =>
        MvPolynomial.eval (fun i => Real.cos (θ i)) p *
        MvPolynomial.eval (fun i => Real.cos (θ i)) p) μ := by
    rw [hμ_def, ← MeasureTheory.Measure.restrict_pi_pi
      (μ := fun _ => MeasureTheory.volume) (s := fun _ => Set.Icc 0 Real.pi)]
    have hcont : Continuous (fun θ : Fin n → ℝ =>
        MvPolynomial.eval (fun i => Real.cos (θ i)) p *
        MvPolynomial.eval (fun i => Real.cos (θ i)) p) :=
      Continuous.mul
        ((MvPolynomial.continuous_eval p).comp
          (continuous_pi fun i =>
            Real.continuous_cos.comp (continuous_apply i)))
        ((MvPolynomial.continuous_eval p).comp
          (continuous_pi fun i =>
            Real.continuous_cos.comp (continuous_apply i)))
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hconst_int : MeasureTheory.Integrable
      (fun _ : Fin n → ℝ => (polySupNorm p) ^ 2) μ :=
    MeasureTheory.integrable_const _
  -- Integral bound
  have hint_le : ∫ θ,
      MvPolynomial.eval (fun i => Real.cos (θ i)) p *
      MvPolynomial.eval (fun i => Real.cos (θ i)) p ∂μ ≤
      ∫ _, (polySupNorm p) ^ 2 ∂μ :=
    MeasureTheory.integral_mono hf_int hconst_int hbound
  rw [MeasureTheory.integral_const] at hint_le
  -- From orthogonality: (1/π)^n * μ.real(univ) = 1
  have hT0 := chebyshevMulti_orthogonality (n := n) (fun _ => 0) (fun _ => 0)
  rw [if_pos rfl, hammingWeight_zero, Int.ofNat_zero, neg_zero, zpow_zero] at hT0
  unfold chebyInnerMulti at hT0
  simp only [eval_chebyshevMulti_cos, Nat.cast_zero, zero_mul, Real.cos_zero,
    Finset.prod_const_one, one_mul] at hT0
  rw [MeasureTheory.integral_const] at hT0
  simp only [smul_eq_mul, mul_one] at hT0
  -- Combine
  calc (1 / Real.pi) ^ n *
      ∫ θ,
        MvPolynomial.eval (fun i => Real.cos (θ i)) p *
        MvPolynomial.eval (fun i => Real.cos (θ i)) p ∂μ
      ≤ (1 / Real.pi) ^ n * (μ.real Set.univ • (polySupNorm p) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le hprefix_nonneg
    _ = (1 / Real.pi) ^ n * (μ.real Set.univ * (polySupNorm p) ^ 2) := by
        rw [smul_eq_mul]
    _ = ((1 / Real.pi) ^ n * μ.real Set.univ) * (polySupNorm p) ^ 2 := by ring
    _ = 1 * (polySupNorm p) ^ 2 := by rw [hT0]
    _ = (polySupNorm p) ^ 2 := one_mul _

/-- Squared Chebyshev coefficient bound via Parseval:
    (chebyCoeff p κ)² ≤ 2^{w(κ)} · (polySupNorm p)². -/
private theorem chebyCoeff_sq_le {n : ℕ} (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) (κ : Fin n → ℕ) (hκ : κ ∈ multiIndices n r) :
    (chebyCoeff n r p κ) ^ 2 ≤ (2 : ℝ) ^ (hammingWeight κ) * (polySupNorm p) ^ 2 := by
  -- Step 1: By Parseval, chebyInnerMulti p p = ∑ 2^{-w(μ)} * (chebyCoeff p μ)^2
  have hParseval := chebyInnerMulti_eq_parseval r p p hp hp
  -- Step 2: The single term for κ is ≤ the sum (all terms nonneg)
  have h_term_le : (2 : ℝ) ^ (-(hammingWeight κ : ℤ)) * (chebyCoeff n r p κ) ^ 2 ≤
      chebyInnerMulti p p := by
    rw [hParseval, show (2 : ℝ) ^ (-(hammingWeight κ : ℤ)) * (chebyCoeff n r p κ) ^ 2 =
      (2 : ℝ) ^ (-(hammingWeight κ : ℤ)) * chebyCoeff n r p κ * chebyCoeff n r p κ from by ring]
    apply Finset.single_le_sum (fun μ _ => ?_) hκ
    · -- Each term is nonneg: 2^{-w} * c * c = 2^{-w} * c^2 ≥ 0
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(hammingWeight μ : ℤ)) := by positivity
      nlinarith [sq_nonneg (chebyCoeff n r p μ)]
  -- Step 3: chebyInnerMulti p p ≤ (polySupNorm p)^2
  have h_inner_le := chebyInnerMulti_self_le p
  -- Step 4: Combine: 2^{-w} * c^2 ≤ ‖p‖^2
  have h_combined : (2 : ℝ) ^ (-(hammingWeight κ : ℤ)) * (chebyCoeff n r p κ) ^ 2 ≤
      (polySupNorm p) ^ 2 := le_trans h_term_le h_inner_le
  -- Step 5: Multiply both sides by 2^{w} (which is > 0)
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ (hammingWeight κ : ℤ) := by positivity
  rw [show (2 : ℝ) ^ (hammingWeight κ) = (2 : ℝ) ^ (hammingWeight κ : ℤ) from
    (zpow_natCast 2 (hammingWeight κ)).symm]
  calc (chebyCoeff n r p κ) ^ 2
      = (2 : ℝ) ^ (hammingWeight κ : ℤ) * ((2 : ℝ) ^ (-(hammingWeight κ : ℤ)) *
          (chebyCoeff n r p κ) ^ 2) := by
        rw [← mul_assoc, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ (hammingWeight κ : ℤ) * (polySupNorm p) ^ 2 :=
        mul_le_mul_of_nonneg_left h_combined (le_of_lt h2w_pos)

/-- Chebyshev coefficient bound (Lemma 6): for ‖p‖_∞ ≤ 1,
    |p_κ| ≤ 2^{w(κ)/2}. From Parseval + L² ≤ L∞ bound. -/
theorem chebyCoeff_bound {n : ℕ} (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) (hp_norm : polySupNorm p ≤ 1)
    (κ : Fin n → ℕ) (hκ : κ ∈ multiIndices n r) :
    |chebyCoeff n r p κ| ≤ (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) := by
  -- Step 1: From chebyCoeff_sq_le: c^2 ≤ 2^w * ‖p‖^2
  have h_sq := chebyCoeff_sq_le r p hp κ hκ
  -- Step 2: Since ‖p‖ ≤ 1, we get c^2 ≤ 2^w * 1 = 2^w
  have h_sq_le : (chebyCoeff n r p κ) ^ 2 ≤ (2 : ℝ) ^ (hammingWeight κ) := by
    calc (chebyCoeff n r p κ) ^ 2
        ≤ (2 : ℝ) ^ (hammingWeight κ) * (polySupNorm p) ^ 2 := h_sq
      _ ≤ (2 : ℝ) ^ (hammingWeight κ) * 1 ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h0 : (0 : ℝ) ≤ polySupNorm p := by
            obtain ⟨x, hx⟩ := Hypercube_nonempty (n := n)
            exact le_csSup_of_le
              (Hypercube_compact.image
                (continuous_abs.comp (MvPolynomial.continuous_eval p))).bddAbove
              ⟨x, hx, rfl⟩ (abs_nonneg _)
          exact pow_le_pow_left₀ h0 hp_norm 2
      _ = (2 : ℝ) ^ (hammingWeight κ) := by ring
  -- Step 3: |c| ≤ √(2^w)
  -- Since |c|^2 = c^2, we have |c|^2 ≤ 2^w
  have h_abs_sq : |chebyCoeff n r p κ| ^ 2 ≤ (2 : ℝ) ^ (hammingWeight κ) := by
    rwa [sq_abs]
  have h_abs_le_sqrt : |chebyCoeff n r p κ| ≤ Real.sqrt ((2 : ℝ) ^ (hammingWeight κ)) := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt h_abs_sq
  -- Step 4: √(2^w) = 2^(w/2)
  -- Use: √x = x^(1/2) for x ≥ 0, and (2^w)^(1/2) = 2^(w/2)
  have h_sqrt_eq : Real.sqrt ((2 : ℝ) ^ (hammingWeight κ)) =
      (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    rw [show (2 : ℝ) ^ (hammingWeight κ) = (2 : ℝ) ^ (hammingWeight κ : ℝ) from
      (Real.rpow_natCast 2 (hammingWeight κ)).symm]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  linarith

/-- Property (P2): The sup-norm of K_r⁻¹(p) - p is bounded by the sum of
    eigenvalue deviations weighted by Chebyshev coefficient bounds.
    Proof: K_r⁻¹(p) - p = ∑_κ (1/λ_κ - 1) p_κ T_κ. By triangle inequality,
    ‖T_κ‖_∞ ≤ 1 (chebyshevMulti_bounded), |p_κ| ≤ 2^{w(κ)/2} (chebyCoeff_bound),
    so ‖K_r⁻¹(p) - p‖_∞ ≤ ∑_κ 2^{w(κ)/2} |1 - 1/λ_κ|. -/
theorem kernel_property_P2 (r d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp_deg : p.totalDegree ≤ d) (hd : d ≤ r)
    (hp_norm : polySupNorm p ≤ 1) :
    polySupNorm (kernelOperatorInv n r p - p) ≤
    ∑ κ ∈ multiIndices n d,
      (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
      |1 - 1 / jacksonCoeffMulti κ r| := by
  have hp_r : p.totalDegree ≤ r := le_trans hp_deg hd
  -- Step 1: Express K_r⁻¹(p) - p as a Chebyshev sum
  -- K_r⁻¹(p) = ∑ C(c_κ/λ_κ) T_κ and p = ∑ C(c_κ) T_κ
  -- So K_r⁻¹(p) - p = ∑ C(c_κ(1/λ_κ - 1)) T_κ
  have hKinv_expand : kernelOperatorInv n r p - p =
      ∑ κ ∈ multiIndices n r,
        MvPolynomial.C (chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)) *
        chebyshevMulti κ := by
    -- Rewrite p using Chebyshev expansion, then combine the two sums
    have hp_expand := chebyshev_expansion r p hp_r
    unfold kernelOperatorInv
    conv_lhs => rhs; rw [hp_expand]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro κ hκ
    rw [← sub_mul, ← map_sub]
    congr 1; congr 1
    have hjpos := jacksonCoeffMulti_pos_of_mem hκ
    field_simp
  -- Step 2: Apply polySupNorm_le_of_bound
  apply polySupNorm_le_of_bound
  intro x hx
  rw [hKinv_expand]
  -- Step 3: eval distributes over the sum
  rw [map_sum]
  -- Step 4: Triangle inequality: |∑ f_κ| ≤ ∑ |f_κ|
  calc |∑ κ ∈ multiIndices n r,
        MvPolynomial.eval x
          (MvPolynomial.C (chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)) *
           chebyshevMulti κ)|
      ≤ ∑ κ ∈ multiIndices n r,
        |MvPolynomial.eval x
          (MvPolynomial.C (chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)) *
           chebyshevMulti κ)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ κ ∈ multiIndices n r,
        |chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)| *
        |MvPolynomial.eval x (chebyshevMulti κ)| := by
      congr 1; ext κ
      rw [map_mul, MvPolynomial.eval_C, abs_mul]
    _ ≤ ∑ κ ∈ multiIndices n r,
        |chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)| := by
      apply Finset.sum_le_sum; intro κ hκ
      calc |chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)| *
              |MvPolynomial.eval x (chebyshevMulti κ)|
          ≤ |chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)| * 1 :=
            mul_le_mul_of_nonneg_left (chebyshevMulti_bounded κ x hx) (abs_nonneg _)
        _ = |chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)| := mul_one _
    -- Step 5: Split into |c_κ| * |1/λ_κ - 1| and use abs_sub_comm
    _ = ∑ κ ∈ multiIndices n r,
        |chebyCoeff n r p κ| * |1 - 1 / jacksonCoeffMulti κ r| := by
      congr 1; ext κ
      rw [abs_mul]
      congr 1
      rw [show 1 / jacksonCoeffMulti κ r - 1 = -(1 - 1 / jacksonCoeffMulti κ r) from by ring,
          abs_neg]
    -- Step 6: Terms with multiDegree κ > d vanish
    _ = ∑ κ ∈ multiIndices n d,
        |chebyCoeff n r p κ| * |1 - 1 / jacksonCoeffMulti κ r| := by
      -- multiIndices n d ⊆ multiIndices n r
      symm
      apply Finset.sum_subset
      · -- multiIndices n d ⊆ multiIndices n r
        intro κ hκ
        rw [multiIndices_mem_iff] at hκ ⊢
        exact ⟨le_trans hκ.1 hd, fun i => le_trans (hκ.2 i) hd⟩
      · -- For κ ∈ multiIndices n r \ multiIndices n d, the term is 0
        intro κ hκ_r hκ_not_d
        have hκ_deg : d < multiDegree κ := by
          by_contra h
          push Not at h
          exact hκ_not_d (multiDegree_le_mem h)
        have hcoeff_zero := chebyCoeff_zero_of_degree_lt r p κ (by omega)
        simp [hcoeff_zero]
    -- Step 7: Apply chebyCoeff_bound to get |c_κ| ≤ 2^{w(κ)/2}
    _ ≤ ∑ κ ∈ multiIndices n d,
        (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
        |1 - 1 / jacksonCoeffMulti κ r| := by
      apply Finset.sum_le_sum; intro κ hκ
      -- κ ∈ multiIndices n d ⊆ multiIndices n r
      have hκ_r : κ ∈ multiIndices n r := by
        rw [multiIndices_mem_iff] at hκ ⊢
        exact ⟨le_trans hκ.1 hd, fun i => le_trans (hκ.2 i) hd⟩
      apply mul_le_mul_of_nonneg_right (chebyCoeff_bound r p hp_r hp_norm κ hκ_r) (abs_nonneg _)


end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.SlotLaurent2022.Defs
section
/-
  OptimalConvergenceRates/SlotLaurent2022/Defs.lean

  Constants for the Slot-Laurent 2022 Schmuedgen convergence and membership bounds.
-/



open MvPolynomial Finset Real

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-! ## The constant C(n,d)

The constant C(n,d) from Theorem 2 of Slot-Laurent 2022:
  C(n,d) = |ℕ^n_d| · max_{κ ∈ ℕ^n_d} 2^{w(κ)/2} · 2nπ²d²
where ℕ^n_d is the set of multi-indices of degree ≤ d and w(κ) is the
Hamming weight (number of nonzero entries).

Upper bounds:
  C(n,d) ≤ 2π²d²n · 2^{n/2} · (d+1)^n   (fixed n)
  C(n,d) ≤ 2π²d²n · 2^{d/2} · (n+1)^d   (fixed d) -/

/-- C(n,d) := |ℕ^n_d| · max_{κ ∈ ℕ^n_d} 2^{w(κ)/2} · 2nπ²d² -/
noncomputable def constC (n d : ℕ) : ℝ :=
  (multiIndices n d).card *
  (Finset.sup' (multiIndices n d)
    ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
    (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2))) *
  (2 * n * Real.pi ^ 2 * d ^ 2)

theorem constC_pos (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : 0 < constC n d := by
  unfold constC
  have hne : (multiIndices n d).Nonempty :=
    ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
  apply mul_pos (mul_pos _ _) _
  · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  · have h0 : (0 : Fin n → ℕ) ∈ multiIndices n d :=
      multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
    calc (0 : ℝ) < (2 : ℝ) ^ ((hammingWeight (0 : Fin n → ℕ) : ℝ) / 2) := by positivity
      _ ≤ Finset.sup' (multiIndices n d) hne
            (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) :=
          Finset.le_sup' (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) h0
  · positivity

/-! ## Bounds on C(n,d) -/

/-- C(n,d) ≤ 2π²d²n · 2^{n/2} · (d+1)^n -/
theorem constC_bound_fixed_n (n d : ℕ) :
    constC n d ≤ 2 * Real.pi ^ 2 * d ^ 2 * n *
      (2 : ℝ) ^ ((n : ℝ) / 2) * (d + 1) ^ n := by
  unfold constC
  have hne : (multiIndices n d).Nonempty :=
    ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
  have hcard : ((multiIndices n d).card : ℝ) ≤ ((d + 1) ^ n : ℝ) := by
    exact_mod_cast multiIndices_card_le_pow n d
  have hsup : Finset.sup' (multiIndices n d) hne
      (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    apply Finset.sup'_le
    intro κ hκ
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) < 2).le
    exact_mod_cast hammingWeight_le_n κ
  have hthird_nonneg : 0 ≤ 2 * (n : ℝ) * Real.pi ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hsup_nonneg : (0 : ℝ) ≤ Finset.sup' (multiIndices n d) hne
      (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) := by
    have h0 : (0 : Fin n → ℕ) ∈ multiIndices n d :=
      multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
    calc (0 : ℝ) ≤ (2 : ℝ) ^ ((hammingWeight (0 : Fin n → ℕ) : ℝ) / 2) := by positivity
      _ ≤ _ := Finset.le_sup' (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) h0
  calc (multiIndices n d).card *
      Finset.sup' (multiIndices n d) hne
        (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) *
      (2 * ↑n * Real.pi ^ 2 * ↑d ^ 2)
      ≤ ((d + 1) ^ n : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (2 * ↑n * Real.pi ^ 2 * ↑d ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hthird_nonneg
          exact mul_le_mul hcard hsup hsup_nonneg (by positivity)
    _ = 2 * Real.pi ^ 2 * ↑d ^ 2 * ↑n *
        (2 : ℝ) ^ ((↑n : ℝ) / 2) * (↑d + 1) ^ n := by
          ring

/-- C(n,d) ≤ 2π²d²n · 2^{d/2} · (n+1)^d -/
theorem constC_bound_fixed_d (n d : ℕ) :
    constC n d ≤ 2 * Real.pi ^ 2 * d ^ 2 * n *
      (2 : ℝ) ^ ((d : ℝ) / 2) * (n + 1) ^ d := by
  unfold constC
  have hne : (multiIndices n d).Nonempty :=
    ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
  have hcard : ((multiIndices n d).card : ℝ) ≤ ((n + 1) ^ d : ℝ) := by
    exact_mod_cast multiIndices_card_le_pow' n d
  have hsup : Finset.sup' (multiIndices n d) hne
      (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) := by
    apply Finset.sup'_le
    intro κ hκ
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) < 2).le
    have := hammingWeight_le_of_mem hκ
    exact_mod_cast le_trans this (min_le_right n d)
  have hthird_nonneg : 0 ≤ 2 * (n : ℝ) * Real.pi ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hsup_nonneg : (0 : ℝ) ≤ Finset.sup' (multiIndices n d) hne
      (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) := by
    have h0 : (0 : Fin n → ℕ) ∈ multiIndices n d :=
      multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
    calc (0 : ℝ) ≤ (2 : ℝ) ^ ((hammingWeight (0 : Fin n → ℕ) : ℝ) / 2) := by positivity
      _ ≤ _ := Finset.le_sup' (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) h0
  calc (multiIndices n d).card *
      Finset.sup' (multiIndices n d) hne
        (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) *
      (2 * ↑n * Real.pi ^ 2 * ↑d ^ 2)
      ≤ ((n + 1) ^ d : ℝ) *
        ((2 : ℝ) ^ ((d : ℝ) / 2)) *
        (2 * ↑n * Real.pi ^ 2 * ↑d ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hthird_nonneg
          exact mul_le_mul hcard hsup hsup_nonneg (by positivity)
    _ = 2 * Real.pi ^ 2 * ↑d ^ 2 * ↑n *
        (2 : ℝ) ^ ((↑d : ℝ) / 2) * (↑n + 1) ^ d := by
          ring

end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.SlotLaurent2022.MainProof
section
/-
  OptimalConvergenceRates/SlotLaurent2022/MainProof.lean

  Technical proof of the Slot-Laurent 2022 box-preordering convergence bound.
-/





open MvPolynomial Finset Real

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-! ## Auxiliary inequalities -/

/-- Bernoulli's inequality: 1 - (1-x)^t ≤ t·x for x ∈ [0,1], t ≥ 1 -/
theorem bernoulli_ineq (x : ℝ) (t : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : 1 ≤ t) :
    1 - (1 - x) ^ t ≤ t * x := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have h01 : 0 ≤ 1 - x := by linarith [hx.2]
      have h01' : 1 - x ≤ 1 := by linarith [hx.1]
      calc 1 - (1 - x) ^ (n + 1)
          = 1 - (1 - x) ^ n * (1 - x) := by ring_nf
        _ = (1 - (1 - x) ^ n) + (1 - x) ^ n * x := by ring
        _ ≤ n * x + 1 * x := by
            apply add_le_add (ih hn')
            exact mul_le_mul_of_nonneg_right (pow_le_one₀ h01 h01') hx.1
        _ = (↑(n + 1)) * x := by push_cast; ring

/-! ## Eigenvalue bounds (Lemmas 7 and 8) -/

/-- For factors in [0,1], 1 - ∏ aᵢ ≤ ∑ (1 - aᵢ) -/
private lemma one_sub_prod_le_sum_one_sub {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have h0' := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h1' := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have hfa1 := h1 a (Finset.mem_insert_self a s)
    have hprod_nonneg := Finset.prod_nonneg h0'
    have hprod_le := Finset.prod_le_one h0' h1'
    nlinarith [ih h0' h1', mul_le_mul_of_nonneg_right hfa1 (sub_nonneg.mpr hprod_le)]

/-- Lemma 7: For κ ∈ ℕ^n_d and r ≥ πd, we have |1 - λ_κ^r| ≤ nπ²d²/r² -/
theorem eigenvalue_bound {d r : ℕ} (κ : Fin n → ℕ)
    (hκ : κ ∈ multiIndices n d) (hr : Real.pi * d ≤ r) :
    |1 - jacksonCoeffMulti κ r| ≤ n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2 := by
  have hd_le_r : d ≤ r := by
    by_contra h; push Not at h
    by_cases hd0 : d = 0; · omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hdr : (r : ℝ) < (d : ℝ) := by exact_mod_cast h
    have : (d : ℝ) ≤ Real.pi * d :=
      le_mul_of_one_le_left hd_pos.le (by linarith [pi_gt_three])
    linarith
  have hκd := (multiIndices_mem_iff.mp hκ).2
  have hκr : ∀ i, κ i ≤ r := fun i => le_trans (hκd i) hd_le_r
  have hle1 : ∀ i : Fin n, jacksonCoeff (κ i) r ≤ 1 := fun i => jackson_coeff_le_one _ _
  have hpos : ∀ i : Fin n, 0 ≤ jacksonCoeff (κ i) r := fun i => (jackson_coeff_pos (hκr i)).le
  have hmulti_le1 : jacksonCoeffMulti κ r ≤ 1 := by
    unfold jacksonCoeffMulti; exact Finset.prod_le_one (fun i _ => hpos i) (fun i _ => hle1 i)
  rw [abs_of_nonneg (sub_nonneg.mpr hmulti_le1)]
  have hprod_bound : 1 - jacksonCoeffMulti κ r ≤
      ∑ i : Fin n, (1 - jacksonCoeff (κ i) r) := by
    unfold jacksonCoeffMulti
    exact one_sub_prod_le_sum_one_sub (fun i _ => hpos i) (fun i _ => hle1 i)
  have hcoeff_bound : ∀ i : Fin n,
      1 - jacksonCoeff (κ i) r ≤ Real.pi ^ 2 * d ^ 2 / (r + 2 : ℝ) ^ 2 := fun i =>
    le_trans (le_abs_self _) (jackson_coeff_approx (hκd i) hd_le_r)
  have hsum : ∑ i : Fin n, (1 - jacksonCoeff (κ i) r) ≤
      n * (Real.pi ^ 2 * d ^ 2 / (r + 2 : ℝ) ^ 2) := by
    calc ∑ i : Fin n, (1 - jacksonCoeff (κ i) r)
        ≤ ∑ _i : Fin n, (Real.pi ^ 2 * d ^ 2 / (r + 2 : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun i _ => hcoeff_bound i)
      _ = n * (Real.pi ^ 2 * d ^ 2 / (r + 2 : ℝ) ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hr0 : r = 0
  · have hd0 : d = 0 := Nat.eq_zero_of_le_zero (hr0 ▸ hd_le_r)
    simp [jacksonCoeffMulti, jacksonCoeff, hd0, hr0,
          show ∀ i, κ i = 0 from fun i => Nat.eq_zero_of_le_zero (hd0 ▸ hκd i)]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hfrac : Real.pi ^ 2 * (d : ℝ) ^ 2 / ((r : ℝ) + 2) ^ 2 ≤
        Real.pi ^ 2 * (d : ℝ) ^ 2 / (r : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr_pos)
        (by nlinarith : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 2) ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α := ℝ) n)
    have hrw : ↑n * (Real.pi ^ 2 * ↑d ^ 2 / ↑r ^ 2) = ↑n * Real.pi ^ 2 * ↑d ^ 2 / ↑r ^ 2 :=
      by ring
    linarith

/-- Lemma 8: For κ ∈ ℕ^n_d and r ≥ πd√(2n), we have |1 - 1/λ_κ^r| ≤ 2nπ²d²/r² -/
theorem inverse_eigenvalue_bound {d r : ℕ} (κ : Fin n → ℕ)
    (hκ : κ ∈ multiIndices n d) (hr : Real.pi * d * Real.sqrt (2 * n) ≤ r) :
    |1 - 1 / jacksonCoeffMulti κ r| ≤ 2 * n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [jacksonCoeffMulti]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hπd : Real.pi * d ≤ r := by
    calc Real.pi * d = Real.pi * d * 1 := (mul_one _).symm
      _ ≤ Real.pi * d * Real.sqrt (2 * n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ 2 * n by omega))
      _ ≤ r := hr
  have hev := eigenvalue_bound κ hκ hπd
  have hd_le_r : d ≤ r := by
    by_contra h; push Not at h
    by_cases hd0 : d = 0; · omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    linarith [le_mul_of_one_le_left hd_pos.le
      (show (1 : ℝ) ≤ Real.pi by linarith [pi_gt_three]),
      show (r : ℝ) < (d : ℝ) from by exact_mod_cast h]
  have hκr : ∀ i, κ i ≤ r :=
    fun i => le_trans ((multiIndices_mem_iff.mp hκ).2 i) hd_le_r
  have hmulti_pos : 0 < jacksonCoeffMulti κ r := jacksonCoeffMulti_pos hκr
  by_cases hr0 : r = 0
  · have hd0 : d = 0 := Nat.eq_zero_of_le_zero (hr0 ▸ hd_le_r)
    have hκ0 : ∀ i, κ i = 0 :=
      fun i => Nat.eq_zero_of_le_zero (hd0 ▸ (multiIndices_mem_iff.mp hκ).2 i)
    simp [jacksonCoeffMulti, jacksonCoeff, hκ0, hr0]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hrsq_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hsq : Real.pi ^ 2 * d ^ 2 * (2 * n) ≤ (r : ℝ) ^ 2 := by
    have h1 : (Real.pi * ↑d * Real.sqrt (2 * ↑n)) ^ 2 ≤ (↑r : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr 2
    have h2 : (Real.pi * ↑d * Real.sqrt (2 * ↑n)) ^ 2 =
        Real.pi ^ 2 * ↑d ^ 2 * (2 * ↑n) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * ↑n)]
    linarith
  have hev_half : n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hrsq_pos]; nlinarith
  have habs_le_half : |1 - jacksonCoeffMulti κ r| ≤ 1 / 2 := le_trans hev hev_half
  have hcoeff_ge_half : 1 / 2 ≤ jacksonCoeffMulti κ r := by
    have := (abs_le.mp habs_le_half).2; linarith
  have hkey : |1 - 1 / jacksonCoeffMulti κ r| =
      |1 - jacksonCoeffMulti κ r| / jacksonCoeffMulti κ r := by
    rw [show 1 - 1 / jacksonCoeffMulti κ r =
        (jacksonCoeffMulti κ r - 1) / jacksonCoeffMulti κ r by field_simp,
      abs_div, abs_of_pos hmulti_pos, abs_sub_comm]
  rw [hkey]
  calc |1 - jacksonCoeffMulti κ r| / jacksonCoeffMulti κ r
      ≤ |1 - jacksonCoeffMulti κ r| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hcoeff_ge_half
    _ = 2 * |1 - jacksonCoeffMulti κ r| := by ring
    _ ≤ 2 * (n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hev (by norm_num)
    _ = 2 * n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2 := by ring

/-! ## Outline lemma (Lemma 2) -/

/-- Lemma 2 (Outline): If there exists a nonsingular operator K_r satisfying
    (P1) and (P2) with parameter ε, then f_min - f_{(r+1)n} ≤ ε · (f_max - f_min). -/
theorem outline_lemma (f : MvPolynomial (Fin n) ℝ) (r : ℕ) (ε : ℝ)
    (_hε : 0 < ε) (hd : f.totalDegree ≤ r)
    (hP1 : ∀ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ r → IsNonnegOn p (Hypercube n) →
      kernelOperator n r p ∈ BoxPreordering n ((r + 1) * n))
    (hP2 : polySupNorm (kernelOperatorInv n r
      (f - MvPolynomial.C (polyMin f) +
       MvPolynomial.C (ε * (polyMax f - polyMin f))) -
      (f - MvPolynomial.C (polyMin f) +
       MvPolynomial.C (ε * (polyMax f - polyMin f)))) ≤
      ε * (polyMax f - polyMin f)) :
    ↑(polyMin f - ε * (polyMax f - polyMin f)) ≤ lasserre_bound_box_preo f ((r + 1) * n) := by
  set Ft := f - MvPolynomial.C (polyMin f) +
    MvPolynomial.C (ε * (polyMax f - polyMin f)) with hFt_def
  have hFt_eq :
      f - MvPolynomial.C (polyMin f - ε * (polyMax f - polyMin f)) = Ft := by
    simp [hFt_def, map_sub, map_mul]; ring
  have hFt_deg : Ft.totalDegree ≤ r := by
    calc Ft.totalDegree
        ≤ max (f - MvPolynomial.C (polyMin f)).totalDegree
          (MvPolynomial.C (ε * (polyMax f - polyMin f))).totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ ≤ max f.totalDegree 0 := by
        apply max_le_max
        · exact MvPolynomial.totalDegree_sub_C_le _ _
        · exact le_of_eq (MvPolynomial.totalDegree_C _)
      _ ≤ r := by simp [hd]
  have hKinv_nonneg : IsNonnegOn (kernelOperatorInv n r Ft) (Hypercube n) := by
    intro x hx
    have hFt_eval : MvPolynomial.eval x Ft =
        MvPolynomial.eval x f - polyMin f + ε * (polyMax f - polyMin f) := by
      simp [hFt_def, map_sub, map_add, MvPolynomial.eval_C]
    have hFt_bound : ε * (polyMax f - polyMin f) ≤ MvPolynomial.eval x Ft := by
      rw [hFt_eval]; linarith [polyMin_le_eval f x hx]
    have hP2_pt : |MvPolynomial.eval x (kernelOperatorInv n r Ft - Ft)| ≤
        ε * (polyMax f - polyMin f) :=
      polySupNorm_eval_le _ _ hP2 x hx
    have hdiff := abs_le.mp hP2_pt
    simp only [map_sub] at hdiff
    linarith [hdiff.1]
  have hKinv_deg : (kernelOperatorInv n r Ft).totalDegree ≤ r :=
    kernelOperatorInv_degree r Ft hFt_deg
  have hKK := hP1 (kernelOperatorInv n r Ft) hKinv_deg hKinv_nonneg
  rw [kernelOperator_inv_right r Ft hFt_deg] at hKK
  rw [← hFt_eq] at hKK
  exact lasserre_bound_box_preo_ge_feasible f ((r + 1) * n) hKK

/-- Variant of outline_lemma giving BoxPreordering membership directly. -/
theorem outline_lemma_box_preordering (f : MvPolynomial (Fin n) ℝ) (r : ℕ) (ε : ℝ)
    (_hε : 0 < ε) (hd : f.totalDegree ≤ r)
    (hP1 : ∀ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ r → IsNonnegOn p (Hypercube n) →
      kernelOperator n r p ∈ BoxPreordering n ((r + 1) * n))
    (hP2 : polySupNorm (kernelOperatorInv n r
      (f - MvPolynomial.C (polyMin f) +
       MvPolynomial.C (ε * (polyMax f - polyMin f))) -
      (f - MvPolynomial.C (polyMin f) +
       MvPolynomial.C (ε * (polyMax f - polyMin f)))) ≤
      ε * (polyMax f - polyMin f)) :
    (f - MvPolynomial.C (polyMin f - ε * (polyMax f - polyMin f))) ∈
    BoxPreordering n ((r + 1) * n) := by
  set Ft := f - MvPolynomial.C (polyMin f) +
    MvPolynomial.C (ε * (polyMax f - polyMin f)) with hFt_def
  have hFt_eq :
      f - MvPolynomial.C (polyMin f - ε * (polyMax f - polyMin f)) = Ft := by
    simp [hFt_def, map_sub, map_mul]; ring
  have hFt_deg : Ft.totalDegree ≤ r := by
    calc Ft.totalDegree
        ≤ max (f - MvPolynomial.C (polyMin f)).totalDegree
          (MvPolynomial.C (ε * (polyMax f - polyMin f))).totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ ≤ max f.totalDegree 0 := by
        apply max_le_max
        · exact MvPolynomial.totalDegree_sub_C_le _ _
        · exact le_of_eq (MvPolynomial.totalDegree_C _)
      _ ≤ r := by simp [hd]
  have hKinv_nonneg : IsNonnegOn (kernelOperatorInv n r Ft) (Hypercube n) := by
    intro x hx
    have hFt_eval : MvPolynomial.eval x Ft =
        MvPolynomial.eval x f - polyMin f + ε * (polyMax f - polyMin f) := by
      simp [hFt_def, map_sub, map_add, MvPolynomial.eval_C]
    have hFt_bound : ε * (polyMax f - polyMin f) ≤ MvPolynomial.eval x Ft := by
      rw [hFt_eval]; linarith [polyMin_le_eval f x hx]
    have hP2_pt : |MvPolynomial.eval x (kernelOperatorInv n r Ft - Ft)| ≤
        ε * (polyMax f - polyMin f) :=
      polySupNorm_eval_le _ _ hP2 x hx
    have hdiff := abs_le.mp hP2_pt
    simp only [map_sub] at hdiff
    linarith [hdiff.1]
  have hKinv_deg := kernelOperatorInv_degree r Ft hFt_deg
  have hKK := hP1 (kernelOperatorInv n r Ft) hKinv_deg hKinv_nonneg
  rw [kernelOperator_inv_right r Ft hFt_deg] at hKK
  rw [← hFt_eq] at hKK
  exact hKK

/-! ## Helper lemmas for P2 verification -/

/-- Chebyshev coefficient of a constant polynomial: for κ ≠ 0,
    chebyCoeff(C(a), κ) = 0. -/
private theorem chebyCoeff_const_eq_zero (r : ℕ) (a : ℝ) (κ : Fin n → ℕ)
    (hκ : κ ≠ 0) (hκ_mem : κ ∈ multiIndices n r) :
    chebyCoeff n r (MvPolynomial.C a) κ = 0 := by
  -- C(a) = a * 1 = a * T_0, so chebyCoeff(C(a), κ) = a * δ_{0,κ} = 0 for κ ≠ 0
  have h0_mem : (0 : Fin n → ℕ) ∈ multiIndices n r :=
    multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
  have : MvPolynomial.C a = MvPolynomial.C a * chebyshevMulti (0 : Fin n → ℕ) := by
    simp [chebyshevMulti, chebyshevT_zero, embedUnivariate]
  rw [this, chebyCoeff_C_mul, chebyCoeff_chebyshev r κ 0 hκ_mem h0_mem]
  rw [if_neg (Ne.symm hκ)]
  simp

/-- Adding a constant to p does not change K_r⁻¹(p) - p.
    Proof: K_r⁻¹ reproduces constants (1/λ₀ = 1), so adding C(a) to both
    K_r⁻¹(p + C(a)) and (p + C(a)) cancels. -/
private theorem kernelOperatorInv_sub_add_const (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (a : ℝ) (hp : p.totalDegree ≤ r) :
    kernelOperatorInv n r (p + MvPolynomial.C a) - (p + MvPolynomial.C a) =
    kernelOperatorInv n r p - p := by
  -- It suffices to show K_r⁻¹(p + C(a)) = K_r⁻¹(p) + C(a)
  suffices h : kernelOperatorInv n r (p + MvPolynomial.C a) =
      kernelOperatorInv n r p + MvPolynomial.C a by
    rw [h]; ring
  -- C(a) has degree 0 ≤ r
  have hCa_deg : (MvPolynomial.C a : MvPolynomial (Fin n) ℝ).totalDegree ≤ r := by
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  -- p + C(a) has degree ≤ r
  have hpa_deg : (p + MvPolynomial.C a).totalDegree ≤ r := by
    calc (p + MvPolynomial.C a).totalDegree
        ≤ max p.totalDegree (MvPolynomial.C a).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ r := by simp [MvPolynomial.totalDegree_C, hp]
  -- K_r⁻¹ is additive: unfold and use chebyCoeff_add
  simp only [kernelOperatorInv, chebyCoeff_add]
  -- Split the coefficients
  have : ∀ κ ∈ multiIndices n r,
      MvPolynomial.C ((chebyCoeff n r p κ + chebyCoeff n r (MvPolynomial.C a) κ) /
        jacksonCoeffMulti κ r) * chebyshevMulti κ =
      MvPolynomial.C (chebyCoeff n r p κ / jacksonCoeffMulti κ r) * chebyshevMulti κ +
      MvPolynomial.C (chebyCoeff n r (MvPolynomial.C a) κ / jacksonCoeffMulti κ r) *
        chebyshevMulti κ := by
    intro κ _
    rw [add_div, MvPolynomial.C_add, add_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  -- The second sum is K_r⁻¹(C(a)) which equals C(a)
  congr 1
  -- Show K_r⁻¹(C(a)) = C(a) using left inverse property
  -- K_r(C(a)) = C(a) since C(a) = a·T_0 and λ_0 = 1
  -- Then K_r⁻¹(C(a)) = K_r⁻¹(K_r(C(a))) = C(a) by left inverse
  change kernelOperatorInv n r (MvPolynomial.C a) = MvPolynomial.C a
  -- First show K_r(C(a)) = C(a)
  have hKCa : kernelOperator n r (MvPolynomial.C a) = MvPolynomial.C a := by
    unfold kernelOperator
    -- chebyCoeff(C(a), κ) = 0 for κ ≠ 0, and = a for κ = 0
    -- So the sum collapses to λ_0 · a · T_0 = 1 · a · 1 = C(a)
    have h0_mem : (0 : Fin n → ℕ) ∈ multiIndices n r :=
      multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
    rw [Finset.sum_eq_single 0
      (fun κ hκ hκ0 => by
        rw [chebyCoeff_const_eq_zero r a κ hκ0 hκ, mul_zero, map_zero, zero_mul])
      (fun h => absurd h0_mem h)]
    -- Now: C(jacksonCoeffMulti 0 r * chebyCoeff ... 0) * chebyshevMulti 0 = C(a)
    -- chebyCoeff(C(a), 0) = a (from orthogonality)
    have hc0 : chebyCoeff n r (MvPolynomial.C a) 0 = a := by
      have : MvPolynomial.C a =
          MvPolynomial.C a * chebyshevMulti (0 : Fin n → ℕ) := by
        simp [chebyshevMulti, chebyshevT_zero, embedUnivariate]
      rw [this, chebyCoeff_C_mul, chebyCoeff_chebyshev r 0 0 h0_mem h0_mem,
          if_pos rfl, mul_one]
    -- jacksonCoeffMulti 0 r = ∏ i, jacksonCoeff 0 r = ∏ i, 1 = 1
    have hj0 : jacksonCoeffMulti (0 : Fin n → ℕ) r = 1 := by
      unfold jacksonCoeffMulti
      simp [jacksonCoeff]
    -- chebyshevMulti 0 = 1
    have hT0 : chebyshevMulti (0 : Fin n → ℕ) = (1 : MvPolynomial (Fin n) ℝ) := by
      simp [chebyshevMulti, chebyshevT_zero, embedUnivariate]
    rw [hc0, hj0, one_mul, hT0, mul_one]
  -- Now use left inverse
  have hinv := kernelOperator_inv_left r (MvPolynomial.C a) hCa_deg
  rw [hKCa] at hinv
  exact hinv

/-- K_r⁻¹(p) - p only depends on the non-constant Chebyshev coefficients of p:
    K_r⁻¹(p) - p = ∑_{κ ≠ 0, κ ∈ MI(n,r)} c_κ(1/λ_κ - 1) T_κ. -/
private theorem kernelOperatorInv_sub_expansion (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) :
    kernelOperatorInv n r p - p =
    ∑ κ ∈ (multiIndices n r).filter (fun κ => κ ≠ 0),
      MvPolynomial.C (chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)) *
      chebyshevMulti κ := by
  -- Step 1: K_r⁻¹(p) - p = ∑_{all κ} c_κ(1/λ_κ - 1) T_κ
  have hfull : kernelOperatorInv n r p - p =
      ∑ κ ∈ multiIndices n r,
        MvPolynomial.C (chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)) *
        chebyshevMulti κ := by
    have hp_expand := chebyshev_expansion r p hp
    unfold kernelOperatorInv
    conv_lhs => rhs; rw [hp_expand]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro κ hκ
    rw [← sub_mul, ← map_sub]
    congr 1; congr 1
    have hjpos : (0 : ℝ) < jacksonCoeffMulti κ r :=
      jacksonCoeffMulti_pos (fun i => (multiIndices_mem_iff.mp hκ).2 i)
    field_simp
  rw [hfull]
  -- Step 2: The κ = 0 term vanishes because 1/λ_0 - 1 = 0
  -- Split the sum into κ = 0 and κ ≠ 0
  rw [← Finset.sum_filter_add_sum_filter_not (multiIndices n r) (fun κ => κ ≠ 0)]
  -- The sum over κ = 0 (i.e., not (κ ≠ 0) means κ = 0) is zero
  suffices h0 : ∑ κ ∈ (multiIndices n r).filter (fun κ => ¬κ ≠ 0),
      MvPolynomial.C (chebyCoeff n r p κ * (1 / jacksonCoeffMulti κ r - 1)) *
      chebyshevMulti κ = 0 by
    rw [h0, add_zero]
  -- The filter ¬(κ ≠ 0) contains only κ = 0
  have hfilt : (multiIndices n r).filter (fun κ => ¬κ ≠ 0) = {0} := by
    ext κ; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl
      exact ⟨multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩, rfl⟩
  rw [hfilt, Finset.sum_singleton]
  -- jacksonCoeffMulti 0 r = 1, so 1/1 - 1 = 0
  have hj0 : jacksonCoeffMulti (0 : Fin n → ℕ) r = 1 := by
    unfold jacksonCoeffMulti; simp [jacksonCoeff]
  rw [hj0]; norm_num

/-- The sum in kernel_property_P2, bounded using inverse_eigenvalue_bound
    and the structure of constC, gives a bound in terms of constC/r². -/
private theorem P2_sum_bound (r d : ℕ) (hr : Real.pi * d * Real.sqrt (2 * n) ≤ r) :
    ∑ κ ∈ multiIndices n d,
      (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
      |1 - 1 / jacksonCoeffMulti κ r| ≤
    constC n d / (r : ℝ) ^ 2 := by
  -- Each |1 - 1/λ_κ| ≤ 2nπ²d²/r² by inverse_eigenvalue_bound
  -- Step 1: Bound each term
  have hterm : ∀ κ ∈ multiIndices n d,
      (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
      |1 - 1 / jacksonCoeffMulti κ r| ≤
      (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
      (2 * n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2) := by
    intro κ hκ
    apply mul_le_mul_of_nonneg_left (inverse_eigenvalue_bound κ hκ hr) (by positivity)
  -- Step 2: Sum bound
  calc ∑ κ ∈ multiIndices n d,
        (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
        |1 - 1 / jacksonCoeffMulti κ r|
      ≤ ∑ κ ∈ multiIndices n d,
        (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
        (2 * n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2) :=
      Finset.sum_le_sum hterm
    _ = (∑ κ ∈ multiIndices n d,
        (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) *
        (2 * n * Real.pi ^ 2 * d ^ 2 / (r : ℝ) ^ 2) := by
      rw [← Finset.sum_mul]
    _ ≤ ((multiIndices n d).card *
        Finset.sup' (multiIndices n d)
          ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
          (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2))) *
        (2 * ↑n * Real.pi ^ 2 * ↑d ^ 2 / (↑r) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      -- ∑ f(κ) ≤ |S| * max f(κ)
      have hne : (multiIndices n d).Nonempty :=
        ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
      calc ∑ κ ∈ multiIndices n d,
            (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)
          ≤ ∑ _κ ∈ multiIndices n d,
            Finset.sup' (multiIndices n d) hne
              (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) :=
          Finset.sum_le_sum (fun κ hκ =>
            Finset.le_sup' (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) hκ)
        _ = (multiIndices n d).card *
            Finset.sup' (multiIndices n d) hne
              (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = constC n d / (r : ℝ) ^ 2 := by
      unfold constC; ring

/-- polySupNorm of the centered polynomial g = f - C((fmin+fmax)/2) is ≤ Δ/2 -/
private theorem polySupNorm_centered_le (f : MvPolynomial (Fin n) ℝ) :
    polySupNorm (f - MvPolynomial.C ((polyMin f + polyMax f) / 2)) ≤
    (polyMax f - polyMin f) / 2 := by
  apply polySupNorm_le_of_bound
  intro x hx
  simp only [map_sub, MvPolynomial.eval_C]
  have hmin := polyMin_le_eval f x hx
  obtain ⟨_, _, hmax_eq⟩ := polyMax_mem f
  have heval_le : MvPolynomial.eval x f ≤ polyMax f := by
    exact le_csSup
      (Hypercube_compact.image (MvPolynomial.continuous_eval f)).bddAbove ⟨x, hx, rfl⟩
  rw [abs_le]
  constructor <;> linarith

/-- Generalized Chebyshev coefficient bound (without normalization):
    |chebyCoeff(p, κ)|² ≤ 2^{w(κ)} · (polySupNorm p)².
    Combines chebyCoeff_sq_le. -/
private theorem chebyCoeff_abs_le_supnorm (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) (κ : Fin n → ℕ) (hκ : κ ∈ multiIndices n r) :
    |chebyCoeff n r p κ| ≤ (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) * polySupNorm p := by
  -- polySupNorm p ≥ 0
  have hc_nonneg : 0 ≤ polySupNorm p := by
    obtain ⟨x, hx⟩ := Hypercube_nonempty (n := n)
    exact le_csSup_of_le
      (Hypercube_compact.image
        (continuous_abs.comp (MvPolynomial.continuous_eval p))).bddAbove
      ⟨x, hx, rfl⟩ (abs_nonneg _)
  by_cases hc : polySupNorm p = 0
  · -- polySupNorm = 0: scale p by N to get ‖N·p‖ = 0 ≤ 1,
    -- chebyCoeff_bound gives |N · c_κ| ≤ 2^{w/2} for all N, so c_κ = 0
    rw [hc, mul_zero, abs_nonpos_iff]
    suffices h : ∀ ε : ℝ, 0 < ε → |chebyCoeff n r p κ| ≤ ε by
      by_contra hne
      have habs_pos : 0 < |chebyCoeff n r p κ| := by positivity
      linarith [h _ (half_pos habs_pos)]
    intro ε hε
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) := by positivity
    -- Scale p by N = 2^{w/2}/ε, so C(N)*p has norm 0 ≤ 1
    -- chebyCoeff_bound gives N*|c_κ| ≤ 2^{w/2}, i.e., |c_κ| ≤ ε
    set N := (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) / ε with hN_def
    have hN_pos : 0 < N := div_pos h2pos hε
    have hNp_deg : (MvPolynomial.C N * p).totalDegree ≤ r := by
      calc (MvPolynomial.C N * p).totalDegree
          ≤ (MvPolynomial.C N).totalDegree + p.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = p.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ r := hp
    have hNp_norm : polySupNorm (MvPolynomial.C N * p) ≤ 1 := by
      apply polySupNorm_le_of_bound
      intro x hx
      rw [map_mul, MvPolynomial.eval_C, abs_mul]
      have heval := polySupNorm_eval_le p 0 (by rw [hc]) x hx
      rw [abs_nonpos_iff.mp heval, abs_zero, mul_zero]
      exact zero_le_one
    have hbound := chebyCoeff_bound r _ hNp_deg hNp_norm κ hκ
    rw [chebyCoeff_C_mul, abs_mul, abs_of_pos hN_pos] at hbound
    -- N * |c_κ| ≤ 2^{w/2}, so |c_κ| ≤ 2^{w/2} / N = ε
    have hle_div : |chebyCoeff n r p κ| ≤ (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) / N := by
      rw [le_div_iff₀ hN_pos]; linarith
    calc |chebyCoeff n r p κ|
        ≤ (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) / N := hle_div
      _ = ε := by rw [hN_def, div_div_cancel₀ (ne_of_gt h2pos)]
  · -- polySupNorm p > 0: normalize p to q = C(1/c) * p with ‖q‖ ≤ 1
    have hc_pos : 0 < polySupNorm p := lt_of_le_of_ne hc_nonneg (Ne.symm hc)
    set c := polySupNorm p with hc_def
    set q := MvPolynomial.C (1 / c) * p with hq_def
    have hq_deg : q.totalDegree ≤ r := by
      calc q.totalDegree
          ≤ (MvPolynomial.C (1 / c)).totalDegree + p.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = p.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ r := hp
    have hq_norm : polySupNorm q ≤ 1 := by
      apply polySupNorm_le_of_bound
      intro x hx
      rw [hq_def, map_mul, MvPolynomial.eval_C, abs_mul, abs_of_pos (by positivity)]
      rw [one_div, inv_mul_le_iff₀ hc_pos, mul_one]
      exact polySupNorm_eval_le p c le_rfl x hx
    have hqc : chebyCoeff n r q κ = (1 / c) * chebyCoeff n r p κ := by
      rw [hq_def]; exact chebyCoeff_C_mul r (1 / c) p κ
    have hbound := chebyCoeff_bound r q hq_deg hq_norm κ hκ
    rw [hqc, abs_mul, abs_of_pos (by positivity)] at hbound
    calc |chebyCoeff n r p κ|
        = c * ((1 / c) * |chebyCoeff n r p κ|) := by field_simp
      _ ≤ c * (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hbound hc_pos.le
      _ = (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) * c := mul_comm _ _

/-! ## P2 verification -/

/-- P2 verification for the outline lemma: the key estimate that connects
    the Chebyshev coefficient bound with the constC/r² bound for the shifted
    polynomial Ft.
    Key insight: K_r⁻¹(Ft) - Ft only involves non-constant Chebyshev coefficients,
    which equal those of f. Center f to g = f - C((fmin+fmax)/2) with
    ‖g‖_∞ = Δ/2. Then the bound follows from triangle inequality +
    chebyCoeff_bound applied to g + inverse_eigenvalue_bound + constC definition. -/
theorem P2_outline_verification (r d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (hd : f.totalDegree ≤ d) (hdr : d ≤ r)
    (hfr : f.totalDegree ≤ r)
    (hr : Real.pi * d * Real.sqrt (2 * n) ≤ r) :
    let ε := constC n d / (r : ℝ) ^ 2
    let Ft := f - MvPolynomial.C (polyMin f) +
      MvPolynomial.C (ε * (polyMax f - polyMin f))
    polySupNorm (kernelOperatorInv n r Ft - Ft) ≤
      ε * (polyMax f - polyMin f) := by
  -- Introduce local abbreviations
  intro ε Ft
  set Delta := polyMax f - polyMin f with hDelta_def
  -- Delta ≥ 0
  have hDelta_nonneg : 0 ≤ Delta := sub_nonneg.mpr (polyMin_le_polyMax f)
  -- Step 1: Ft has totalDegree ≤ r
  have hFt_deg : Ft.totalDegree ≤ r := by
    calc Ft.totalDegree
        ≤ max (f - MvPolynomial.C (polyMin f)).totalDegree
          (MvPolynomial.C (ε * Delta)).totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ ≤ max f.totalDegree 0 := by
        apply max_le_max
        · exact MvPolynomial.totalDegree_sub_C_le _ _
        · exact le_of_eq (MvPolynomial.totalDegree_C _)
      _ ≤ r := by simp [hfr]
  -- Step 2: The centered polynomial g = f - C((fmin+fmax)/2)
  set mid := (polyMin f + polyMax f) / 2 with hmid_def
  set g := f - MvPolynomial.C mid with hg_def
  -- g has degree ≤ d ≤ r
  have hg_deg : g.totalDegree ≤ d := by
    calc g.totalDegree ≤ f.totalDegree := MvPolynomial.totalDegree_sub_C_le _ _
      _ ≤ d := hd
  have hg_deg_r : g.totalDegree ≤ r := le_trans hg_deg hdr
  -- polySupNorm(g) ≤ Delta/2
  have hg_norm : polySupNorm g ≤ Delta / 2 := polySupNorm_centered_le f
  -- Step 3: The key bound
  -- For each κ ≠ 0 in multiIndices n d:
  --   chebyCoeff(Ft, κ) = chebyCoeff(g, κ)  (constants cancel for κ ≠ 0)
  --   |chebyCoeff(g, κ)| ≤ 2^{w(κ)/2} · polySupNorm(g) ≤ 2^{w(κ)/2} · Delta/2
  -- K_r⁻¹(Ft) - Ft = ∑_κ chebyCoeff(Ft,κ)·(1/λ_κ-1)·T_κ (κ=0 vanishes since 1/λ₀-1=0)
  -- By triangle inequality + |T_κ| ≤ 1:
  --   polySupNorm(K_r⁻¹(Ft)-Ft) ≤ ∑_{κ≠0} |chebyCoeff(g,κ)| · |1/λ_κ-1|
  --   ≤ (Delta/2) · ∑_κ 2^{w(κ)/2} · |1-1/λ_κ|
  --   ≤ (Delta/2) · constC/r²     (by P2_sum_bound)
  -- Step 3a: Apply the P2 sum bound
  have hP2_sum := P2_sum_bound r d hr
  -- Step 3b: Assemble the key bound
  -- polySupNorm g ≥ 0
  have hg_norm_nonneg : 0 ≤ polySupNorm g := by
    obtain ⟨x, hx⟩ := Hypercube_nonempty (n := n)
    exact le_csSup_of_le
      (Hypercube_compact.image
        (continuous_abs.comp (MvPolynomial.continuous_eval g))).bddAbove
      ⟨x, hx, rfl⟩ (abs_nonneg _)
  -- constC/r² ≥ 0
  have constC_div_nonneg : 0 ≤ constC n d / (r : ℝ) ^ 2 := by
    apply div_nonneg _ (sq_nonneg _)
    unfold constC
    apply mul_nonneg (mul_nonneg _ _) (by positivity)
    · exact Nat.cast_nonneg _
    · have h0_mem : (fun (_ : Fin n) => 0) ∈ multiIndices n d :=
        multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
      exact le_of_lt (lt_of_lt_of_le (by positivity : (0:ℝ) < _)
        (Finset.le_sup' (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) h0_mem))
  have key : polySupNorm (kernelOperatorInv n r Ft - Ft) ≤
      (Delta / 2) * (constC n d / (r : ℝ) ^ 2) := by
    -- Step A: Reduce to K_r⁻¹(g) - g via centering
    have hFt_eq : Ft = f + MvPolynomial.C (-polyMin f + ε * Delta) := by
      simp [Ft, Delta]; ring
    have hFt_sub : kernelOperatorInv n r Ft - Ft =
        kernelOperatorInv n r f - f := by
      rw [hFt_eq]; exact kernelOperatorInv_sub_add_const r f _ hfr
    have hf_eq : f = g + MvPolynomial.C mid := by rw [hg_def]; ring
    have hg_sub : kernelOperatorInv n r f - f =
        kernelOperatorInv n r g - g := by
      conv_lhs => rw [hf_eq]
      exact kernelOperatorInv_sub_add_const r g mid hg_deg_r
    rw [hFt_sub, hg_sub]
    -- Step B: Expand K_r⁻¹(g) - g
    have hexpand := kernelOperatorInv_sub_expansion r g hg_deg_r
    rw [hexpand]
    -- Step C: Bound pointwise
    apply polySupNorm_le_of_bound
    intro x hx
    rw [map_sum]
    -- Pointwise bound: triangle ineq + |T_κ| ≤ 1
    have hpw_bound :
        |∑ κ ∈ (multiIndices n r).filter (fun κ => κ ≠ 0),
          MvPolynomial.eval x
            (MvPolynomial.C (chebyCoeff n r g κ *
              (1 / jacksonCoeffMulti κ r - 1)) * chebyshevMulti κ)|
        ≤ ∑ κ ∈ (multiIndices n r).filter (fun κ => κ ≠ 0),
          |chebyCoeff n r g κ| * |1 - 1 / jacksonCoeffMulti κ r| := by
      calc _ ≤ ∑ κ ∈ (multiIndices n r).filter (fun κ => κ ≠ 0),
            |MvPolynomial.eval x
              (MvPolynomial.C (chebyCoeff n r g κ *
                (1 / jacksonCoeffMulti κ r - 1)) * chebyshevMulti κ)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum; intro κ _
          rw [map_mul, MvPolynomial.eval_C, abs_mul]
          calc |chebyCoeff n r g κ * (1 / jacksonCoeffMulti κ r - 1)| *
                  |MvPolynomial.eval x (chebyshevMulti κ)|
              ≤ |chebyCoeff n r g κ * (1 / jacksonCoeffMulti κ r - 1)| * 1 :=
                mul_le_mul_of_nonneg_left
                  (chebyshevMulti_bounded κ x hx) (abs_nonneg _)
            _ = |chebyCoeff n r g κ| * |1 - 1 / jacksonCoeffMulti κ r| := by
              rw [mul_one, abs_mul]; congr 1
              rw [show 1 / jacksonCoeffMulti κ r - 1 =
                -(1 - 1 / jacksonCoeffMulti κ r) from by ring, abs_neg]
    calc |∑ κ ∈ (multiIndices n r).filter (fun κ => κ ≠ 0),
          MvPolynomial.eval x
            (MvPolynomial.C (chebyCoeff n r g κ *
              (1 / jacksonCoeffMulti κ r - 1)) * chebyshevMulti κ)|
        ≤ ∑ κ ∈ (multiIndices n r).filter (fun κ => κ ≠ 0),
          |chebyCoeff n r g κ| * |1 - 1 / jacksonCoeffMulti κ r| :=
        hpw_bound
      -- Step D: Restrict sum to multiIndices n d (chebyCoeff = 0 for deg > d)
      _ = ∑ κ ∈ (multiIndices n d).filter (fun κ => κ ≠ 0),
          |chebyCoeff n r g κ| * |1 - 1 / jacksonCoeffMulti κ r| := by
        symm; apply Finset.sum_subset
        · intro κ hκ; rw [Finset.mem_filter] at hκ ⊢
          exact ⟨by
            rw [multiIndices_mem_iff] at hκ ⊢
            exact ⟨le_trans hκ.1.1 hdr, fun i => le_trans (hκ.1.2 i) hdr⟩, hκ.2⟩
        · intro κ hκ_r hκ_not_d
          have hκ_ne0 := (Finset.mem_filter.mp hκ_r).2
          have hκ_deg_gt : d < multiDegree κ := by
            by_contra h; push Not at h
            exact hκ_not_d (Finset.mem_filter.mpr ⟨multiDegree_le_mem h, hκ_ne0⟩)
          rw [chebyCoeff_zero_of_degree_lt r g κ (by omega), abs_zero, zero_mul]
      -- Step E: Bound |chebyCoeff(g,κ)| ≤ 2^{w/2} * polySupNorm g
      _ ≤ ∑ κ ∈ (multiIndices n d).filter (fun κ => κ ≠ 0),
          ((2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) * polySupNorm g) *
          |1 - 1 / jacksonCoeffMulti κ r| := by
        apply Finset.sum_le_sum; intro κ hκ
        have hκ_d := (Finset.mem_filter.mp hκ).1
        have hκ_r : κ ∈ multiIndices n r := by
          rw [multiIndices_mem_iff] at hκ_d ⊢
          exact ⟨le_trans hκ_d.1 hdr, fun i => le_trans (hκ_d.2 i) hdr⟩
        exact mul_le_mul_of_nonneg_right
          (chebyCoeff_abs_le_supnorm r g hg_deg_r κ hκ_r) (abs_nonneg _)
      -- Step F: Factor out polySupNorm g, extend to full multiIndices n d
      _ = polySupNorm g *
          ∑ κ ∈ (multiIndices n d).filter (fun κ => κ ≠ 0),
            (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
            |1 - 1 / jacksonCoeffMulti κ r| := by
        rw [Finset.mul_sum]; congr 1; ext κ; ring
      _ ≤ polySupNorm g *
          ∑ κ ∈ multiIndices n d,
            (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2) *
            |1 - 1 / jacksonCoeffMulti κ r| := by
        apply mul_le_mul_of_nonneg_left _ hg_norm_nonneg
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro κ _ _; exact mul_nonneg (by positivity) (abs_nonneg _)
      -- Step G: Apply P2_sum_bound
      _ ≤ polySupNorm g * (constC n d / (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hP2_sum hg_norm_nonneg
      _ ≤ (Delta / 2) * (constC n d / (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hg_norm constC_div_nonneg
  -- Step 4: (Delta/2) · constC/r² ≤ constC/r² · Delta = ε · Delta
  -- because Delta/2 ≤ Delta (since Delta ≥ 0)
  -- Step 4: (Delta/2) * constC/r² ≤ ε * Delta
  -- When r > 0: constC/r² ≥ 0 and Delta/2 * K ≤ K * Delta since Delta ≥ 0
  -- When r = 0: Lean's div by 0 gives constC/0 = 0, so both sides ≤ 0
  have constC_nonneg : 0 ≤ constC n d := by
    unfold constC
    apply mul_nonneg (mul_nonneg _ _) (by positivity)
    · exact Nat.cast_nonneg _
    · have hne : (multiIndices n d).Nonempty :=
        ⟨0, multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩⟩
      have h0_mem : (fun (_ : Fin n) => 0) ∈ multiIndices n d :=
        multiIndices_mem_iff.mpr ⟨by simp [multiDegree], fun _ => Nat.zero_le _⟩
      have h0_val : (0 : ℝ) < (2 : ℝ) ^ ((hammingWeight (fun (_ : Fin n) => 0) : ℝ) / 2) :=
        by positivity
      exact le_of_lt (lt_of_lt_of_le h0_val
        (Finset.le_sup' (fun κ => (2 : ℝ) ^ ((hammingWeight κ : ℝ) / 2)) h0_mem))
  have hkey_rhs : (Delta / 2) * (constC n d / (r : ℝ) ^ 2) ≤ ε * Delta := by
    have hcr : 0 ≤ constC n d / (↑r) ^ 2 := div_nonneg constC_nonneg (sq_nonneg _)
    nlinarith [mul_comm (Delta / 2) (constC n d / (↑r) ^ 2)]
  linarith


end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.SlotLaurent2022.MainResults
section
/-
  OptimalConvergenceRates/SlotLaurent2022/MainResults.lean

  Public Slot-Laurent 2022 convergence-rate and Schmuedgen membership theorems.
-/


open MvPolynomial Finset Real

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-! ## Main Theorem (Theorem 2) -/

/-- Theorem 2 (Main): For a polynomial f of degree d, for all r ≥ πd√(2n):
    f_min - f_{(r+1)n} ≤ C(n,d)/r² · (f_max - f_min) -/
theorem upperBoundConvergenceRateBoxPreo (f : MvPolynomial (Fin n) ℝ) (d r : ℕ)
    (hd : f.totalDegree ≤ d)
    (hr : Real.pi * d * Real.sqrt (2 * n) ≤ r)
    (hfmax : polyMin f < polyMax f) :
    ↑(polyMin f - constC n d / (r : ℝ) ^ 2 * (polyMax f - polyMin f)) ≤
    lasserre_bound_box_preo f ((r + 1) * n) := by
  -- Step 0: Derive d > 0, n > 0 from hfmax (nonconstant poly needs d,n > 0)
  have hd_pos : 0 < d := by
    by_contra hd0; push Not at hd0; exfalso
    have hfz : f.totalDegree = 0 := by omega
    set c := f.coeff 0
    have hfeq : f = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hfz
    obtain ⟨x, hx, hmin⟩ := polyMin_mem f
    obtain ⟨y, hy, hmax⟩ := polyMax_mem f
    rw [hfeq] at hfmax hmin hmax
    rw [MvPolynomial.eval_C] at hmin hmax
    linarith
  have hn_pos : 0 < n := by
    by_contra hn0; push Not at hn0; interval_cases n; exfalso
    obtain ⟨x, hx, hmin⟩ := polyMin_mem f
    obtain ⟨y, hy, hmax⟩ := polyMax_mem f
    have heq : x = y := Subsingleton.elim x y
    linarith [show MvPolynomial.eval x f = MvPolynomial.eval y f by rw [heq]]
  -- Step 1: Derive d ≤ r from hr (using n > 0)
  have hdr : d ≤ r := by
    by_contra h; push Not at h
    have hd_pos' : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ 2 * n by omega))
    have : (d : ℝ) ≤ Real.pi * d * Real.sqrt (2 * n) := by
      calc (d : ℝ) = 1 * d * 1 := by ring
        _ ≤ Real.pi * d * Real.sqrt (2 * n) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right
              (by linarith [Real.pi_gt_three]) hd_pos'.le) hsqrt
              (by linarith) (by positivity)
    linarith [show (r : ℝ) < (d : ℝ) from by exact_mod_cast h]
  have hfr : f.totalDegree ≤ r := le_trans hd hdr
  have hr_pos : 0 < r := by omega
  -- Step 2: Apply outline_lemma with ε = constC n d / r²
  exact outline_lemma f r (constC n d / (r : ℝ) ^ 2)
    (div_pos (constC_pos n d hn_pos hd_pos) (sq_pos_of_pos (Nat.cast_pos.mpr hr_pos)))
    hfr
    (fun p hp hn => kernel_property_P1 r p hp hn)
    (P2_outline_verification r d f hd hdr hfr hr)


/-! ## Corollary: Degree bound for Schmüdgen certificates -/

/-- Corollary: If f ≥ 0 on B^n, then for any η > 0,
    f + η ∈ Q(B^n)_{(r+1)n} for all r ≥ max{πd√(2n), √(C(n,d)(f_max-f_min)/η)} -/
theorem upperBoundMembershipBoxPreo (f : MvPolynomial (Fin n) ℝ) (d r : ℕ) (η : ℝ)
    (hd : f.totalDegree ≤ d)
    (hη : 0 < η)
    (hf_nonneg : IsNonnegOn f (Hypercube n))
    (hr1 : Real.pi * d * Real.sqrt (2 * n) ≤ r)
    (hr2 : Real.sqrt (constC n d * (polyMax f - polyMin f) / η) ≤ r) :
    (f + MvPolynomial.C η) ∈ BoxPreordering n ((r + 1) * n) := by
  -- Edge case: n = 0 (f is constant, f + η is a positive constant in BoxPreordering)
  by_cases hn0 : n = 0
  · subst hn0
    -- n = 0: f is a poly in 0 variables, hence constant
    set c := f.coeff 0
    have hf_const : f = MvPolynomial.C c := by
      ext m; rw [show m = 0 from Subsingleton.elim m 0]; simp [c, MvPolynomial.coeff_C]
    have hc_nonneg : 0 ≤ c := by
      obtain ⟨x, hx⟩ := Hypercube_nonempty (n := 0)
      have := hf_nonneg x hx; rw [hf_const, MvPolynomial.eval_C] at this; exact this
    rw [hf_const, ← MvPolynomial.C_add]
    exact positive_const_in_box_preordering (by linarith) 0 _
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Edge case: d = 0 (f is constant with f ≥ 0, f + C(η) > 0, in BoxPreordering)
  by_cases hd0 : d = 0
  · subst hd0
    -- d = 0: f has totalDegree ≤ 0, so f is constant
    set c := f.coeff 0
    have hf_const : f = MvPolynomial.C c :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    have hc_nonneg : 0 ≤ c := by
      obtain ⟨x, hx⟩ := Hypercube_nonempty (n := n)
      have := hf_nonneg x hx; rw [hf_const, MvPolynomial.eval_C] at this; exact this
    rw [hf_const, ← MvPolynomial.C_add]
    exact positive_const_in_box_preordering (by linarith) n _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  -- Step 1: Derive d ≤ r from hr1 (using n > 0)
  have hdr : d ≤ r := by
    by_contra h; push Not at h
    have hd_pos' : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ 2 * n by omega))
    have : (d : ℝ) ≤ Real.pi * d * Real.sqrt (2 * n) := by
      calc (d : ℝ) = 1 * d * 1 := by ring
        _ ≤ Real.pi * d * Real.sqrt (2 * n) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right
              (by linarith [Real.pi_gt_three]) hd_pos'.le) hsqrt
              (by linarith) (by positivity)
    linarith [show (r : ℝ) < (d : ℝ) from by exact_mod_cast h]
  have hfr : f.totalDegree ≤ r := le_trans hd hdr
  have hr_pos : 0 < r := by omega
  -- Step 2: Get preordering membership from outline_lemma_box_preordering
  set ε := constC n d / (r : ℝ) ^ 2
  have hε_pos : 0 < ε :=
    div_pos (constC_pos n d hn_pos hd_pos) (sq_pos_of_pos (Nat.cast_pos.mpr hr_pos))
  have hfeas : (f - MvPolynomial.C (polyMin f - ε * (polyMax f - polyMin f))) ∈
      BoxPreordering n ((r + 1) * n) :=
    outline_lemma_box_preordering f r ε hε_pos hfr
      (fun p hp hn => kernel_property_P1 r p hp hn)
      (P2_outline_verification r d f hd hdr hfr hr1)
  -- Step 3: polyMin f - ε * Δ ≥ -η
  have hfmin_nonneg : 0 ≤ polyMin f := by
    obtain ⟨x, hx, heval⟩ := polyMin_mem f
    rw [← heval]; exact hf_nonneg x hx
  have hΔ_nonneg : 0 ≤ polyMax f - polyMin f := by linarith [polyMin_le_polyMax f]
  have hε_Δ_le_η : ε * (polyMax f - polyMin f) ≤ η := by
    by_cases hr0' : (r : ℝ) = 0
    · simp [ε, hr0']; linarith
    · have hr_pos' : (0 : ℝ) < r := lt_of_le_of_ne (Nat.cast_nonneg r) (Ne.symm hr0')
      have hr2_sq : constC n d * (polyMax f - polyMin f) / η ≤ (r : ℝ) ^ 2 :=
        (Real.sqrt_le_left (Nat.cast_nonneg r)).mp hr2
      rw [div_le_iff₀ hη] at hr2_sq
      change constC n d / (r : ℝ) ^ 2 * (polyMax f - polyMin f) ≤ η
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr_pos')]
      linarith
  have hbound : -η ≤ polyMin f - ε * (polyMax f - polyMin f) := by linarith
  -- Step 4: By downward closure, -η is feasible
  have hdown := lasserre_feasible_downward hbound hfeas
  -- Step 5: f - C(-η) = f + C(η)
  have : f + MvPolynomial.C η = f - MvPolynomial.C (-η) := by simp [map_neg]
  rw [this]; exact hdown


end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.BaldiSlot2024.ScaledSchmudgen
section
/-
  OptimalConvergenceRates/BaldiSlot2024/ScaledSchmudgen.lean

  Scaled-box Schmuedgen certificates on [-eta, eta]^n used in the Baldi-Slot upper bound.
-/




open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-! ## Scaled generators eta^2 - x_i^2 -/

/-- The i-th scaled generator g_i^eta(x) = C(eta^2) - X_i^2 -/
def ScaledBoxGenerator (η : ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (η ^ 2) - (X i) ^ 2

/-- Product of scaled generators over a subset J -/
def ScaledBoxGeneratorProd (η : ℝ) (J : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ J, ScaledBoxGenerator η j

theorem ScaledBoxGenerator_eval (η : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    MvPolynomial.eval x (ScaledBoxGenerator η i) = η ^ 2 - (x i) ^ 2 := by
  simp [ScaledBoxGenerator, map_sub, MvPolynomial.eval_C, map_pow, eval_X]

theorem ScaledBoxGenerator_nonneg_on_ScaledHypercube (η : ℝ) (_hη : 0 ≤ η) (i : Fin n)
    (x : Fin n → ℝ) (hx : x ∈ ScaledHypercube η n) :
    0 ≤ MvPolynomial.eval x (ScaledBoxGenerator η i) := by
  rw [ScaledBoxGenerator_eval]
  have hi := ((ScaledHypercube_mem_iff η x).mp hx i)
  nlinarith [hi.1, hi.2, sq_abs (x i)]

theorem ScaledBoxGeneratorProd_nonneg_on_ScaledHypercube (η : ℝ) (hη : 0 ≤ η)
    (J : Finset (Fin n)) (x : Fin n → ℝ) (hx : x ∈ ScaledHypercube η n) :
    0 ≤ MvPolynomial.eval x (ScaledBoxGeneratorProd η J) := by
  unfold ScaledBoxGeneratorProd
  rw [map_prod]
  exact Finset.prod_nonneg (fun j _ => ScaledBoxGenerator_nonneg_on_ScaledHypercube η hη j x hx)

theorem ScaledBoxGeneratorProd_empty (η : ℝ) :
    ScaledBoxGeneratorProd η (∅ : Finset (Fin n)) = 1 := by
  unfold ScaledBoxGeneratorProd; exact Finset.prod_empty

theorem ScaledBoxGenerator_one (i : Fin n) :
    ScaledBoxGenerator 1 i = BoxSemialgebraicGenerator i := by
  simp [ScaledBoxGenerator, BoxSemialgebraicGenerator, one_pow, MvPolynomial.C_1]

/-! ## The scaled preordering T(eta^2 - x_1^2, ..., eta^2 - x_n^2)_r -/

/-- The truncated preordering with respect to scaled generators {eta^2 - x_i^2}.
    p is in the scaled preordering at level r iff
    p = sum_{J subseteq [n]} sigma_J * prod_{j in J} (C(eta^2) - X_j^2)
    with each sigma_J SOS and deg(sigma_J * g_J^eta) <= r. -/
def ScaledBoxPreordering (η : ℝ) (n : ℕ) (r : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  { p | ∃ (σ : Finset (Fin n) → MvPolynomial (Fin n) ℝ),
    (∀ J, IsSOS (σ J)) ∧
    (∀ J, (σ J * ScaledBoxGeneratorProd η J).totalDegree ≤ r) ∧
    p = ∑ J ∈ Finset.univ.powerset, σ J * ScaledBoxGeneratorProd η J }

private theorem ScaledBoxGeneratorProd_one (J : Finset (Fin n)) :
    ScaledBoxGeneratorProd 1 J = BoxSemialgebraicGeneratorProd J := by
  unfold ScaledBoxGeneratorProd BoxSemialgebraicGeneratorProd
  exact Finset.prod_congr rfl (fun j _ => ScaledBoxGenerator_one j)

theorem ScaledBoxPreordering_one : ScaledBoxPreordering 1 n r = BoxPreordering n r := by
  ext p
  unfold ScaledBoxPreordering BoxPreordering
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨σ, hsos, hdeg, hsum⟩
    refine ⟨σ, hsos, fun J => ?_, ?_⟩
    · rw [← ScaledBoxGeneratorProd_one J]; exact hdeg J
    · rw [hsum]; congr 1; ext J
      rw [ScaledBoxGeneratorProd_one]
  · rintro ⟨σ, hsos, hdeg, hsum⟩
    refine ⟨σ, hsos, fun J => ?_, ?_⟩
    · rw [ScaledBoxGeneratorProd_one]; exact hdeg J
    · rw [hsum]; congr 1; ext J
      rw [ScaledBoxGeneratorProd_one]

theorem ScaledBoxPreordering_subset_nonneg (η : ℝ) (hη : 0 ≤ η) :
    ScaledBoxPreordering η n r ⊆ { p | IsNonnegOn p (ScaledHypercube η n) } := by
  intro p ⟨σ, hsos, _, hsum⟩ x hx
  rw [hsum, map_sum]
  apply Finset.sum_nonneg
  intro J _
  rw [map_mul]
  exact mul_nonneg
    (IsSOS_nonneg _ (hsos J) x (Set.mem_univ _))
    (ScaledBoxGeneratorProd_nonneg_on_ScaledHypercube η hη J x hx)

theorem ScaledBoxPreordering_mono {η : ℝ} {r s : ℕ} (hrs : r ≤ s) :
    ScaledBoxPreordering η n r ⊆ ScaledBoxPreordering η n s := by
  intro p ⟨σ, hsos, hdeg, hsum⟩
  exact ⟨σ, hsos, fun J => le_trans (hdeg J) hrs, hsum⟩

/-! ## Scaling map infrastructure -/

/-- The polynomial scaling map: substitutes X_i ↦ C(c) * X_i.
    This sends a polynomial p(x) to p(c·x). -/
noncomputable def polyScale (c : ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i)

theorem polyScale_eval (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (polyScale c p) = MvPolynomial.eval (fun i => c * x i) p := by
  -- Both sides are AlgHom applications; use extensionality
  have : (MvPolynomial.aeval x).comp (polyScale c) =
      (MvPolynomial.aeval (fun i => c * x i) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polyScale, MvPolynomial.aeval_X, map_mul]
  have h := AlgHom.congr_fun this p
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] at h
  exact h

theorem polyScale_comp (a b : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    polyScale a (polyScale b p) = polyScale (b * a) p := by
  unfold polyScale
  show (aeval fun i => C a * X i)
         ((aeval fun i => C b * X i) p) =
       (aeval fun i => C (b * a) * X i) p
  have h := @MvPolynomial.bind₁_bind₁ (Fin n) (Fin n) ℝ _ (Fin n)
         (fun i => C b * X i) (fun i => C a * X i) p
  exact h.trans (by congr 1; ext i; simp [MvPolynomial.bind₁_X_right, MvPolynomial.C_mul'])

theorem polyScale_one (p : MvPolynomial (Fin n) ℝ) :
    polyScale 1 p = p := by
  unfold polyScale
  have : (fun i : Fin n => C (1 : ℝ) * X i) =
      (X : Fin n → MvPolynomial (Fin n) ℝ) := by
    ext i; simp [C_1]
  rw [this]
  simp [MvPolynomial.bind₁_X_left]

theorem polyScale_inv (c : ℝ) (hc : c ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    polyScale c⁻¹ (polyScale c p) = p := by
  rw [polyScale_comp, mul_inv_cancel₀ hc, polyScale_one]

theorem polyScale_inv' (c : ℝ) (hc : c ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    polyScale c (polyScale c⁻¹ p) = p := by
  rw [polyScale_comp, inv_mul_cancel₀ hc, polyScale_one]

/-- polyScale preserves the sum-of-squares property. -/
theorem polyScale_IsSOS (c : ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : IsSOS p) :
    IsSOS (polyScale c p) := by
  obtain ⟨m, q, rfl⟩ := hp
  exact ⟨m, fun i => polyScale c (q i), by
    simp only [map_sum, map_pow]⟩

/-- polyScale preserves totalDegree (at most). -/
theorem polyScale_totalDegree_le (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (polyScale c p).totalDegree ≤ p.totalDegree := by
  unfold polyScale
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro v hv
  rw [MvPolynomial.aeval_monomial]
  -- Need: totalDegree (C coeff * ∏ (C c * X i) ^ v i) ≤ totalDegree p
  -- Use smul: C coeff * prod = coeff • prod
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul']
  -- totalDegree (coeff • prod) ≤ totalDegree (prod) ≤ ∑ v i ≤ totalDegree p
  have hprod_deg : (Finsupp.prod v fun i k =>
      (MvPolynomial.C c * MvPolynomial.X i) ^ k).totalDegree ≤
      ∑ i ∈ v.support, v i := by
    change (∏ i ∈ v.support, (MvPolynomial.C c * MvPolynomial.X i) ^ v i).totalDegree ≤ _
    calc (∏ i ∈ v.support, (MvPolynomial.C c * MvPolynomial.X i) ^ v i).totalDegree
        ≤ ∑ i ∈ v.support, ((MvPolynomial.C c * MvPolynomial.X i) ^ v i).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ v.support, v i := by
          apply Finset.sum_le_sum
          intro i _
          calc ((MvPolynomial.C c * MvPolynomial.X i) ^ v i).totalDegree
              ≤ v i * (MvPolynomial.C c * MvPolynomial.X i).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ ≤ v i * ((MvPolynomial.C c).totalDegree +
                  (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree) :=
                Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_mul _ _)
            _ = v i * (0 + 1) := by
                rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
            _ = v i := by ring
  have hsum_eq : ∑ i ∈ v.support, v i = v.sum (fun _ e => e) := by simp [Finsupp.sum]
  calc (MvPolynomial.coeff v p • Finsupp.prod v fun i k =>
          (MvPolynomial.C c * MvPolynomial.X i) ^ k).totalDegree
      ≤ (Finsupp.prod v fun i k =>
          (MvPolynomial.C c * MvPolynomial.X i) ^ k).totalDegree :=
        MvPolynomial.totalDegree_smul_le _ _
    _ ≤ ∑ i ∈ v.support, v i := hprod_deg
    _ = v.sum (fun _ e => e) := hsum_eq
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hv

/-- Scaling the standard generator: polyScale c⁻¹ (1 - X_i²) = C(c⁻²) · (C(c²) - X_i²). -/
theorem polyScale_inv_generator (c : ℝ) (hc : c ≠ 0) (i : Fin n) :
    polyScale c⁻¹ (BoxSemialgebraicGenerator i) =
      MvPolynomial.C (c⁻¹ ^ 2) * ScaledBoxGenerator c i := by
  unfold polyScale BoxSemialgebraicGenerator ScaledBoxGenerator
  simp only [map_sub, map_one, map_pow, MvPolynomial.aeval_X]
  -- Goal: 1 - (C c⁻¹ * X i)^2 = C(c⁻¹)^2 * (C(c^2) - X i^2)
  rw [mul_pow, mul_sub, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow]
  -- Goal: 1 - C(c⁻¹^2) * (X i)^2 = C(c⁻¹^2) * C(c^2) - C(c⁻¹^2) * X i^2
  congr 1
  rw [← MvPolynomial.C_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc), MvPolynomial.C_1]

/-- Scaling the standard generator product. -/
theorem polyScale_inv_generatorProd (c : ℝ) (hc : c ≠ 0) (J : Finset (Fin n)) :
    polyScale c⁻¹ (BoxSemialgebraicGeneratorProd J) =
      MvPolynomial.C (c⁻¹ ^ (2 * J.card)) * ScaledBoxGeneratorProd c J := by
  unfold BoxSemialgebraicGeneratorProd ScaledBoxGeneratorProd
  rw [map_prod]
  -- ∏ j ∈ J, polyScale c⁻¹ (BoxSemialgebraicGenerator j) =
  --   C(c⁻¹^(2*|J|)) * ∏ j ∈ J, ScaledBoxGenerator c j
  simp_rw [polyScale_inv_generator c hc]
  -- The product of the constant factors is C(c⁻¹^(2*|J|)); the remaining
  -- factors give the scaled generator product.
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, ← MvPolynomial.C_pow, ← pow_mul]

/-! ## ArXiv v3, Corollary 22: Scaled Schmüdgen theorem -/

/-- **ArXiv v3, Corollary 22** (scaled Schmüdgen): If f > 0 on [-η,η]^n with
    η > 0, then
    f ∈ T(η²-x₁²,...,η²-xₙ²)_{(r+1)n} for r sufficiently large.
    Proof by change of variables g(x) = f(η·x), applying `upperBoundMembershipBoxPreo`
    on B^n, and scaling back. -/
theorem scaled_schmudgen (f : MvPolynomial (Fin n) ℝ) (η : ℝ) (d r : ℕ)
    (hη : 0 < η)
    (hd : f.totalDegree ≤ d)
    (hf_pos : ∀ x, (∀ i, |x i| ≤ η) → 0 < MvPolynomial.eval x f)
    (hr1 : Real.pi * d * Real.sqrt (2 * n) ≤ r)
    (hr2 : Real.sqrt (constC n d * (polyMax (polyScale η f) - polyMin (polyScale η f)) /
      polyMin (polyScale η f)) ≤ r) :
    ∃ (σ : Finset (Fin n) → MvPolynomial (Fin n) ℝ),
      (∀ J, IsSOS (σ J)) ∧
      (∀ J, (σ J * ∏ j ∈ J, (MvPolynomial.C (η ^ 2) - (X j) ^ 2)).totalDegree
        ≤ (r + 1) * n) ∧
      f = ∑ J ∈ Finset.univ.powerset,
        σ J * ∏ j ∈ J, (MvPolynomial.C (η ^ 2) - (X j) ^ 2) := by
  -- Step 0: Useful abbreviations and facts
  have hη_ne : η ≠ 0 := ne_of_gt hη
  have hη_inv_ne : η⁻¹ ≠ 0 := inv_ne_zero hη_ne
  -- Step 1: Define g(x) = f(η·x) via the scaling map
  set g := polyScale η f with hg_def
  -- Step 2: g is nonneg on B^n = [-1,1]^n
  have hg_nonneg : IsNonnegOn g (Hypercube n) := by
    intro x hx
    rw [hg_def, polyScale_eval]
    have hscaled : ∀ i, |η * x i| ≤ η := by
      intro i
      have hi := (Hypercube_mem_iff x).mp hx i
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.mpr ⟨hi.1, hi.2⟩)
    exact le_of_lt (hf_pos _ hscaled)
  -- Step 3: g has totalDegree ≤ d
  have hg_deg : g.totalDegree ≤ d :=
    le_trans (polyScale_totalDegree_le η f) hd
  -- Step 4: g is strictly positive on B^n (since f > 0 on [-η,η]^n and g(x) = f(η·x)).
  have hg_pos : ∀ x ∈ Hypercube n, 0 < MvPolynomial.eval x g := by
    intro x hx
    rw [hg_def, polyScale_eval]
    apply hf_pos
    intro i
    have hi := (Hypercube_mem_iff x).mp hx i
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (abs_le.mpr ⟨hi.1, hi.2⟩)
  have hg_min_pos : 0 < polyMin g := by
    obtain ⟨x, hx, heval⟩ := polyMin_mem g
    rw [← heval]
    exact hg_pos x hx
  -- Step 5: Apply upperBoundMembershipBoxPreo to h = g - C(polyMin g) with η = polyMin g.
  -- Since h ≥ 0 on B^n and h + C(polyMin g) = g, this gives g ∈ BoxPreordering.
  -- The spread of h equals the spread of g (shifting by constant preserves spread),
  -- so hr2 (stated in terms of g) provides exactly the bound needed.
  have hg_box_preordering : g ∈ BoxPreordering n ((r + 1) * n) := by
    -- Write g = (g - C(polyMin g)) + C(polyMin g)
    -- Apply upperBoundMembershipBoxPreo to h := g - C(polyMin g), which is nonneg on B^n
    set h := g - MvPolynomial.C (polyMin g)
    have hg_eq : g = h + MvPolynomial.C (polyMin g) := by simp [h]
    rw [hg_eq]
    apply upperBoundMembershipBoxPreo h d r (polyMin g)
    · -- h.totalDegree ≤ d
      exact le_trans (MvPolynomial.totalDegree_sub_C_le g (polyMin g)) hg_deg
    · -- 0 < polyMin g
      exact hg_min_pos
    · -- IsNonnegOn h (Hypercube n)
      intro x hx
      simp only [h, map_sub, MvPolynomial.eval_C]
      exact sub_nonneg.mpr (polyMin_le_eval g x hx)
    · -- hr1: π · d · √(2n) ≤ r
      exact hr1
    · -- hr2 adapted: √(constC n d · (polyMax h - polyMin h) / polyMin g) ≤ r
      -- polyMax h - polyMin h = polyMax g - polyMin g (shifting by constant preserves spread)
      rw [polyMax_sub_polyMin_sub_C g (polyMin g)]
      -- Now the goal is √(constC n d · (polyMax g - polyMin g) / polyMin g) ≤ r
      -- which is exactly hr2 (after unfolding g = polyScale η f)
      exact hr2
  -- Step 6: Extract the BoxPreordering decomposition for g
  obtain ⟨τ, hτ_sos, hτ_deg, hτ_sum⟩ := hg_box_preordering
  -- Step 7: Scale back: apply polyScale η⁻¹ to the identity
  -- g = ∑_J τ_J * BoxSemialgebraicGeneratorProd J
  -- polyScale η⁻¹ g is the sum of the separately scaled certificate terms.
  -- But polyScale η⁻¹ g = polyScale η⁻¹ (polyScale η f) = f
  -- Each scaled generator product contributes C(η⁻²ᴶ) times the
  -- corresponding product at scale η.
  --
  -- So f = ∑_J (polyScale η⁻¹ τ_J) * C(η⁻²ᴶ) * ScaledBoxGeneratorProd η J
  --      = ∑_J [C(η⁻²ᴶ) * polyScale η⁻¹ τ_J] * ScaledBoxGeneratorProd η J
  --
  -- The SOS certificate is σ_J = C(η⁻²ᴶ) * polyScale η⁻¹ τ_J.
  -- This is SOS: polyScale η⁻¹ τ_J is SOS (scaling preserves SOS),
  -- and C(η⁻²ᴶ) * SOS is SOS since η⁻²ᴶ ≥ 0.

  -- Define the scaled SOS certificates
  set σ := fun J : Finset (Fin n) =>
    MvPolynomial.C (η⁻¹ ^ (2 * J.card)) * polyScale η⁻¹ (τ J) with hσ_def
  refine ⟨σ, ?_, ?_, ?_⟩
  · -- σ J is SOS for each J
    intro J
    rw [hσ_def]
    apply IsSOS_nonneg_scale (polyScale_IsSOS η⁻¹ (hτ_sos J))
    positivity
  · -- Degree bounds: (σ J * scaled_gen_prod J).totalDegree ≤ (r+1)*n
    intro J
    -- Bound via polyScale preserving degree
    calc (σ J * ScaledBoxGeneratorProd η J).totalDegree
        = (polyScale η⁻¹ (τ J * BoxSemialgebraicGeneratorProd J)).totalDegree := by
          congr 1
          have hmul : (polyScale η⁻¹) (τ J * BoxSemialgebraicGeneratorProd J) =
              (polyScale η⁻¹) (τ J) * (polyScale η⁻¹) (BoxSemialgebraicGeneratorProd J) :=
            map_mul _ _ _
          have hgen := polyScale_inv_generatorProd η hη_ne J
          rw [hmul, hgen, hσ_def]
          simp only [ScaledBoxGeneratorProd, ScaledBoxGenerator]
          ring
      _ ≤ (τ J * BoxSemialgebraicGeneratorProd J).totalDegree :=
          polyScale_totalDegree_le η⁻¹ _
      _ ≤ (r + 1) * n := hτ_deg J
  · -- f = ∑_J σ_J * ScaledBoxGeneratorProd η J
    -- Apply polyScale η⁻¹ to the equation g = ∑_J τ_J * BoxSemialgebraicGeneratorProd J
    have key : polyScale η⁻¹ g = f := by
      rw [hg_def, polyScale_inv η hη_ne f]
    -- polyScale η⁻¹ is a ring homomorphism, so it distributes over sums and products
    have scaled_eq : polyScale η⁻¹ g =
        ∑ J ∈ Finset.univ.powerset,
          polyScale η⁻¹ (τ J * BoxSemialgebraicGeneratorProd J) := by
      rw [hτ_sum]
      simp only [map_sum]
    rw [← key, scaled_eq]
    congr 1; ext J
    -- polyScale η⁻¹ (τ J * gen J) = (polyScale η⁻¹ τ J) * (polyScale η⁻¹ gen J)
    rw [map_mul]
    -- The scaled generator product contributes its constant factor C(η⁻²ᴶ).
    rw [polyScale_inv_generatorProd η hη_ne J]
    -- Now: polyScale η⁻¹ (τ J) * (C(...) * ScaledBoxGeneratorProd η J)
    --    = (∏ j ∈ J, ...) * σ J
    -- Unfold σ and rearrange
    simp only [hσ_def, ScaledBoxGeneratorProd, ScaledBoxGenerator]
    ring_nf

/-- The scaled Schmudgen theorem expressed as membership in the scaled preordering. -/
theorem scaled_schmudgen' (f : MvPolynomial (Fin n) ℝ) (η : ℝ) (d r : ℕ)
    (hη : 0 < η)
    (hd : f.totalDegree ≤ d)
    (hf_pos : ∀ x, (∀ i, |x i| ≤ η) → 0 < MvPolynomial.eval x f)
    (hr1 : Real.pi * d * Real.sqrt (2 * n) ≤ r)
    (hr2 : Real.sqrt (constC n d * (polyMax (polyScale η f) - polyMin (polyScale η f)) /
      polyMin (polyScale η f)) ≤ r) :
    f ∈ ScaledBoxPreordering η n ((r + 1) * n) := by
  obtain ⟨σ, hsos, hdeg, hsum⟩ := scaled_schmudgen f η d r hη hd hf_pos hr1 hr2
  exact ⟨σ, hsos, hdeg, hsum⟩

end OptimalConvergenceRates

end
end
