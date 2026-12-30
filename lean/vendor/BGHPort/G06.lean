-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G05
import BGHPort.G04
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Calculus.ContDiff.Bounds

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ParentPatch
section
open Set
open scoped BigOperators Topology
noncomputable section
namespace OptimalConvergenceRates.QuarticConvergence

/-- The intrinsic fourth-order normalization of `u` at center `c` and scale `R`. -/
def intrinsicRescaledPatch {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (c : Fin n → ℝ) (R : ℝ) : (Fin n → ℝ) → ℝ :=
  fun z ↦ (R ^ 4)⁻¹ * u (c + R • z)

theorem intrinsicRescaledPatch_contDiff {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 6 u) (c : Fin n → ℝ) (R : ℝ) :
    ContDiff ℝ 6 (intrinsicRescaledPatch u c R) := by
  exact contDiff_const.mul (hu.comp (by fun_prop))

theorem intrinsicRescaledPatch_nonnegative {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ z, 0 ≤ intrinsicRescaledPatch u c R z := by
  intro z
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le 4)) (hu _)

/-- Affine rescaling cancels exactly against fourth-order amplitude normalization. -/
theorem intrinsicRescaledPatch_iteratedFDeriv_le {n j : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 6 u)
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) (hj : j ≤ 6)
    (z : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (intrinsicRescaledPatch u c R) z‖ ≤
      (R ^ 4)⁻¹ * ‖iteratedFDeriv ℝ j u (c + R • z)‖ * R ^ j := by
  let shifted : (Fin n → ℝ) → ℝ := fun w ↦ u (c + w)
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    R • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hshift : ContDiff ℝ 6 shifted := hu.comp (by fun_prop)
  have hcomp :
      iteratedFDeriv ℝ j (shifted ∘ L) z =
        (iteratedFDeriv ℝ j shifted (L z)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hshift z (by exact_mod_cast hj)
  have htranslate : iteratedFDeriv ℝ j shifted (L z) =
      iteratedFDeriv ℝ j u (c + L z) := by
    simpa [shifted] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) j c (L z)
  have hfun : intrinsicRescaledPatch u c R = (R ^ 4)⁻¹ • (shifted ∘ L) := by
    funext x
    simp only [intrinsicRescaledPatch, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hfun]
  have hsmoothAt : ContDiffAt ℝ j (shifted ∘ L) z :=
    ((hshift.comp L.contDiff).of_le (by exact_mod_cast hj)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply hsmoothAt, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le 4)), hcomp, htranslate]
  have hnormL : ‖L‖ ≤ R := by
    dsimp only [L]
    calc
      ‖R • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
          ‖R‖ * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ := by
        exact norm_smul_le R (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      _ ≤ R * 1 := by
        rw [Real.norm_of_nonneg hR.le]
        gcongr
        exact ContinuousLinearMap.norm_id_le
      _ = R := mul_one _
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ R ^ j := by
    calc
      (∏ _ : Fin j, ‖L‖) ≤ ∏ _ : Fin j, R :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg L) (fun _ _ ↦ hnormL)
      _ = R ^ j := by simp
  calc
    (R ^ 4)⁻¹ * ‖(iteratedFDeriv ℝ j u (c + L z)).compContinuousLinearMap
        (fun _ ↦ L)‖ ≤
        (R ^ 4)⁻¹ * (‖iteratedFDeriv ℝ j u (c + L z)‖ * ∏ _ : Fin j, ‖L‖) := by
      gcongr
      exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (R ^ 4)⁻¹ * (‖iteratedFDeriv ℝ j u (c + L z)‖ * R ^ j) := by gcongr
    _ = (R ^ 4)⁻¹ * ‖iteratedFDeriv ℝ j u (c + R • z)‖ * R ^ j := by
      simp only [L, smul_apply, ContinuousLinearMap.id_apply]
      ring

theorem intrinsicRescaledPatch_iteratedFDeriv_le_of_scaled {n j : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 6 u)
    (c : Fin n → ℝ) {R M : ℝ} (hR : 0 < R) (hj : j ≤ 6)
    (z : Fin n → ℝ)
    (hscaled : ‖iteratedFDeriv ℝ j u (c + R • z)‖ * R ^ j ≤ M * R ^ 4) :
    ‖iteratedFDeriv ℝ j (intrinsicRescaledPatch u c R) z‖ ≤ M := by
  calc
    ‖iteratedFDeriv ℝ j (intrinsicRescaledPatch u c R) z‖ ≤
        (R ^ 4)⁻¹ * ‖iteratedFDeriv ℝ j u (c + R • z)‖ * R ^ j :=
      intrinsicRescaledPatch_iteratedFDeriv_le hu c hR hj z
    _ = (R ^ 4)⁻¹ * (‖iteratedFDeriv ℝ j u (c + R • z)‖ * R ^ j) := by ring
    _ ≤ (R ^ 4)⁻¹ * (M * R ^ 4) :=
      mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr (pow_nonneg hR.le 4))
    _ = M := by field_simp [hR.ne']

/-- All derivatives through order six have their natural fourth-order scale on the intrinsic
unit ball.  The constant depends only on the already-uniform nonnegative-jet constant. -/
theorem normalized_scaledJets_on_intrinsic_ball {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C)
    (c y : Fin n → ℝ)
    (hnear : dist c y ≤ nonnegativeJetScale u c) :
    ∀ j, j ≤ 6 →
      ‖iteratedFDeriv ℝ j u y‖ * nonnegativeJetScale u c ^ j ≤
        (4 * (C + 1)) * nonnegativeJetScale u c ^ 4 := by
  let R := nonnegativeJetScale u c
  let d := dist c y
  have hC0 : 0 ≤ C := hcontrol.constant_nonneg
  have hR0 : 0 ≤ R := nonnegativeJetScale_nonneg u c
  have hR1 : R ≤ 1 := by simpa [R] using nonnegativeJetScale_le_one hu c
  have hd0 : 0 ≤ d := dist_nonneg
  have hdR : d ≤ R := by simpa [R, d] using hnear
  have hd2 : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hd0 hdR 2
  have hd3 : d ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hd0 hdR 3
  have hd4 : d ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hd0 hdR 4
  have huC : u c ≤ R ^ 4 := by
    simpa [R] using value_le_nonnegativeJetScale_pow_four hu c
  have hsqrt : Real.sqrt (u c) ≤ R ^ 2 := by
    rw [← Real.sq_sqrt (Real.sqrt_nonneg (u c))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by simpa [R] using sqrt_sqrt_le_nonnegativeJetScale u c) 2
  intro j hj
  interval_cases j
  · change ‖iteratedFDeriv ℝ 0 u y‖ * R ^ 0 ≤ (4 * (C + 1)) * R ^ 4
    rw [pow_zero, mul_one, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs, abs_of_nonneg (hu.nonnegative y)]
    have hv := abs_value_sub_le hu hcontrol c y
    have huv : u y ≤ u c +
        C * R ^ 3 * d + R ^ 2 * d ^ 2 / 2 + C * R * d ^ 3 / 6 + d ^ 4 / 6 := by
      have hupper := (le_abs_self (u y - u c)).trans hv
      have hbase := sub_le_iff_le_add.mp hupper
      nlinarith only [hbase]
    have hterm1 : C * R ^ 3 * d ≤ C * R ^ 4 := by
      calc
        C * R ^ 3 * d ≤ C * R ^ 3 * R :=
          mul_le_mul_of_nonneg_left hdR (mul_nonneg hC0 (pow_nonneg hR0 3))
        _ = C * R ^ 4 := by ring
    have hterm2 : R ^ 2 * d ^ 2 / 2 ≤ R ^ 4 / 2 := by
      calc
        R ^ 2 * d ^ 2 / 2 ≤ R ^ 2 * R ^ 2 / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd2 (sq_nonneg R)) (by norm_num)
        _ = R ^ 4 / 2 := by ring
    have hterm3 : C * R * d ^ 3 / 6 ≤ C * R ^ 4 / 6 := by
      calc
        C * R * d ^ 3 / 6 ≤ C * R * R ^ 3 / 6 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd3 (mul_nonneg hC0 hR0)) (by norm_num)
        _ = C * R ^ 4 / 6 := by ring
    have hterm4 : d ^ 4 / 6 ≤ R ^ 4 / 6 :=
      div_le_div_of_nonneg_right hd4 (by norm_num)
    nlinarith [pow_nonneg hR0 4]
  · change ‖iteratedFDeriv ℝ 1 u y‖ * R ^ 1 ≤ (4 * (C + 1)) * R ^ 4
    have hdiff : ‖iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u c‖ ≤
        (C + 2) * R ^ 2 * d := by
      have hderiv : Differentiable ℝ (iteratedFDeriv ℝ 1 u) :=
        hu.contDiff.differentiable_iteratedFDeriv (by norm_num)
      have hbound (z : Fin n → ℝ) (hz : z ∈ segment ℝ c y) :
          ‖fderiv ℝ (iteratedFDeriv ℝ 1 u) z‖ ≤ (C + 2) * R ^ 2 := by
        rw [norm_fderiv_iteratedFDeriv]
        have hcz : dist c z ≤ d := by
          simpa [d, dist_eq_norm, norm_sub_rev] using norm_sub_le_of_mem_segment hz
        have hczR : dist c z ≤ R := hcz.trans hdR
        have hvariation := norm_hessian_sub_le hu hcontrol c z
        have hcenter : ‖iteratedFDeriv ℝ 2 u c‖ ≤ R ^ 2 := by
          simpa [R] using norm_iteratedFDeriv_two_le_nonnegativeJetScale_sq u c
        calc
          ‖iteratedFDeriv ℝ 2 u z‖ =
              ‖(iteratedFDeriv ℝ 2 u z - iteratedFDeriv ℝ 2 u c) +
                iteratedFDeriv ℝ 2 u c‖ := by rw [sub_add_cancel]
          _ ≤ ‖iteratedFDeriv ℝ 2 u z - iteratedFDeriv ℝ 2 u c‖ +
              ‖iteratedFDeriv ℝ 2 u c‖ := norm_add_le _ _
          _ ≤ (C * R + dist c z) * dist c z + R ^ 2 := by
            simpa [R] using add_le_add hvariation hcenter
          _ ≤ (C + 2) * R ^ 2 := by
            have hfactor : C * R + dist c z ≤ (C + 1) * R := by linarith
            have hproduct : (C * R + dist c z) * dist c z ≤
                (C + 1) * R ^ 2 := by
              calc
                (C * R + dist c z) * dist c z ≤ (C * R + dist c z) * R :=
                  mul_le_mul_of_nonneg_left hczR
                    (add_nonneg (mul_nonneg hC0 hR0) dist_nonneg)
                _ ≤ ((C + 1) * R) * R :=
                  mul_le_mul_of_nonneg_right hfactor hR0
                _ = (C + 1) * R ^ 2 := by ring
            nlinarith
      have hmv := (convex_segment c y).norm_image_sub_le_of_norm_fderiv_le
        (s := segment ℝ c y) (x := c) (y := y) (C := (C + 2) * R ^ 2)
        (fun z _ ↦ hderiv z) hbound (left_mem_segment ℝ c y) (right_mem_segment ℝ c y)
      simpa [d, dist_eq_norm, norm_sub_rev] using hmv
    have hcenter : ‖iteratedFDeriv ℝ 1 u c‖ ≤ C * R ^ 3 := by
      calc
        ‖iteratedFDeriv ℝ 1 u c‖ ≤ C * R * Real.sqrt (u c) := by
          simpa [R] using hcontrol.first c
        _ ≤ C * R * R ^ 2 :=
          mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hC0 hR0)
        _ = C * R ^ 3 := by ring
    have hgradScale : (C + 2) * R ^ 2 * d ≤ (C + 2) * R ^ 3 := by
      calc
        (C + 2) * R ^ 2 * d ≤ (C + 2) * R ^ 2 * R :=
          mul_le_mul_of_nonneg_left hdR
            (mul_nonneg (by linarith) (sq_nonneg R))
        _ = (C + 2) * R ^ 3 := by ring
    have hy : ‖iteratedFDeriv ℝ 1 u y‖ ≤ (2 * C + 2) * R ^ 3 := by
      calc
        ‖iteratedFDeriv ℝ 1 u y‖ =
            ‖(iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u c) +
              iteratedFDeriv ℝ 1 u c‖ := by rw [sub_add_cancel]
        _ ≤ ‖iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u c‖ +
            ‖iteratedFDeriv ℝ 1 u c‖ := norm_add_le _ _
        _ ≤ (C + 2) * R ^ 2 * d + C * R ^ 3 := add_le_add hdiff hcenter
        _ ≤ (2 * C + 2) * R ^ 3 := by
          calc
            (C + 2) * R ^ 2 * d + C * R ^ 3 ≤
                (C + 2) * R ^ 3 + C * R ^ 3 := add_le_add hgradScale (le_refl _)
            _ = (2 * C + 2) * R ^ 3 := by ring
    have hmul := mul_le_mul_of_nonneg_right hy hR0
    norm_num only [pow_one]
    nlinarith [pow_nonneg hR0 4]
  · change ‖iteratedFDeriv ℝ 2 u y‖ * R ^ 2 ≤ (4 * (C + 1)) * R ^ 4
    have hdiff := norm_hessian_sub_le hu hcontrol c y
    have hcenter : ‖iteratedFDeriv ℝ 2 u c‖ ≤ R ^ 2 := by
      simpa [R] using norm_iteratedFDeriv_two_le_nonnegativeJetScale_sq u c
    have hy : ‖iteratedFDeriv ℝ 2 u y‖ ≤ (C + 2) * R ^ 2 := by
      calc
        ‖iteratedFDeriv ℝ 2 u y‖ =
            ‖(iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u c) +
              iteratedFDeriv ℝ 2 u c‖ := by rw [sub_add_cancel]
        _ ≤ ‖iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u c‖ +
            ‖iteratedFDeriv ℝ 2 u c‖ := norm_add_le _ _
        _ ≤ (C * R + d) * d + R ^ 2 := by simpa [R, d] using add_le_add hdiff hcenter
        _ ≤ (C + 2) * R ^ 2 := by nlinarith [sq_nonneg (R - d)]
    have hmul := mul_le_mul_of_nonneg_right hy (sq_nonneg R)
    nlinarith [pow_nonneg hR0 4]
  · change ‖iteratedFDeriv ℝ 3 u y‖ * R ^ 3 ≤ (4 * (C + 1)) * R ^ 4
    have hdiff := norm_iteratedFDeriv_sub_le_dist hu (j := 3) (by norm_num) c y
    have hcenter := hcontrol.third c
    have hy : ‖iteratedFDeriv ℝ 3 u y‖ ≤ (C + 1) * R := by
      calc
        ‖iteratedFDeriv ℝ 3 u y‖ =
            ‖(iteratedFDeriv ℝ 3 u y - iteratedFDeriv ℝ 3 u c) +
              iteratedFDeriv ℝ 3 u c‖ := by rw [sub_add_cancel]
        _ ≤ ‖iteratedFDeriv ℝ 3 u y - iteratedFDeriv ℝ 3 u c‖ +
            ‖iteratedFDeriv ℝ 3 u c‖ := norm_add_le _ _
        _ ≤ d + C * R := by simpa [R, d] using add_le_add hdiff hcenter
        _ ≤ (C + 1) * R := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hy (pow_nonneg hR0 3)
    nlinarith [pow_nonneg hR0 4]
  · change ‖iteratedFDeriv ℝ 4 u y‖ * R ^ 4 ≤ (4 * (C + 1)) * R ^ 4
    have hy := hu.iteratedFDeriv_le_one 4 (by norm_num) y
    have hmul := mul_le_mul_of_nonneg_right hy (pow_nonneg hR0 4)
    nlinarith [pow_nonneg hR0 4]
  · change ‖iteratedFDeriv ℝ 5 u y‖ * R ^ 5 ≤ (4 * (C + 1)) * R ^ 4
    have hy := hu.iteratedFDeriv_le_one 5 (by norm_num) y
    have hR5 : R ^ 5 ≤ R ^ 4 := by
      rw [show R ^ 5 = R ^ 4 * R by ring]
      nlinarith [pow_nonneg hR0 4]
    have hmul := mul_le_mul_of_nonneg_right hy (pow_nonneg hR0 5)
    nlinarith [pow_nonneg hR0 4]
  · change ‖iteratedFDeriv ℝ 6 u y‖ * R ^ 6 ≤ (4 * (C + 1)) * R ^ 4
    have hy := hu.iteratedFDeriv_le_one 6 (by norm_num) y
    have hR6 : R ^ 6 ≤ R ^ 4 := by
      rw [show R ^ 6 = R ^ 4 * R ^ 2 by ring]
      have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg R]
      nlinarith [pow_nonneg hR0 4]
    have hmul := mul_le_mul_of_nonneg_right hy (pow_nonneg hR0 6)
    nlinarith [pow_nonneg hR0 4]

/-- Intrinsic normalization therefore has a uniform `C⁶` bound on the Euclidean unit ball. -/
theorem intrinsicRescaledPatch_uniform_deriv_on_unitBall {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C)
    (c : Fin n → ℝ) (hR : 0 < nonnegativeJetScale u c)
    (z : Fin n → ℝ) (hz : ‖z‖ ≤ 1) :
    ∀ j, j ≤ 6 →
      ‖iteratedFDeriv ℝ j
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) z‖ ≤ 4 * (C + 1) := by
  intro j hj
  let R := nonnegativeJetScale u c
  have hdist : dist c (c + R • z) ≤ R := by
    rw [dist_eq_norm]
    have hsub : c - (c + R • z) = -(R • z) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg
      (nonnegativeJetScale_nonneg u c)]
    simpa [R] using mul_le_mul_of_nonneg_left hz (nonnegativeJetScale_nonneg u c)
  exact intrinsicRescaledPatch_iteratedFDeriv_le_of_scaled hu.contDiff c hR hj z
    (normalized_scaledJets_on_intrinsic_ball hu hcontrol c (c + R • z) hdist j hj)
end OptimalConvergenceRates.QuarticConvergence
end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.UniformSplit
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/UniformSplit.lean

  The one-normal-coordinate split and the envelope regularity gain.
-/











open Set
open Filter
open MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence
/-- Integrating a finite-order smooth scalar function over a fixed compact real interval preserves
its differentiability order in a finite-dimensional parameter. -/
theorem contDiff_setIntegral_Icc
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (m : ℕ) {g : (D × ℝ) → ℝ} (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, g (x, t)) := by
  induction m generalizing g with
  | zero =>
      exact contDiff_zero.2
        (continuous_parametric_integral_of_continuous
          (f := fun x t ↦ g (x, t)) (by fun_prop) isCompact_Icc)
  | succ m ih =>
      let inl : D →L[ℝ] (D × ℝ) := ContinuousLinearMap.inl ℝ D ℝ
      let F : D → ℝ → ℝ := fun x t ↦ g (x, t)
      let F' : D → ℝ → D →L[ℝ] ℝ := fun x t ↦ (fderiv ℝ g (x, t)).comp inl
      have hF'cont : Continuous (Function.uncurry F') := by
        let precompose : (((D × ℝ) →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ)) :=
          (ContinuousLinearMap.compL ℝ D (D × ℝ) ℝ).flip inl
        exact precompose.continuous.comp
          (hg.continuous_fderiv (by norm_num : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0))
      have hderiv : ∀ x : D,
          HasFDerivAt (fun x : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, F x t)
            (∫ t in Set.Icc (0 : ℝ) 1, F' x t) x := by
        intro x₀
        have hcompact : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_closedBall x₀ 1).prod isCompact_Icc
        obtain ⟨C, hC⟩ := hcompact.bddAbove_image hF'cont.norm.continuousOn
        have hbound : ∀ x ∈ Metric.closedBall x₀ 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖F' x t‖ ≤ C := by
          intro x hx t ht
          apply hC
          exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le
            (s := Metric.closedBall x₀ 1) (bound := fun _ ↦ C)
        · exact Metric.closedBall_mem_nhds x₀ zero_lt_one
        · filter_upwards with x
          exact (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
            |>.integrableOn_compact isCompact_Icc
        · exact (hF'cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact fun x hx ↦ hbound x hx t ht
        · exact continuousOn_const.integrableOn_compact isCompact_Icc
        · refine Filter.Eventually.of_forall fun t x hx ↦ by
            have hpair : HasFDerivAt (fun x : D ↦ (x, t)) inl x := by
              fun_prop
            simpa only [F, F', Function.comp_def] using
              (hg.differentiable (by norm_num) (x, t)).hasFDerivAt.comp x hpair
      have hdiff : Differentiable ℝ (fun x : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, F x t) :=
        fun x ↦ (hderiv x).differentiableAt
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 by norm_num,
        contDiff_succ_iff_fderiv_apply]
      refine ⟨hdiff, ?_, ?_⟩
      · simp
      · intro v
        rw [show (fun x : D ↦ fderiv ℝ
            (fun x : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, F x t) x v) =
            fun x : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, F' x t v by
          funext x
          rw [(hderiv x).fderiv]
          exact ContinuousLinearMap.integral_apply
            (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
            ((hF'cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              |>.integrableOn_compact isCompact_Icc) v]
        apply ih (g := fun p ↦ F' p.1 p.2 v)
        exact ((hg.fderiv_right (m := m) (by norm_num)).clm_apply contDiff_const).comp
          (contDiff_fst.prodMk contDiff_snd)


/-- The distinguished normal direction in `ℝ × ℝⁿ`. -/
def splitNormalDirection (n : ℕ) : ℝ × (Fin n → ℝ) := (1, 0)

/-- Normalized hypotheses for the positive-curvature local splitting alternative. -/
structure NormalizedLocalSplitInput (n : ℕ) where
  function : (ℝ × (Fin n → ℝ)) → ℝ
  cylinder : Set (ℝ × (Fin n → ℝ))
  tLeft : ℝ
  tRight : ℝ
  left_lt_right : tLeft < tRight
  cylinder_eq : cylinder = {z | tLeft ≤ z.1 ∧ z.1 ≤ tRight}
  nonnegative_on : ∀ z ∈ cylinder, 0 ≤ function z
  contDiff : ContDiff ℝ 6 function
  normal_derivative_left_nonpos : ∀ y,
    fderiv ℝ function (tLeft, y) (splitNormalDirection n) ≤ 0
  normal_derivative_right_nonneg : ∀ y,
    0 ≤ fderiv ℝ function (tRight, y) (splitNormalDirection n)
  normal_curvature : ∀ z ∈ cylinder,
    (1 / 4 : ℝ) ≤
      fderiv ℝ (fun w ↦ fderiv ℝ function w (splitNormalDirection n)) z
        (splitNormalDirection n)

/-- A single minimizing graph on the fixed cylinder projection. -/
structure MinimizingGraphData {n : ℕ} (input : NormalizedLocalSplitInput n) where
  graph : (Fin n → ℝ) → ℝ
  graph_contDiff : ContDiff ℝ 5 graph
  graph_point_mem : ∀ y, (graph y, y) ∈ input.cylinder
  first_derivative_zero : ∀ y,
    fderiv ℝ input.function (graph y, y) (splitNormalDirection n) = 0

/-- The envelope obtained by restricting to the minimizing graph. -/
def localSplitEnvelope {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) (y : Fin n → ℝ) : ℝ :=
  input.function (graph.graph y, y)

/-- Exact local square splitting with the regularities required by dimension induction. -/
structure UniformLocalSplitData {n : ℕ} (input : NormalizedLocalSplitInput n) where
  graph : MinimizingGraphData input
  root : (ℝ × (Fin n → ℝ)) → ℝ
  residual : (Fin n → ℝ) → ℝ
  root_contDiff : ContDiff ℝ 4 root
  residual_contDiff : ContDiff ℝ 6 residual
  residual_eq_envelope : residual = localSplitEnvelope input graph
  exact_square : ∀ z ∈ input.cylinder,
    input.function z = root z ^ 2 + residual z.2

/-- Uniform local splitting in a fixed tangential dimension. -/
def HasUniformLocalSplit (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ input : NormalizedLocalSplitInput n, Nonempty (UniformLocalSplitData input)
/-- Every tangential point has a normal critical point in the prescribed interval. -/
theorem exists_normalCriticalPoint {n : ℕ} (input : NormalizedLocalSplitInput n)
    (y : Fin n → ℝ) :
    ∃ t ∈ Set.Icc input.tLeft input.tRight,
      fderiv ℝ input.function (t, y) (splitNormalDirection n) = 0 := by
  let φ : ℝ → ℝ := fun t =>
    fderiv ℝ input.function (t, y) (splitNormalDirection n)
  have hnormal : ContDiff ℝ 5 (fun z =>
      fderiv ℝ input.function z (splitNormalDirection n)) := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  have hφ : Continuous φ := hnormal.continuous.comp (by fun_prop)
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc input.left_lt_right.le hφ.continuousOn
    (Set.mem_Icc.mpr
      ⟨input.normal_derivative_left_nonpos y,
        input.normal_derivative_right_nonneg y⟩)
  exact ⟨t, ht, hzero⟩

/-- Strict positive normal curvature makes the normal critical point unique. -/
theorem normalCriticalPoint_unique {n : ℕ} (input : NormalizedLocalSplitInput n)
    (y : Fin n → ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc input.tLeft input.tRight)
    (hb : b ∈ Set.Icc input.tLeft input.tRight)
    (hza : fderiv ℝ input.function (a, y) (splitNormalDirection n) = 0)
    (hzb : fderiv ℝ input.function (b, y) (splitNormalDirection n) = 0) :
    a = b := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun z =>
    fderiv ℝ input.function z (splitNormalDirection n)
  let φ : ℝ → ℝ := fun t => N (t, y)
  have hnormal : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  have hφ : Continuous φ := hnormal.continuous.comp (by fun_prop)
  have hmono : StrictMonoOn φ (Set.Icc input.tLeft input.tRight) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hφ.continuousOn
    intro t ht
    have htIcc : t ∈ Set.Icc input.tLeft input.tRight := interior_subset ht
    have htcyl : (t, y) ∈ input.cylinder := by
      rw [input.cylinder_eq]
      exact htIcc
    have hcurv := input.normal_curvature (t, y) htcyl
    have he : HasDerivAt (fun s : ℝ => (s, y)) (splitNormalDirection n) t := by
      simpa only [id_eq, splitNormalDirection] using
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y))
    have hchain :=
      (hnormal.differentiable (by norm_num) (t, y)).hasFDerivAt.comp_hasDerivAt t he
    rw [show deriv φ t = fderiv ℝ N (t, y) (splitNormalDirection n) by
      simpa only [φ, Function.comp_def] using hchain.deriv]
    exact (by norm_num : (0 : ℝ) < 1 / 4).trans_le hcurv
  apply hmono.injOn ha hb
  simpa [φ, N] using hza.trans hzb.symm

/-- The canonical normal critical point chosen in the fixed interval. -/
noncomputable def minimizingGraphValue {n : ℕ} (input : NormalizedLocalSplitInput n)
    (y : Fin n → ℝ) : ℝ :=
  Classical.choose (exists_normalCriticalPoint input y)

theorem minimizingGraphValue_mem_Icc {n : ℕ} (input : NormalizedLocalSplitInput n)
    (y : Fin n → ℝ) :
    minimizingGraphValue input y ∈ Set.Icc input.tLeft input.tRight :=
  (Classical.choose_spec (exists_normalCriticalPoint input y)).1

theorem minimizingGraphValue_normalDerivative_eq_zero {n : ℕ}
    (input : NormalizedLocalSplitInput n) (y : Fin n → ℝ) :
    fderiv ℝ input.function (minimizingGraphValue input y, y) (splitNormalDirection n) = 0 :=
  (Classical.choose_spec (exists_normalCriticalPoint input y)).2

/-- The normal critical-point equation with the tangential variable first, as required by
mathlib's implicit-function theorem. -/
def normalCriticalEquation {n : ℕ} (input : NormalizedLocalSplitInput n)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ input.function (p.2, p.1) (splitNormalDirection n)

theorem normalCriticalEquation_contDiff_five {n : ℕ}
    (input : NormalizedLocalSplitInput n) :
    ContDiff ℝ 5 (normalCriticalEquation input) := by
  have hnormal : ContDiff ℝ 5 (fun z =>
      fderiv ℝ input.function z (splitNormalDirection n)) := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  exact hnormal.comp (by fun_prop)

theorem normalCriticalEquation_partial_apply_one {n : ℕ}
    (input : NormalizedLocalSplitInput n) (y : Fin n → ℝ) (t : ℝ) :
    (fderiv ℝ (normalCriticalEquation input) (y, t)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) 1 =
      fderiv ℝ (fun z => fderiv ℝ input.function z (splitNormalDirection n))
        (t, y) (splitNormalDirection n) := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun z =>
    fderiv ℝ input.function z (splitNormalDirection n)
  have hN : DifferentiableAt ℝ N (t, y) :=
    ((input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply
      contDiff_const).differentiable (by norm_num) (t, y)
  let L : ((Fin n → ℝ) × ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).prod
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)
  have hswapHas : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ => (p.2, p.1)) L (y, t) := by
    fun_prop
  have hswap : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ => (p.2, p.1)) (y, t) := by
    fun_prop
  change ((fderiv ℝ (N ∘ fun p : (Fin n → ℝ) × ℝ => (p.2, p.1)) (y, t)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)) 1 = _
  rw [fderiv_comp (y, t) hN hswap, hswapHas.fderiv]
  simp [N, L, splitNormalDirection]

/-- The normal partial derivative is invertible throughout the cylinder. -/
theorem normalCriticalEquation_partial_bijective {n : ℕ}
    (input : NormalizedLocalSplitInput n) (y : Fin n → ℝ) (t : ℝ)
    (ht : t ∈ Set.Icc input.tLeft input.tRight) :
    Function.Bijective ((fderiv ℝ (normalCriticalEquation input) (y, t)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)) := by
  let L : ℝ →L[ℝ] ℝ := (fderiv ℝ (normalCriticalEquation input) (y, t)).comp
    (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)
  have htcyl : (t, y) ∈ input.cylinder := by
    rw [input.cylinder_eq]
    exact ht
  have hLone : (1 / 4 : ℝ) ≤ L 1 := by
    rw [show L 1 = fderiv ℝ (fun z =>
        fderiv ℝ input.function z (splitNormalDirection n))
          (t, y) (splitNormalDirection n) by
      exact normalCriticalEquation_partial_apply_one input y t]
    exact input.normal_curvature (t, y) htcyl
  have hLone_ne : L 1 ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hLone)
  have hformula (z : ℝ) : L z = z * L 1 := by
    calc
      L z = L (z • (1 : ℝ)) := by simp
      _ = z • L 1 := map_smul L z 1
      _ = z * L 1 := by simp [smul_eq_mul]
  constructor
  · intro a b hab
    rw [hformula a, hformula b] at hab
    exact mul_right_cancel₀ hLone_ne hab
  · intro z
    refine ⟨z / L 1, ?_⟩
    rw [hformula]
    field_simp

/-- At every selected critical point, the normal partial derivative is invertible. -/
theorem normalCriticalEquation_partial_isInvertible {n : ℕ}
    (input : NormalizedLocalSplitInput n) (y : Fin n → ℝ) :
    ((fderiv ℝ (normalCriticalEquation input) (y, minimizingGraphValue input y)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)).IsInvertible := by
  let L : ℝ →L[ℝ] ℝ :=
    (fderiv ℝ (normalCriticalEquation input) (y, minimizingGraphValue input y)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)
  have hbij : Function.Bijective L := normalCriticalEquation_partial_bijective input y
    (minimizingGraphValue input y) (minimizingGraphValue_mem_Icc input y)
  have hL : L.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), ?_⟩
    rfl
  simpa [L] using hL

/-- The unique critical-point selection is continuous. The proof realizes its graph as a closed
subset of tangential space times the compact interval and uses that the graph projection is a
continuous closed bijection. -/
theorem minimizingGraphValue_continuous {n : ℕ} (input : NormalizedLocalSplitInput n) :
    Continuous (minimizingGraphValue input) := by
  let K : Set ℝ := Set.Icc input.tLeft input.tRight
  letI : CompactSpace K :=
    ⟨isCompact_iff_isCompact_univ.mp (show IsCompact K from isCompact_Icc)⟩
  let equation : ((Fin n → ℝ) × K) → ℝ := fun p =>
    fderiv ℝ input.function (p.2.1, p.1) (splitNormalDirection n)
  have hequation : Continuous equation := by
    have hnormal : ContDiff ℝ 5 (fun z =>
        fderiv ℝ input.function z (splitNormalDirection n)) := by
      exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
    exact hnormal.continuous.comp (by fun_prop)
  let Z : Set ((Fin n → ℝ) × K) := {p | equation p = 0}
  have hZclosed : IsClosed Z := isClosed_eq hequation continuous_const
  let P : Z → (Fin n → ℝ) := fun p => p.1.1
  have hPcont : Continuous P := by fun_prop
  have hPclosed : IsClosedMap P := by
    change IsClosedMap ((Prod.fst : ((Fin n → ℝ) × K) → (Fin n → ℝ)) ∘
      (fun p : Z => (p : (Fin n → ℝ) × K)))
    exact isClosedMap_fst_of_compactSpace.comp hZclosed.isClosedEmbedding_subtypeVal.isClosedMap
  have hPbij : Function.Bijective P := by
    constructor
    · intro a b hab
      change a.1.1 = b.1.1 at hab
      apply Subtype.ext
      apply Prod.ext hab
      apply Subtype.ext
      apply normalCriticalPoint_unique input b.1.1 a.1.2.property b.1.2.property
      · simpa only [Z, Set.mem_setOf_eq, equation, hab] using a.property
      · simpa only [Z, Set.mem_setOf_eq, equation] using b.property
    · intro y
      let t : K := ⟨minimizingGraphValue input y, minimizingGraphValue_mem_Icc input y⟩
      have hzero : equation (y, t) = 0 := by
        exact minimizingGraphValue_normalDerivative_eq_zero input y
      exact ⟨⟨(y, t), hzero⟩, rfl⟩
  let e : Z ≃ (Fin n → ℝ) := Equiv.ofBijective P hPbij
  let h : Z ≃ₜ (Fin n → ℝ) := e.toHomeomorphOfContinuousClosed hPcont hPclosed
  have hinv (y : Fin n → ℝ) : ((h.symm y).1.2 : ℝ) = minimizingGraphValue input y := by
    have hy : (h.symm y).1.1 = y := by
      change e (h.symm y) = y
      exact h.apply_symm_apply y
    apply normalCriticalPoint_unique input y
    · exact (h.symm y).1.2.property
    · exact minimizingGraphValue_mem_Icc input y
    · simpa only [Z, Set.mem_setOf_eq, equation, hy] using (h.symm y).property
    · exact minimizingGraphValue_normalDerivative_eq_zero input y
  have hcontinuous : Continuous (fun y : Fin n → ℝ => ((h.symm y).1.2 : ℝ)) := by
    fun_prop
  exact hcontinuous.congr hinv

/-- The unique critical-point selection is globally `C⁵`; its existence and uniqueness are
proved above. -/
theorem minimizingGraphValue_contDiff_five {n : ℕ} (input : NormalizedLocalSplitInput n) :
    ContDiff ℝ 5 (minimizingGraphValue input) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let cdf : ContDiffAt ℝ 5 (normalCriticalEquation input)
      (y, minimizingGraphValue input y) :=
    (normalCriticalEquation_contDiff_five input).contDiffAt
  have pn : (5 : WithTop ℕ∞) ≠ 0 := by norm_num
  have if₂ :
      ((fderiv ℝ (normalCriticalEquation input) (y, minimizingGraphValue input y)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)).IsInvertible :=
    normalCriticalEquation_partial_isInvertible input y
  have hpair : ContinuousAt (fun z => (z, minimizingGraphValue input z)) y := by
    exact continuousAt_id.prodMk (minimizingGraphValue_continuous input).continuousAt
  have hpull := hpair.eventually
    (cdf.eventually_apply_eq_iff_implicitFunction pn if₂)
  have heq : cdf.implicitFunction pn if₂ =ᶠ[𝓝 y] minimizingGraphValue input := by
    filter_upwards [hpull] with z hz
    apply hz.mp
    have hz0 : normalCriticalEquation input (z, minimizingGraphValue input z) = 0 := by
      exact minimizingGraphValue_normalDerivative_eq_zero input z
    have hy0 : normalCriticalEquation input (y, minimizingGraphValue input y) = 0 := by
      exact minimizingGraphValue_normalDerivative_eq_zero input y
    rw [hz0, hy0]
  exact (cdf.contDiffAt_implicitFunction pn if₂).congr_of_eventuallyEq heq.symm

/-- Strict normal convexity and endpoint signs produce one global minimizing graph. -/
theorem uniformMinimizingGraph {n : ℕ} (input : NormalizedLocalSplitInput n) :
    Nonempty (MinimizingGraphData input) := by
  refine ⟨{
    graph := minimizingGraphValue input
    graph_contDiff := minimizingGraphValue_contDiff_five input
    graph_point_mem := ?_
    first_derivative_zero := minimizingGraphValue_normalDerivative_eq_zero input
  }⟩
  intro y
  rw [input.cylinder_eq]
  exact minimizingGraphValue_mem_Icc input y

/-- The identity `D ψ = Φ_y(X(y),y)` recovers the sixth derivative of the envelope. -/
theorem localSplitEnvelope_contDiff_six {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) :
    ContDiff ℝ 6 (localSplitEnvelope input graph) := by
  let G : (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) := fun y => (graph.graph y, y)
  let T : (Fin n → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
    ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)
  have hG : ContDiff ℝ 5 G := graph.graph_contDiff.prodMk contDiff_id
  have henvelope5 : ContDiff ℝ 5 (localSplitEnvelope input graph) := by
    exact (input.contDiff.of_le (by norm_num)).comp hG
  have hfd : fderiv ℝ (localSplitEnvelope input graph) =
      fun y => (fderiv ℝ input.function (G y)).comp T := by
    funext y
    have hfDiff : DifferentiableAt ℝ input.function (G y) :=
      input.contDiff.differentiable (by norm_num) (G y)
    have hgraphDiff : DifferentiableAt ℝ graph.graph y :=
      graph.graph_contDiff.differentiable (by norm_num) y
    have hGDiff : DifferentiableAt ℝ G y := hG.differentiable (by norm_num) y
    change fderiv ℝ (input.function ∘ G) y = _
    rw [fderiv_comp y hfDiff hGDiff]
    rw [show fderiv ℝ G y = (fderiv ℝ graph.graph y).prod
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)) by
      simpa [G, fderiv_fun_id] using hgraphDiff.fderiv_prodMk differentiableAt_id]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    let L := fderiv ℝ input.function (G y)
    change L (fderiv ℝ graph.graph y v, v) = L (T v)
    have hdecomp : (fderiv ℝ graph.graph y v, v) =
        (fderiv ℝ graph.graph y v, 0) + T v := by
      simp [T]
    rw [hdecomp, map_add]
    have hnormal : L (fderiv ℝ graph.graph y v, 0) = 0 := by
      have hsmul : (fderiv ℝ graph.graph y v, 0) =
          (fderiv ℝ graph.graph y v) • splitNormalDirection n := by
        ext <;> simp [splitNormalDirection]
      rw [hsmul, map_smul, graph.first_derivative_zero y]
      simp
    rw [hnormal, zero_add]
  rw [show (6 : WithTop ℕ∞) = 5 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨henvelope5.differentiable (by norm_num), ?_, ?_⟩
  · simp
  · rw [hfd]
    let precompose : ((ℝ × (Fin n → ℝ)) →L[ℝ] ℝ) →L[ℝ]
        ((Fin n → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ)) ℝ).flip T
    have hfder5 : ContDiff ℝ 5 (fderiv ℝ input.function) :=
      input.contDiff.fderiv_right (by norm_num)
    exact precompose.contDiff.comp (hfder5.comp hG)

theorem taylor_quadratic_lower_of_lt {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hf : ContDiff ℝ 2 f) (hda : deriv f a = 0)
    (hsecond : ∀ x ∈ Set.Icc a b, c ≤ iteratedDeriv 2 f x) :
    c / 2 * (b - a) ^ 2 ≤ f b - f a := by
  obtain ⟨x, hx, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab.ne hf.contDiffOn
  rw [Set.uIoo_of_le hab.le] at hx
  rw [Set.uIcc_of_le hab.le] at hrem
  have hxa : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
  have hsecondx := hsecond x hxa
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hzero : a ∈ Set.Icc a b := left_mem_Icc.2 hab.le
  have hwithin0 : iteratedDerivWithin 0 f (Set.Icc a b) a = iteratedDeriv 0 f a :=
    iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num)) hzero
  have hwithin1 : iteratedDerivWithin 1 f (Set.Icc a b) a = iteratedDeriv 1 f a :=
    iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num)) hzero
  rw [taylor_within_apply] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hrem
  rw [hwithin0, hwithin1] at hrem
  norm_num [iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul, Nat.factorial] at hrem
  nlinarith [sq_nonneg (b - a)]

theorem taylor_quadratic_lower {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiff ℝ 2 f) (hda : deriv f a = 0)
    (hsecond : ∀ x ∈ Set.uIcc a b, c ≤ iteratedDeriv 2 f x) :
    c / 2 * (b - a) ^ 2 ≤ f b - f a := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact taylor_quadratic_lower_of_lt hab hf hda (fun x hx => hsecond x (by
      simpa [Set.uIcc_of_le hab.le] using hx))
  · subst b
    simp
  · let g : ℝ → ℝ := fun s => f (a - s)
    have hlen : 0 < a - b := sub_pos.mpr hab
    have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop)
    have hdg : deriv g 0 = 0 := by
      rw [show deriv g 0 = iteratedDeriv 1 g 0 by simp [iteratedDeriv_one]]
      rw [show iteratedDeriv 1 g = fun s => (-1 : ℝ) ^ 1 *
          iteratedDeriv 1 f (a - s) by
        simpa only [smul_eq_mul, Pi.sub_apply, Function.const_apply, id_eq, zero_sub] using
          (iteratedDeriv_comp_const_sub (f := f) (s := a) (n := 1))]
      simp [iteratedDeriv_one, hda]
    have hsecondg : ∀ s ∈ Set.Icc (0 : ℝ) (a - b),
        c ≤ iteratedDeriv 2 g s := by
      intro s hs
      rw [show iteratedDeriv 2 g = fun q => (-1 : ℝ) ^ 2 *
          iteratedDeriv 2 f (a - q) by
        simpa only [smul_eq_mul] using
          (iteratedDeriv_comp_const_sub (f := f) (s := a) (n := 2))]
      simp only [one_mul, Even.neg_one_pow (by decide : Even 2)]
      apply hsecond
      rw [Set.uIcc_of_ge hab.le]
      constructor <;> linarith [hs.1, hs.2]
    have h := taylor_quadratic_lower_of_lt hlen hg hdg hsecondg
    dsimp [g] at h
    convert h using 1 <;> ring_nf

theorem localSplit_quadratic_lower {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) (z : ℝ × (Fin n → ℝ)) (hz : z ∈ input.cylinder) :
    (1 / 8 : ℝ) * (z.1 - graph.graph z.2) ^ 2 ≤
      input.function z - localSplitEnvelope input graph z.2 := by
  let X : ℝ := graph.graph z.2
  let φ : ℝ → ℝ := fun t => input.function (t, z.2)
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun w =>
    fderiv ℝ input.function w (splitNormalDirection n)
  have hφ : ContDiff ℝ 2 φ :=
    (input.contDiff.of_le (by norm_num)).comp (by fun_prop)
  have hderivφ : deriv φ = fun t => N (t, z.2) := by
    funext t
    have hline : HasDerivAt (fun s : ℝ => (s, z.2)) (splitNormalDirection n) t := by
      simpa only [id_eq, splitNormalDirection] using
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z.2))
    have hchain := (input.contDiff.differentiable (by norm_num) (t, z.2)).hasFDerivAt
      |>.comp_hasDerivAt t hline
    simpa only [φ, N, Function.comp_def] using hchain.deriv
  have hdX : deriv φ X = 0 := by
    rw [hderivφ]
    exact graph.first_derivative_zero z.2
  have hXIcc : X ∈ Set.Icc input.tLeft input.tRight := by
    simpa [X, input.cylinder_eq] using graph.graph_point_mem z.2
  have hzIcc : z.1 ∈ Set.Icc input.tLeft input.tRight := by
    simpa [input.cylinder_eq] using hz
  have hsecond : ∀ t ∈ Set.uIcc X z.1, (1 / 4 : ℝ) ≤ iteratedDeriv 2 φ t := by
    intro t ht
    have htIcc : t ∈ Set.Icc input.tLeft input.tRight := by
      rcases le_total X z.1 with hle | hge
      · rw [Set.uIcc_of_le hle] at ht
        exact ⟨hXIcc.1.trans ht.1, ht.2.trans hzIcc.2⟩
      · rw [Set.uIcc_of_ge hge] at ht
        exact ⟨hzIcc.1.trans ht.1, ht.2.trans hXIcc.2⟩
    have hN : ContDiff ℝ 5 N := by
      exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
    have hline : HasDerivAt (fun s : ℝ => (s, z.2)) (splitNormalDirection n) t := by
      simpa only [id_eq, splitNormalDirection] using
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z.2))
    have hchain := (hN.differentiable (by norm_num) (t, z.2)).hasFDerivAt
      |>.comp_hasDerivAt t hline
    have hiter : iteratedDeriv 2 φ t =
        fderiv ℝ N (t, z.2) (splitNormalDirection n) := by
      rw [show iteratedDeriv 2 φ t = deriv (deriv φ) t by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
      rw [hderivφ]
      exact hchain.deriv
    rw [hiter]
    apply input.normal_curvature (t, z.2)
    rw [input.cylinder_eq]
    exact htIcc
  have h := taylor_quadratic_lower hφ hdX hsecond
  change (1 / 8 : ℝ) * (z.1 - X) ^ 2 ≤ input.function z - input.function (X, z.2)
  convert h using 1; norm_num [φ]



/-- Smoothly replace arbitrary real values by positive ones while leaving every value at least
`a` unchanged.  This is the extension device for the integral Taylor coefficient. -/
def positiveIdentityRegularization (a x : ℝ) : ℝ :=
  let θ := Real.smoothTransition (x / a)
  θ * x + (1 - θ) * a

/-- The positive identity regularization is `C⁴` (in fact, smooth). -/
theorem positiveIdentityRegularization_contDiff (a : ℝ) :
    ContDiff ℝ 4 (positiveIdentityRegularization a) := by
  unfold positiveIdentityRegularization
  fun_prop

/-- Above its positive threshold, the regularization is exactly the identity. -/
theorem positiveIdentityRegularization_eq_self {a x : ℝ} (ha : 0 < a)
    (hax : a ≤ x) : positiveIdentityRegularization a x = x := by
  have hratio : 1 ≤ x / a := (le_div_iff₀ ha).2 (by simpa using hax)
  simp [positiveIdentityRegularization, Real.smoothTransition.one_of_one_le hratio]

/-- At every input, the regularized value is strictly positive. -/
theorem positiveIdentityRegularization_pos {a x : ℝ} (ha : 0 < a) :
    0 < positiveIdentityRegularization a x := by
  by_cases hax : a ≤ x
  · rw [positiveIdentityRegularization_eq_self ha hax]
    exact ha.trans_le hax
  have hxa : x < a := lt_of_not_ge hax
  by_cases hx : 0 < x
  · let θ := Real.smoothTransition (x / a)
    have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg _
    have hratio : x / a < 1 := (div_lt_one ha).2 hxa
    have hθ1 : θ < 1 := Real.smoothTransition.lt_one_of_lt_one hratio
    change 0 < θ * x + (1 - θ) * a
    have hfirst : 0 ≤ θ * x := mul_nonneg hθ0 hx.le
    have hsecond : 0 < (1 - θ) * a := mul_pos (sub_pos.mpr hθ1) ha
    linarith
  · have hx0 : x ≤ 0 := le_of_not_gt hx
    have hratio : x / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 ha.le
    rw [show positiveIdentityRegularization a x = a by
      simp [positiveIdentityRegularization,
        Real.smoothTransition.zero_of_nonpos hratio]]
    exact ha

/-- The second derivative in the distinguished normal direction. -/
def localNormalSecondDerivative {n : ℕ} (input : NormalizedLocalSplitInput n)
    (z : ℝ × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ input.function w (splitNormalDirection n)) z
    (splitNormalDirection n)

theorem localNormalSecondDerivative_contDiff {n : ℕ}
    (input : NormalizedLocalSplitInput n) :
    ContDiff ℝ 4 (localNormalSecondDerivative input) := by
  have hnormal : ContDiff ℝ 5 (fun z ↦
      fderiv ℝ input.function z (splitNormalDirection n)) := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  exact (hnormal.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const

def localRawSquareCoefficientIntegrand {n : ℕ}
    (input : NormalizedLocalSplitInput n) (graph : MinimizingGraphData input)
    (p : (ℝ × (Fin n → ℝ)) × ℝ) : ℝ :=
  (1 - p.2) * localNormalSecondDerivative input
    (graph.graph p.1.2 + p.2 * (p.1.1 - graph.graph p.1.2), p.1.2)

theorem localRawSquareCoefficientIntegrand_contDiff {n : ℕ}
    (input : NormalizedLocalSplitInput n) (graph : MinimizingGraphData input) :
    ContDiff ℝ 4 (localRawSquareCoefficientIntegrand input graph) := by
  have hgraph : ContDiff ℝ 4 graph.graph := graph.graph_contDiff.of_le (by norm_num)
  have hpath : ContDiff ℝ 4 (fun p : (ℝ × (Fin n → ℝ)) × ℝ ↦
      (graph.graph p.1.2 + p.2 * (p.1.1 - graph.graph p.1.2), p.1.2)) := by
    fun_prop
  exact (contDiff_const.sub contDiff_snd).mul
    ((localNormalSecondDerivative_contDiff input).comp hpath)

def localRawSquareCoefficientFn {n : ℕ}
    (input : NormalizedLocalSplitInput n) (graph : MinimizingGraphData input)
    (z : ℝ × (Fin n → ℝ)) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, localRawSquareCoefficientIntegrand input graph (z, s)

theorem localRawSquareCoefficientFn_contDiff {n : ℕ}
    (input : NormalizedLocalSplitInput n) (graph : MinimizingGraphData input) :
    ContDiff ℝ 4 (localRawSquareCoefficientFn input graph) := by
  exact contDiff_setIntegral_Icc 4
    (localRawSquareCoefficientIntegrand_contDiff input graph)

open scoped Interval in
/-- The exact second-order integral remainder at a stationary point on the unit interval. -/
theorem integralTaylor_two {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ'' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hφ''cont : Continuous φ'') (hzero : φ' 0 = 0) :
    φ 1 - φ 0 = ∫ s in Set.Icc (0 : ℝ) 1, (1 - s) * φ'' s := by
  have hφ'cont : Continuous φ' := continuous_iff_continuousAt.2 fun s ↦
    (hφ'' s).continuousAt
  have hftc : ∫ s in (0 : ℝ)..1, φ' s = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hφ' s) (hφ'cont.intervalIntegrable 0 1)
  have hip : ∫ s in (0 : ℝ)..1, (1 - s) * φ'' s =
      (1 - 1) * φ' 1 - (1 - 0) * φ' 0 -
        ∫ s in (0 : ℝ)..1, (-1) * φ' s := by
    simpa only [smul_eq_mul, Pi.sub_apply, Function.const_apply, id_eq, zero_sub] using
      intervalIntegral.integral_smul_deriv_eq_deriv_smul
        (fun s _ ↦ (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
        (fun s _ ↦ hφ'' s) (continuous_const.intervalIntegrable 0 1)
        (hφ''cont.intervalIntegrable 0 1)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [← hftc]
  simpa [hzero] using hip.symm

/-- The explicit integral coefficient gives the exact quadratic factorization globally. -/
theorem localRawSquareCoefficientFn_factorization {n : ℕ}
    (input : NormalizedLocalSplitInput n) (graph : MinimizingGraphData input)
    (z : ℝ × (Fin n → ℝ)) :
    input.function z - localSplitEnvelope input graph z.2 =
      (z.1 - graph.graph z.2) ^ 2 * localRawSquareCoefficientFn input graph z := by
  let X : ℝ := graph.graph z.2
  let d : ℝ := z.1 - X
  let path : ℝ → ℝ × (Fin n → ℝ) := fun s ↦ (X + s * d, z.2)
  let φ : ℝ → ℝ := fun s ↦ input.function (path s)
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun w ↦
    fderiv ℝ input.function w (splitNormalDirection n)
  let H : (ℝ × (Fin n → ℝ)) → ℝ := localNormalSecondDerivative input
  let φ' : ℝ → ℝ := fun s ↦ d * N (path s)
  let φ'' : ℝ → ℝ := fun s ↦ d ^ 2 * H (path s)
  have hpath (s : ℝ) : HasDerivAt path (d • splitNormalDirection n) s := by
    have hfirst : HasDerivAt (fun q : ℝ ↦ X + q * d) d s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const d |>.const_add X
    have hp : HasDerivAt path (d, 0) s := by
      simpa only [path] using
        (HasDerivAt.prodMk hfirst (hasDerivAt_const s z.2))
    exact hp.congr_deriv (by simp [splitNormalDirection])
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  letI : Module ℝ ℝ := RCLike.toInnerProductSpaceReal.toModule
  have hφ' (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hchain := (input.contDiff.differentiable (by norm_num) (path s)).hasFDerivAt
      |>.comp_hasDerivAt s (hpath s)
    simpa [φ, φ', N, map_smul, this, Function.comp_def] using hchain
  have hφ'' (s : ℝ) : HasDerivAt φ' (φ'' s) s := by
    have hchain := (hN.differentiable (by norm_num) (path s)).hasFDerivAt
      |>.comp_hasDerivAt s (hpath s)
    have hbase : HasDerivAt (fun q ↦ N (path q)) (d * H (path s)) s := by
      simpa [H, localNormalSecondDerivative, map_smul, mul_comm, this, Function.comp_def] using hchain
    simpa [φ', φ'', pow_two, mul_assoc] using hbase.const_mul d
  have hφ''cont : Continuous φ'' := by
    have hpathCont : Continuous path := by fun_prop
    exact continuous_const.mul
      ((localNormalSecondDerivative_contDiff input).continuous.comp hpathCont)
  have hzero : φ' 0 = 0 := by
    simp [φ', path, N, X, graph.first_derivative_zero]
  have htaylor := integralTaylor_two hφ' hφ'' hφ''cont hzero
  have hleft : φ 1 - φ 0 =
      input.function z - localSplitEnvelope input graph z.2 := by
    dsimp [φ, path, X, d, localSplitEnvelope]
    congr 2
    · congr 1
      ring
    · congr 1
      ring
  rw [← hleft, htaylor]
  dsimp [φ'', H, localRawSquareCoefficientFn,
    localRawSquareCoefficientIntegrand, path, X, d]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro s _
  ring

/-- The raw Taylor coefficient before values away from the cylinder are regularized. The integral
remainder must supply its global `C⁴` regularity and exact factorization. -/
structure LocalRawSquareCoefficientData {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) where
  coefficient : (ℝ × (Fin n → ℝ)) → ℝ
  coefficient_contDiff : ContDiff ℝ 4 coefficient
  factorization : ∀ z ∈ input.cylinder,
    input.function z - localSplitEnvelope input graph z.2 =
      (z.1 - graph.graph z.2) ^ 2 * coefficient z
/-- The positive coefficient in the quadratic Taylor factorization about the minimizing graph.
Keeping this intermediate object explicit separates the analytic extension argument from
the elementary construction of its square root. -/
structure LocalSquareCoefficientData {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) where
  coefficient : (ℝ × (Fin n → ℝ)) → ℝ
  coefficient_contDiff : ContDiff ℝ 4 coefficient
  coefficient_pos : ∀ z, 0 < coefficient z
  factorization : ∀ z ∈ input.cylinder,
    input.function z - localSplitEnvelope input graph z.2 =
      (z.1 - graph.graph z.2) ^ 2 * coefficient z

/-- Continuity and exact factorization force every quadratic coefficient to inherit the `1/8`
curvature lower bound on the cylinder, including on the minimizing graph itself. -/
theorem localSquareCoefficient_lower_of_factorization {n : ℕ}
    {input : NormalizedLocalSplitInput n} {graph : MinimizingGraphData input}
    (coefficient : (ℝ × (Fin n → ℝ)) → ℝ)
    (hcontinuous : Continuous coefficient)
    (hfactorization : ∀ z ∈ input.cylinder,
      input.function z - localSplitEnvelope input graph z.2 =
        (z.1 - graph.graph z.2) ^ 2 * coefficient z) :
    ∀ z ∈ input.cylinder, (1 / 8 : ℝ) ≤ coefficient z := by
  have lower_of_ne : ∀ (z : ℝ × (Fin n → ℝ)), z ∈ input.cylinder →
      z.1 - graph.graph z.2 ≠ 0 → (1 / 8 : ℝ) ≤ coefficient z := by
    intro z hz hd
    let d : ℝ := z.1 - graph.graph z.2
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hgrowth := localSplit_quadratic_lower input graph z hz
    have hfac := hfactorization z hz
    have hmul : (1 / 8 : ℝ) * d ^ 2 ≤ coefficient z * d ^ 2 := by
      rw [mul_comm (coefficient z) (d ^ 2)]
      simpa [d, hfac] using hgrowth
    exact le_of_mul_le_mul_right hmul hd2
  intro z hz
  by_cases hd : z.1 - graph.graph z.2 = 0
  · have hfirst : z.1 = graph.graph z.2 := sub_eq_zero.mp hd
    have hzEq : z = (graph.graph z.2, z.2) := by
      apply Prod.ext
      · exact hfirst
      · rfl
    rw [hzEq]
    let X := graph.graph z.2
    have hXIcc : X ∈ Set.Icc input.tLeft input.tRight := by
      simpa [X, input.cylinder_eq] using graph.graph_point_mem z.2
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    by_cases hright : X < input.tRight
    · let t : ℕ → ℝ := fun m => X + (input.tRight - X) * (1 / ((m : ℝ) + 1))
      have htend : Tendsto t atTop (𝓝 X) := by
        simpa [t] using
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
      have hpair : Tendsto (fun m => (t m, z.2)) atTop (𝓝 (X, z.2)) :=
        by simpa only [nhds_prod_eq] using htend.prodMk tendsto_const_nhds
      change (1 / 8 : ℝ) ≤ coefficient (X, z.2)
      apply ge_of_tendsto' (hcontinuous.continuousAt.tendsto.comp hpair)
      intro m
      have hden : 0 < (m : ℝ) + 1 := by positivity
      have hfrac0 : 0 < (1 : ℝ) / ((m : ℝ) + 1) := div_pos zero_lt_one hden
      have hfrac1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        apply (div_le_one hden).2
        exact_mod_cast Nat.le_add_left 1 m
      have htIcc : t m ∈ Set.Icc input.tLeft input.tRight := by
        dsimp [t]
        constructor <;> nlinarith [hXIcc.1, hXIcc.2]
      apply lower_of_ne (t m, z.2)
      · rw [input.cylinder_eq]
        exact htIcc
      · dsimp [t, X]
        apply sub_ne_zero.mpr
        have hp := mul_pos (sub_pos.mpr hright) hfrac0
        nlinarith
    · have hleft : input.tLeft < X := by
        have hXeq : X = input.tRight := le_antisymm hXIcc.2 (le_of_not_gt hright)
        rw [hXeq]
        exact input.left_lt_right
      let t : ℕ → ℝ := fun m => X + (input.tLeft - X) * (1 / ((m : ℝ) + 1))
      have htend : Tendsto t atTop (𝓝 X) := by
        simpa [t] using
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
      have hpair : Tendsto (fun m => (t m, z.2)) atTop (𝓝 (X, z.2)) :=
        by simpa only [nhds_prod_eq] using htend.prodMk tendsto_const_nhds
      change (1 / 8 : ℝ) ≤ coefficient (X, z.2)
      apply ge_of_tendsto' (hcontinuous.continuousAt.tendsto.comp hpair)
      intro m
      have hden : 0 < (m : ℝ) + 1 := by positivity
      have hfrac0 : 0 < (1 : ℝ) / ((m : ℝ) + 1) := div_pos zero_lt_one hden
      have hfrac1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        apply (div_le_one hden).2
        exact_mod_cast Nat.le_add_left 1 m
      have htIcc : t m ∈ Set.Icc input.tLeft input.tRight := by
        dsimp [t]
        constructor <;> nlinarith [hXIcc.1, hXIcc.2]
      apply lower_of_ne (t m, z.2)
      · rw [input.cylinder_eq]
        exact htIcc
      · dsimp [t, X]
        apply sub_ne_zero.mpr
        have hp := mul_neg_of_neg_of_pos (sub_neg.mpr hleft) hfrac0
        nlinarith
  · exact lower_of_ne z hz hd

/-- A globally positive coefficient inherits the cylinder lower bound from its factorization. -/
theorem LocalSquareCoefficientData.coefficient_lower {n : ℕ}
    {input : NormalizedLocalSplitInput n} {graph : MinimizingGraphData input}
    (coeff : LocalSquareCoefficientData input graph) :
    ∀ z ∈ input.cylinder, (1 / 8 : ℝ) ≤ coeff.coefficient z :=
  localSquareCoefficient_lower_of_factorization coeff.coefficient
    coeff.coefficient_contDiff.continuous coeff.factorization
/-- The raw global `C⁴` coefficient has an exact quadratic factorization; curvature then
supplies its lower bound by the theorem above. -/
theorem localRawSquareCoefficient {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) :
    Nonempty (LocalRawSquareCoefficientData input graph) := by
  exact ⟨{
    coefficient := localRawSquareCoefficientFn input graph
    coefficient_contDiff := localRawSquareCoefficientFn_contDiff input graph
    factorization := fun z _ ↦ localRawSquareCoefficientFn_factorization input graph z
  }⟩

/-- Taylor's raw coefficient, followed by smooth positive identity regularization at `1/8`,
produces the globally positive coefficient without changing the cylinder factorization. -/
theorem localSquareCoefficient {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) :
    Nonempty (LocalSquareCoefficientData input graph) := by
  let raw := Classical.choice (localRawSquareCoefficient input graph)
  let coefficient : (ℝ × (Fin n → ℝ)) → ℝ := fun z =>
    positiveIdentityRegularization (1 / 8) (raw.coefficient z)
  refine ⟨{
    coefficient := coefficient
    coefficient_contDiff := ?_
    coefficient_pos := ?_
    factorization := ?_
  }⟩
  · exact (positiveIdentityRegularization_contDiff (1 / 8)).comp
      raw.coefficient_contDiff
  · intro z
    exact positiveIdentityRegularization_pos (by norm_num)
  · intro z hz
    have heq : coefficient z = raw.coefficient z := by
      exact positiveIdentityRegularization_eq_self (by norm_num)
        (localSquareCoefficient_lower_of_factorization raw.coefficient
          raw.coefficient_contDiff.continuous raw.factorization z hz)
    rw [heq]
    exact raw.factorization z hz

/-- A positive `C⁴` quadratic coefficient gives the exact uniformly `C⁴` square root. -/
theorem exactLocalSquare {n : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input)
    (henvelope : ContDiff ℝ 6 (localSplitEnvelope input graph)) :
    Nonempty (UniformLocalSplitData input) := by
  let coeff := Classical.choice (localSquareCoefficient input graph)
  let root : (ℝ × (Fin n → ℝ)) → ℝ := fun z =>
    (z.1 - graph.graph z.2) * Real.sqrt (coeff.coefficient z)
  have hroot : ContDiff ℝ 4 root := by
    have hlinear : ContDiff ℝ 4 (fun z : ℝ × (Fin n → ℝ) =>
        z.1 - graph.graph z.2) := by
      exact contDiff_fst.sub ((graph.graph_contDiff.of_le (by norm_num)).comp contDiff_snd)
    have hsqrt : ContDiff ℝ 4 (fun z => Real.sqrt (coeff.coefficient z)) :=
      coeff.coefficient_contDiff.sqrt (fun z => ne_of_gt (coeff.coefficient_pos z))
    exact hlinear.mul hsqrt
  refine ⟨{
    graph := graph
    root := root
    residual := localSplitEnvelope input graph
    root_contDiff := hroot
    residual_contDiff := henvelope
    residual_eq_envelope := rfl
    exact_square := ?_
  }⟩
  intro z hz
  have hcoeff0 : 0 ≤ coeff.coefficient z :=
    (coeff.coefficient_lower z hz).trans' (by norm_num)
  have hfac := coeff.factorization z hz
  dsimp [root]
  rw [mul_pow, Real.sq_sqrt hcoeff0]
  nlinarith

/-- Assemble the minimizing graph, envelope gain, and exact-square leaves. -/
theorem uniformLocalSplit (n : ℕ) : HasUniformLocalSplit n := by
  refine ⟨1, by norm_num, ?_⟩
  intro input
  let graph := Classical.choice (uniformMinimizingGraph input)
  exact exactLocalSquare input graph (localSplitEnvelope_contDiff_six input graph)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FineScaleCover
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/FineScaleCover.lean

  Quantitative square partitions with an arbitrarily prescribed upper scale.
-/


open Finset Set
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A quantitative scale cover whose active radii are at most the prescribed fraction
`σ` of the intrinsic nonnegative-jet scale. -/
structure FineQuantitativeScaleCover {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (D σ A : ℝ) (B : ℕ) extends QuantitativeScaleCover u D A B where
  radius_le_fine : ∀ i, i ∈ active →
    radius i ≤ σ * nonnegativeJetScale u (center i)

/-- Uniform existence of quantitative square covers at every prescribed sufficiently fine
fraction of the intrinsic scale. -/
def HasUniformFineScaleCover (n : ℕ) : Prop :=
  ∀ D : ℝ, 2 ≤ D → ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∃ A : ℝ, ∃ B : ℕ, 1 ≤ A ∧ 0 < B ∧
      ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u →
        Nonempty (FineQuantitativeScaleCover u D σ A B)

namespace FineQuantitativeScaleCover

/-- Forgetting the prescribed fine-scale bound recovers the original quantitative cover. -/
abbrev toScaleCover {n : ℕ} {u : (Fin n → ℝ) → ℝ} {D σ A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D σ A B) : QuantitativeScaleCover u D A B :=
  cover.toQuantitativeScaleCover

/-- Every active cover radius is a positive fraction of its intrinsic scale. -/
theorem radiusRatio_pos {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D σ A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D σ A B) {i : ℕ}
    (hi : i ∈ cover.active) :
    0 < cover.radius i / nonnegativeJetScale u (cover.center i) := by
  exact div_pos (cover.radius_pos i hi)
    ((cover.radius_pos i hi).trans_le (cover.radius_comparable i hi).1)

/-- The intrinsic radius ratio is at most one. -/
theorem radiusRatio_le_one {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D σ A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D σ A B) {i : ℕ}
    (hi : i ∈ cover.active) :
    cover.radius i / nonnegativeJetScale u (cover.center i) ≤ 1 := by
  exact (div_le_one
    ((cover.radius_pos i hi).trans_le (cover.radius_comparable i hi).1)).2
      (cover.radius_comparable i hi).1

/-- The reciprocal cutoff constant is a uniform lower bound for every active intrinsic
radius ratio. This is the lower scale bound used to choose one child radius cap for all
parents in a fine cover. -/
theorem inv_le_radiusRatio {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D σ A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D σ A B) {i : ℕ}
    (hi : i ∈ cover.active) (hA : 0 < A) :
    A⁻¹ ≤ cover.radius i / nonnegativeJetScale u (cover.center i) := by
  have hr : 0 < cover.radius i := cover.radius_pos i hi
  have hR : 0 < nonnegativeJetScale u (cover.center i) :=
    hr.trans_le (cover.radius_comparable i hi).1
  rw [inv_eq_one_div, div_le_div_iff₀ hA hR]
  simpa [mul_comm] using (cover.radius_comparable i hi).2

end FineQuantitativeScaleCover

/-- A uniformly fine cover in particular supplies the original quantitative cover API. -/
theorem HasUniformFineScaleCover.toUniformScaleCover {n : ℕ}
    (hfine : HasUniformFineScaleCover n) : HasUniformScaleCover n := by
  intro D hD
  obtain ⟨A, B, hA, hB, hcover⟩ := hfine D hD 1 zero_lt_one le_rfl
  refine ⟨A, B, hA, hB, ?_⟩
  intro u hu
  exact (hcover u hu).map FineQuantitativeScaleCover.toScaleCover

/-- Slow variation yields quantitative square partitions at every prescribed fraction of the
intrinsic scale. This is the fine-radius version of
`quantitativeSquarePartition_of_slowVariation`; its construction uses
`ε = min (c / (4L)) σ`. -/
theorem fineQuantitativeSquarePartition_of_slowVariation {n : ℕ}
    (hslow : HasIntrinsicScaleSlowVariation n) : HasUniformFineScaleCover n := by
  rcases hslow with ⟨c₀, C, hc₀, hC, hvariation⟩
  intro D hD σ hσ hσone
  let c := min c₀ 1
  classical
  let L := max D (C + 3)
  let ε := min (c / (4 * L)) σ
  have hc : 0 < c := by simp [c, hc₀]
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hL_lower : C + 3 ≤ L := le_max_right _ _
  have hDL : D ≤ L := le_max_left _ _
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  have hLstrict : C + 2 < L := by linarith
  have hbaseε : 0 < c / (4 * L) := by positivity
  have hε : 0 < ε := by simp [ε, hbaseε, hσ]
  have hε_le_base : ε ≤ c / (4 * L) := min_le_left _ _
  have hε_le_σ : ε ≤ σ := min_le_right _ _
  have hε_le_one : ε ≤ 1 := hε_le_σ.trans hσone
  have hsmallL : 2 * L * ε ≤ c := by
    calc
      2 * L * ε ≤ 2 * L * (c / (4 * L)) := by gcongr
      _ = c / 2 := by field_simp; ring
      _ ≤ c := by linarith
  have hsmallD : 2 * D * ε ≤ c := by
    calc
      2 * D * ε ≤ 2 * L * ε := by gcongr
      _ ≤ c := hsmallL
  obtain ⟨Aderiv, hAderiv, hderiv⟩ :=
    exists_uniform_selectedSquareNormalizedFamily_scaled_deriv_bound
      n C L ε hC hLstrict hε
  let A := max Aderiv ε⁻¹
  have hA : 1 ≤ A := hAderiv.trans (le_max_left _ _)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hinv_le_A : ε⁻¹ ≤ A := le_max_right _ _
  have hAε : 1 ≤ A * ε := by
    calc
      1 = ε⁻¹ * ε := by field_simp
      _ ≤ A * ε := mul_le_mul_of_nonneg_right hinv_le_A hε.le
  have hD0 : 0 ≤ D := by linarith
  let BD := intrinsicOverlapBound n hD0 hC
  let B := max BD 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨A, B, hA, hB, ?_⟩
  intro u hu
  have hvar : ∀ x y, dist x y ≤ c * nonnegativeJetScale u x →
      nonnegativeJetScale u x ≤ C * nonnegativeJetScale u y ∧
      nonnegativeJetScale u y ≤ C * nonnegativeJetScale u x := by
    intro x y hxy
    apply hvariation u hu x y
    exact hxy.trans (mul_le_mul_of_nonneg_right hc_le_c₀
      (nonnegativeJetScale_nonneg u x))
  obtain ⟨s, hdis, hcover⟩ := exists_disjoint_intrinsic_covering_families hu ε hε
  let I := selectedIntrinsicCentersNatIndexing hε s hdis
  let bump := activeIntrinsicRawBump u I.value I.active ε
  let cutoff := squareNormalizedFamily bump
  let radius : ℕ → ℝ := fun i => if i ∈ I.active then
    ε * nonnegativeJetScale u (I.value i) else 1
  have hcenter : ∀ i, i ∈ I.active → 0 < nonnegativeJetScale u (I.value i) := by
    exact selectedIntrinsicCentersNatIndexing_value_pos hε s hdis
  have hoverlapL := selectedIntrinsicCentersNatIndexing_overlap_bound n hL0 hC hε
    hsmallL hvar s hdis
  have hoverlapD := selectedIntrinsicCentersNatIndexing_overlap_bound n hD0 hC hε
    hsmallD hvar s hdis
  have hcont := selectedSquareNormalizedFamily_contDiff hC hLstrict hε hsmallL
    hvar s hdis hcover hoverlapL
  have hderiv' := hderiv hsmallL hvar s hdis hcover
  refine ⟨{
    two_le_dilation := hD
    center := I.value
    radius := radius
    cutoff := cutoff
    active := I.active
    cutoff_eq_zero_of_not_active := ?_
    radius_pos := ?_
    radius_comparable := ?_
    cutoff_contDiff := ?_
    cutoff_support := ?_
    square_partition := ?_
    overlap := ?_
    scaled_cutoff := ?_
    radius_le_fine := ?_ }⟩
  · intro i hi
    funext x
    simp [cutoff, squareNormalizedFamily, bump, activeIntrinsicRawBump, hi]
  · intro i hi
    simp [radius, hi, mul_pos hε (hcenter i hi)]
  · intro i hi
    have hRi : 0 ≤ nonnegativeJetScale u (I.value i) :=
      nonnegativeJetScale_nonneg u (I.value i)
    constructor
    · simp only [radius, if_pos hi]
      calc
        ε * nonnegativeJetScale u (I.value i) ≤
            1 * nonnegativeJetScale u (I.value i) :=
          mul_le_mul_of_nonneg_right hε_le_one hRi
        _ = nonnegativeJetScale u (I.value i) := one_mul _
    · simp only [radius, if_pos hi]
      calc
        nonnegativeJetScale u (I.value i) ≤
            (A * ε) * nonnegativeJetScale u (I.value i) :=
          by simpa only [one_mul] using mul_le_mul_of_nonneg_right hAε hRi
        _ = A * (ε * nonnegativeJetScale u (I.value i)) := by ring
  · intro i
    simpa [cutoff, bump, I] using hcont i
  · intro i
    by_cases hi : i ∈ I.active
    · have hsupp := support_squareNormalizedFamily_subset bump i
      have hraw := support_activeIntrinsicRawBump hε hcenter i
      rw [hraw] at hsupp
      simpa [cutoff, radius, activeScaledBall, hi] using hsupp
    · have hzero : cutoff i = 0 := by
        funext x
        simp [cutoff, squareNormalizedFamily, bump, activeIntrinsicRawBump, hi]
      rw [hzero]
      simp [Function.support]
  · intro x hx
    have hL2 : 2 ≤ L := by linarith
    have hpoint : ∀ y, Set.Finite {i | bump i y ≠ 0} := by
      exact activeIntrinsicRawBump_pointFinite hL2 hε hcenter hoverlapL
    obtain ⟨i, hi, hone⟩ := exists_selectedIntrinsicRawBump_eq_one hε s hdis hcover hx
    have hone' : bump i x = 1 := by simpa [bump, I] using hone
    have hsum : 0 < ∑' k, bump k x ^ 2 :=
      zero_lt_one.trans_le (one_le_raw_square_tsum bump hpoint x i hone')
    simpa [cutoff] using squareNormalizedFamily_square_tsum bump hpoint x hsum
  · intro x t
    have hbound := hoverlapD x t
    have hrewrite : {i | i ∈ t ∧ i ∈ I.active ∧
        x ∈ Metric.ball (I.value i) (D * radius i)} =
        {i | i ∈ t ∧ i ∈ I.active ∧
          x ∈ Metric.ball (I.value i)
            (D * (ε * nonnegativeJetScale u (I.value i)))} := by
      ext i
      by_cases hi : i ∈ I.active <;> simp [radius, hi]
    rw [hrewrite]
    exact hbound.trans (le_max_left _ _)
  · intro i j hj x
    by_cases hi : i ∈ I.active
    · have hb := hderiv' i hi j hj x
      simpa only [cutoff, bump, I, radius, if_pos hi] using
        hb.trans (show Aderiv ≤ A from le_max_left _ _)
    · have hzero : cutoff i = 0 := by
        funext y
        simp [cutoff, squareNormalizedFamily, bump, activeIntrinsicRawBump, hi]
      rw [hzero]
      change ‖iteratedFDeriv ℝ j (fun _ : Fin n → ℝ => (0 : ℝ)) x‖ * radius i ^ j ≤ A
      rw [iteratedFDeriv_fun_zero]
      simpa using hA0
  · intro i hi
    simp only [radius, if_pos hi]
    exact mul_le_mul_of_nonneg_right hε_le_σ
      (nonnegativeJetScale_nonneg u (I.value i))

/-- Uniform nonnegative jet bounds supply fine quantitative covers at every prescribed
fraction of the intrinsic scale. -/
theorem uniformFineScaleCover_of_jetBounds {n : ℕ}
    (hjets : HasUniformNonnegativeJetBounds n) : HasUniformFineScaleCover n := by
  exact fineQuantitativeSquarePartition_of_slowVariation
    (intrinsicScale_slowVariation_of_jetBounds hjets)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.IntervalPartition
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/IntervalPartition.lean

  A scaled smooth square partition of the real line for the normal-coordinate split.
-/



open Finset Set
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- The integer represented by a natural-number interval-partition index. -/
def intervalIndexInteger (i : ℕ) : ℤ := Equiv.intEquivNat.symm i

/-- The integer-lattice center assigned to an index at physical scale `r`. -/
def intervalPartitionCenter (r : ℝ) (i : ℕ) : ℝ :=
  r * (intervalIndexInteger i : ℝ)

theorem intervalIndexInteger_injective : Function.Injective intervalIndexInteger :=
  Equiv.intEquivNat.symm.injective

/-- Distinct integer-lattice centers are separated by at least one at unit scale. -/
theorem one_le_dist_intervalIndexInteger {i k : ℕ} (hik : i ≠ k) :
    1 ≤ dist (intervalIndexInteger i : ℝ) (intervalIndexInteger k : ℝ) := by
  have hne : intervalIndexInteger i - intervalIndexInteger k ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hik (intervalIndexInteger_injective h)
  have habs : (1 : ℤ) ≤ |intervalIndexInteger i - intervalIndexInteger k| :=
    Int.one_le_abs hne
  rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast habs

/-- At scale `r > 0`, distinct assigned centers are separated by at least `r`. -/
theorem intervalPartitionCenter_separated {r : ℝ} (hr : 0 < r) {i k : ℕ}
    (hik : i ≠ k) :
    r ≤ dist (intervalPartitionCenter r i) (intervalPartitionCenter r k) := by
  rw [intervalPartitionCenter, intervalPartitionCenter, Real.dist_eq]
  have hunit := one_le_dist_intervalIndexInteger hik
  rw [Real.dist_eq] at hunit
  rw [← mul_sub, abs_mul, abs_of_pos hr]
  simpa using mul_le_mul_of_nonneg_left hunit hr.le

/-- Uniform packing of the scaled integer lattice in every dilated assigned interval.
The bound depends only on the dilation, not on the scale, point, or finite test family. -/
theorem exists_intervalPartitionCenter_overlap_bound (D : ℝ) (_hD : 0 ≤ D) :
    ∃ B : ℕ, ∀ {r : ℝ}, 0 < r → ∀ x (s : Finset ℕ),
      Set.ncard {i | i ∈ s ∧
        x ∈ Metric.ball (intervalPartitionCenter r i) (D * r)} ≤ B := by
  obtain ⟨B, hB⟩ := exists_finset_card_bound_of_separated_mem_compact
    (X := ℝ) (K := Metric.closedBall (0 : ℝ) D) (isCompact_closedBall (0 : ℝ) D)
    (δ := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨B, ?_⟩
  intro r hr x s
  classical
  let selected : Finset ℕ := s.filter fun i =>
    x ∈ Metric.ball (intervalPartitionCenter r i) (D * r)
  let F : ℕ → ℝ := fun i => r⁻¹ * (intervalPartitionCenter r i - x)
  have hFinj : Function.Injective F := by
    intro i k hik
    have hsub : intervalPartitionCenter r i - x = intervalPartitionCenter r k - x :=
      mul_left_cancel₀ (inv_ne_zero hr.ne') hik
    have hcenter : intervalPartitionCenter r i = intervalPartitionCenter r k := by
      linarith
    have hcast : (intervalIndexInteger i : ℝ) = (intervalIndexInteger k : ℝ) := by
      exact mul_left_cancel₀ hr.ne' (by simpa [intervalPartitionCenter] using hcenter)
    exact intervalIndexInteger_injective (by exact_mod_cast hcast)
  have himage_mem : ∀ y ∈ selected.image F, y ∈ Metric.closedBall (0 : ℝ) D := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have hiball : x ∈ Metric.ball (intervalPartitionCenter r i) (D * r) := by
      simpa [selected] using (Finset.mem_filter.mp hi).2
    have hdist : ‖intervalPartitionCenter r i - x‖ < D * r := by
      simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hiball
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * ‖intervalPartitionCenter r i - x‖ ≤ r⁻¹ * (D * r) :=
        mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.mpr hr.le)
      _ = D := by field_simp
  have himage_sep : ∀ y ∈ selected.image F, ∀ z ∈ selected.image F, y ≠ z →
      2 * (1 / 2 : ℝ) ≤ dist y z := by
    intro y hy z hz hyz
    rw [Finset.mem_image] at hy hz
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨k, hk, rfl⟩ := hz
    have hik : i ≠ k := fun h => hyz (congr_arg F h)
    have hcenter := intervalPartitionCenter_separated hr hik
    have hdist : dist (F i) (F k) = r⁻¹ *
        dist (intervalPartitionCenter r i) (intervalPartitionCenter r k) := by
      rw [Real.dist_eq, Real.dist_eq]
      simp only [F]
      rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    rw [hdist]
    have := mul_le_mul_of_nonneg_left hcenter (inv_nonneg.mpr hr.le)
    simpa [hr.ne'] using this
  have hcard := hB (selected.image F) himage_mem himage_sep
  rw [Finset.card_image_of_injective _ hFinj] at hcard
  have hset : {i | i ∈ s ∧
      x ∈ Metric.ball (intervalPartitionCenter r i) (D * r)} =
      (selected : Set ℕ) := by
    ext i
    simp [selected]
  rw [hset]
  simpa using hcard

/-- A fixed scalar bump equal to one on `[-1,1]` and supported in `(-2,2)`. -/
def intervalUnitRawBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The translate of the unit raw bump centered at an integer. -/
def intervalRawBumpInt (z : ℤ) (t : ℝ) : ℝ :=
  intervalUnitRawBump (t - (z : ℝ))

/-- The natural-number indexing of the integer-lattice raw bump family. -/
def intervalRawBump (i : ℕ) : ℝ → ℝ :=
  intervalRawBumpInt (intervalIndexInteger i)

theorem intervalRawBumpInt_contDiff (z : ℤ) :
    ContDiff ℝ 6 (intervalRawBumpInt z) := by
  exact intervalUnitRawBump.contDiff.comp (contDiff_id.sub contDiff_const)

theorem intervalRawBump_contDiff (i : ℕ) : ContDiff ℝ 6 (intervalRawBump i) :=
  intervalRawBumpInt_contDiff _

theorem support_intervalRawBumpInt (z : ℤ) :
    Function.support (intervalRawBumpInt z) = Metric.ball (z : ℝ) 2 := by
  ext t
  change intervalUnitRawBump (t - (z : ℝ)) ≠ 0 ↔ dist t (z : ℝ) < 2
  rw [← Function.mem_support, intervalUnitRawBump.support_eq]
  simp [intervalUnitRawBump, Real.dist_eq]

theorem support_intervalRawBump (i : ℕ) :
    Function.support (intervalRawBump i) =
      Metric.ball (intervalIndexInteger i : ℝ) 2 :=
  support_intervalRawBumpInt _

theorem intervalRawBumpInt_eq_one {z : ℤ} {t : ℝ}
    (ht : t ∈ Metric.closedBall (z : ℝ) 1) :
    intervalRawBumpInt z t = 1 := by
  apply intervalUnitRawBump.one_of_mem_closedBall
  simpa [intervalUnitRawBump, Metric.mem_closedBall, Real.dist_eq] using ht

/-- Every real point lies in the unit core of one integer-lattice bump. -/
theorem exists_intervalRawBump_eq_one (t : ℝ) :
    ∃ i : ℕ, intervalRawBump i t = 1 := by
  let z : ℤ := ⌊t⌋
  let i : ℕ := Equiv.intEquivNat z
  refine ⟨i, ?_⟩
  have hnonneg : 0 ≤ t - (z : ℝ) := by
    exact sub_nonneg.mpr (Int.floor_le t)
  have hlt : t - (z : ℝ) < 1 := by
    simpa [z, Int.self_sub_floor] using Int.fract_lt_one t
  have ht : t ∈ Metric.closedBall (z : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hnonneg]
    exact hlt.le
  simpa [intervalRawBump, intervalIndexInteger, i] using
    (intervalRawBumpInt_eq_one ht)

/-- The integer-lattice raw supports form a locally finite family. -/
theorem intervalRawBump_support_locallyFiniteAt (x : ℝ) :
    ∃ V ∈ 𝓝 x,
      Set.Finite {i | (Function.support (intervalRawBump i) ∩ V).Nonempty} := by
  obtain ⟨B, hB⟩ := exists_intervalPartitionCenter_overlap_bound 3 (by norm_num)
  have hpoint : Set.Finite {i | x ∈ Metric.ball (intervalIndexInteger i : ℝ) 3} := by
    apply finite_of_uniform_finset_ncard_le (B := B)
    intro s
    simpa [intervalPartitionCenter] using hB (r := 1) zero_lt_one x s
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hpoint.subset ?_⟩
  intro i hi
  change x ∈ Metric.ball (intervalIndexInteger i : ℝ) 3
  obtain ⟨y, hyraw, hyx⟩ := hi
  rw [support_intervalRawBump] at hyraw
  rw [Metric.mem_ball]
  calc
    dist x (intervalIndexInteger i : ℝ) ≤ dist x y + dist y (intervalIndexInteger i : ℝ) :=
      dist_triangle _ _ _
    _ < 1 + 2 := add_lt_add (by simpa [dist_comm] using Metric.mem_ball.mp hyx)
      (Metric.mem_ball.mp hyraw)
    _ = 3 := by norm_num

/-- Only finitely many raw bumps are nonzero at a given point. -/
theorem intervalRawBump_pointFinite (x : ℝ) :
    Set.Finite {i | intervalRawBump i x ≠ 0} := by
  obtain ⟨V, hxV, hfinite⟩ := intervalRawBump_support_locallyFiniteAt x
  apply hfinite.subset
  intro i hi
  exact ⟨x, hi, mem_of_mem_nhds hxV⟩

/-- The raw square sum, indexed intrinsically by all integers. -/
def intervalRawSquareSum (t : ℝ) : ℝ :=
  ∑' z : ℤ, intervalRawBumpInt z t ^ 2

theorem intervalRawSquareSum_eq_nat_tsum (t : ℝ) :
    intervalRawSquareSum t = ∑' i : ℕ, intervalRawBump i t ^ 2 := by
  simpa [intervalRawSquareSum, intervalRawBump, intervalIndexInteger] using
    (Equiv.intEquivNat.tsum_eq (fun i : ℕ => intervalRawBump i t ^ 2))

/-- The raw square sum is invariant under every integer translation. -/
theorem intervalRawSquareSum_sub_intCast (t : ℝ) (a : ℤ) :
    intervalRawSquareSum (t - (a : ℝ)) = intervalRawSquareSum t := by
  calc
    intervalRawSquareSum (t - (a : ℝ)) =
        ∑' z : ℤ, intervalRawBumpInt (z + a) t ^ 2 := by
      apply tsum_congr
      intro z
      simp only [intervalRawBumpInt]
      congr 2
      push_cast
      ring
    _ = intervalRawSquareSum t := by
      simpa [intervalRawSquareSum] using
        (Equiv.addRight a).tsum_eq (fun z : ℤ => intervalRawBumpInt z t ^ 2)

/-- The integer-indexed square-normalized cutoff at unit scale. -/
def intervalUnitCutoffInt (z : ℤ) (t : ℝ) : ℝ :=
  intervalRawBumpInt z t / Real.sqrt (intervalRawSquareSum t)

/-- Its natural-number indexing. -/
def intervalUnitCutoff (i : ℕ) : ℝ → ℝ :=
  intervalUnitCutoffInt (intervalIndexInteger i)

theorem intervalUnitCutoff_eq_squareNormalizedFamily (i : ℕ) :
    intervalUnitCutoff i = squareNormalizedFamily intervalRawBump i := by
  funext t
  simp only [intervalUnitCutoff, intervalUnitCutoffInt, squareNormalizedFamily]
  rw [intervalRawSquareSum_eq_nat_tsum]
  rfl

theorem intervalRawSquareSum_pos (t : ℝ) : 0 < intervalRawSquareSum t := by
  obtain ⟨i, hi⟩ := exists_intervalRawBump_eq_one t
  rw [intervalRawSquareSum_eq_nat_tsum]
  have hone := one_le_raw_square_tsum intervalRawBump intervalRawBump_pointFinite t i hi
  exact zero_lt_one.trans_le hone

/-- The normalized integer-lattice cutoffs form an exact square partition of one. -/
theorem intervalUnitCutoff_square_tsum (t : ℝ) :
    ∑' i : ℕ, intervalUnitCutoff i t ^ 2 = 1 := by
  rw [funext intervalUnitCutoff_eq_squareNormalizedFamily]
  exact squareNormalizedFamily_square_tsum intervalRawBump intervalRawBump_pointFinite t
    (by simpa [← intervalRawSquareSum_eq_nat_tsum] using intervalRawSquareSum_pos t)

theorem intervalUnitCutoff_contDiff (i : ℕ) : ContDiff ℝ 6 (intervalUnitCutoff i) := by
  rw [intervalUnitCutoff_eq_squareNormalizedFamily]
  apply squareNormalizedFamily_contDiff_of_locallyFiniteOn (fun _ : ℝ => True)
  · exact intervalRawBump_contDiff
  · intro x hx
    exact intervalRawBump_support_locallyFiniteAt x
  · intro x hx
    simpa [← intervalRawSquareSum_eq_nat_tsum] using intervalRawSquareSum_pos x
  · simp

theorem intervalUnitCutoffInt_contDiff (z : ℤ) :
    ContDiff ℝ 6 (intervalUnitCutoffInt z) := by
  have h := intervalUnitCutoff_contDiff (Equiv.intEquivNat z)
  simpa [intervalUnitCutoff, intervalIndexInteger] using h

/-- Integer translation covariance reduces every unit cutoff to the zero-centered profile. -/
theorem intervalUnitCutoffInt_eq_translate (z : ℤ) :
    intervalUnitCutoffInt z = fun t => intervalUnitCutoffInt 0 (t - (z : ℝ)) := by
  funext t
  simp only [intervalUnitCutoffInt, intervalRawBumpInt]
  rw [intervalRawSquareSum_sub_intCast]
  congr 2
  norm_num

theorem support_intervalUnitCutoffInt_subset (z : ℤ) :
    Function.support (intervalUnitCutoffInt z) ⊆ Metric.ball (z : ℝ) 2 := by
  intro t ht
  have hraw : intervalRawBumpInt z t ≠ 0 := by
    intro hzero
    exact ht (by simp [intervalUnitCutoffInt, hzero])
  rw [← support_intervalRawBumpInt z]
  exact hraw

theorem intervalUnitCutoffInt_zero_hasCompactSupport :
    HasCompactSupport (intervalUnitCutoffInt 0) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 2)
  have hs : Function.support (intervalUnitCutoffInt 0) ⊆ Metric.ball (0 : ℝ) 2 := by
    simpa only [Int.cast_zero] using support_intervalUnitCutoffInt_subset 0
  exact hs.trans Metric.ball_subset_closedBall

/-- One common bound controls every integer translate through derivative order four. -/
theorem intervalUnitCutoff_uniform_deriv_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℤ, ∀ j, j ≤ 4 → ∀ t,
      ‖iteratedFDeriv ℝ j (intervalUnitCutoffInt z) t‖ ≤ C := by
  have hbound : ∀ j : Fin 7, ∃ M : ℝ, ∀ t,
      ‖iteratedFDeriv ℝ j (intervalUnitCutoffInt 0) t‖ ≤ M := by
    intro j
    have hj : (j : ℕ) ≤ 6 := Nat.le_of_lt_succ j.isLt
    have hbdd : BddAbove (Set.range fun t =>
        ‖iteratedFDeriv ℝ j (intervalUnitCutoffInt 0) t‖) := by
      apply ((intervalUnitCutoffInt_contDiff 0).continuous_iteratedFDeriv
        (by exact_mod_cast hj)).norm.bddAbove_range_of_hasCompactSupport
      apply HasCompactSupport.comp_left _ norm_zero
      exact intervalUnitCutoffInt_zero_hasCompactSupport.iteratedFDeriv j
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M, fun t => hM (Set.mem_range_self t)⟩
  choose M hM using hbound
  let C := max ((Finset.univ.image M).max' (by simp)) 1
  refine ⟨C, le_max_right _ _, ?_⟩
  intro z j hj t
  let q : Fin 7 := ⟨j, lt_of_le_of_lt hj (by norm_num)⟩
  rw [intervalUnitCutoffInt_eq_translate z, iteratedFDeriv_comp_sub]
  exact (hM q (t - (z : ℝ))).trans <| (Finset.le_max'
    (Finset.univ.image M) (M q) (Finset.mem_image_of_mem M (Finset.mem_univ q))).trans
      (le_max_left _ _)

/-- Scalar inverse-radius rescaling transfers profile bounds to scale-invariant bounds. -/
theorem real_rescaledFunction_scaled_deriv_bound
    {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 6 f)
    (hC : ∀ j, j ≤ 4 → ∀ t, ‖iteratedFDeriv ℝ j f t‖ ≤ C)
    {r : ℝ} (hr : 0 < r) (j : ℕ) (hj : j ≤ 4) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (fun s => f (r⁻¹ • s)) t‖ * r ^ j ≤ C := by
  let L : ℝ →L[ℝ] ℝ := r⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hcomp : iteratedFDeriv ℝ j (f ∘ L) t =
      (iteratedFDeriv ℝ j f (L t)).compContinuousLinearMap (fun _ => L) :=
    L.iteratedFDeriv_comp_right hf t (by exact_mod_cast hj.trans (by norm_num : 4 ≤ 6))
  change ‖iteratedFDeriv ℝ j (f ∘ L) t‖ * r ^ j ≤ C
  rw [hcomp]
  have hC0 : 0 ≤ C :=
    (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans (hC 0 (by norm_num) 0)
  have hnormL : ‖L‖ ≤ r⁻¹ := by
    calc
      ‖L‖ ≤ ‖r⁻¹‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
        norm_smul_le (r⁻¹ : ℝ) (ContinuousLinearMap.id ℝ ℝ)
      _ ≤ r⁻¹ * 1 := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        gcongr
        exact ContinuousLinearMap.norm_id_le
      _ = r⁻¹ := mul_one _
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ (r⁻¹) ^ j := by
    calc
      (∏ _ : Fin j, ‖L‖) ≤ ∏ _ : Fin j, r⁻¹ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg L) (fun _ _ => hnormL)
      _ = (r⁻¹) ^ j := by simp
  calc
    ‖(iteratedFDeriv ℝ j f (L t)).compContinuousLinearMap (fun _ => L)‖ * r ^ j ≤
        (‖iteratedFDeriv ℝ j f (L t)‖ * ∏ _ : Fin j, ‖L‖) * r ^ j := by
      gcongr
      exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (C * ∏ _ : Fin j, ‖L‖) * r ^ j := by
      gcongr
      exact hC j hj _
    _ ≤ (C * (r⁻¹) ^ j) * r ^ j := by gcongr
    _ = C := by
      rw [inv_pow]
      field_simp

/-- The scale-dependent cutoff `eta(r,l)` with natural index `l`. -/
def scaledIntervalCutoff (r : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  intervalUnitCutoffInt (intervalIndexInteger i) (r⁻¹ • t)

theorem scaledIntervalCutoff_contDiff (r : ℝ) (i : ℕ) :
    ContDiff ℝ 6 (scaledIntervalCutoff r i) := by
  exact (intervalUnitCutoffInt_contDiff _).comp (by fun_prop)

theorem scaledIntervalCutoff_square_tsum {r : ℝ} (_hr : 0 < r) (t : ℝ) :
    ∑' i : ℕ, scaledIntervalCutoff r i t ^ 2 = 1 := by
  simpa [scaledIntervalCutoff, intervalUnitCutoff, intervalIndexInteger] using
    intervalUnitCutoff_square_tsum (r⁻¹ • t)

theorem support_scaledIntervalCutoff_subset {r : ℝ} (hr : 0 < r) (i : ℕ) :
    Function.support (scaledIntervalCutoff r i) ⊆
      Metric.ball (intervalPartitionCenter r i) (2 * r) := by
  intro t ht
  have hunit : r⁻¹ • t ∈ Metric.ball (intervalIndexInteger i : ℝ) 2 :=
    support_intervalUnitCutoffInt_subset _ ht
  have htEq : t = r • (r⁻¹ • t) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [Metric.mem_ball] at hunit ⊢
  rw [htEq, intervalPartitionCenter, show r * (intervalIndexInteger i : ℝ) =
    r • (intervalIndexInteger i : ℝ) by rfl, dist_smul₀, Real.norm_of_nonneg hr.le]
  simpa [mul_comm] using (mul_lt_mul_iff_right₀ hr).2 hunit

theorem scaledIntervalCutoff_scaled_deriv_bound {C : ℝ}
    (hC : ∀ z : ℤ, ∀ j, j ≤ 4 → ∀ t,
      ‖iteratedFDeriv ℝ j (intervalUnitCutoffInt z) t‖ ≤ C)
    {r : ℝ} (hr : 0 < r) (i j : ℕ) (hj : j ≤ 4) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (scaledIntervalCutoff r i) t‖ * r ^ j ≤ C := by
  exact real_rescaledFunction_scaled_deriv_bound
    (intervalUnitCutoffInt_contDiff _) (hC (intervalIndexInteger i)) hr j hj t

theorem intervalUnitCutoffInt_nonneg (z : ℤ) (t : ℝ) :
    0 ≤ intervalUnitCutoffInt z t := by
  exact div_nonneg intervalUnitRawBump.nonneg (Real.sqrt_nonneg _)

theorem scaledIntervalCutoff_nonneg (r : ℝ) (i : ℕ) (t : ℝ) :
    0 ≤ scaledIntervalCutoff r i t :=
  intervalUnitCutoffInt_nonneg _ _

/-- At every point only finitely many scaled interval cutoffs are nonzero. -/
theorem scaledIntervalCutoff_pointFinite (r t : ℝ) :
    Set.Finite {i | scaledIntervalCutoff r i t ≠ 0} := by
  apply (intervalRawBump_pointFinite (r⁻¹ • t)).subset
  intro i hi
  change intervalRawBump i (r⁻¹ • t) ≠ 0
  intro hraw
  apply hi
  change intervalRawBumpInt (intervalIndexInteger i) (r⁻¹ • t) = 0 at hraw
  change intervalUnitCutoffInt (intervalIndexInteger i) (r⁻¹ • t) = 0
  apply (div_eq_zero_iff).2
  exact Or.inl (by simpa only [smul_eq_mul] using hraw)

/-- Multiplying a scalar by every cutoff and summing squares recovers its square exactly. -/
theorem scaledIntervalCutoff_mul_square_tsum {r : ℝ} (hr : 0 < r) (t a : ℝ) :
    ∑' i : ℕ, (scaledIntervalCutoff r i t * a) ^ 2 = a ^ 2 := by
  have hsummable : Summable (fun i : ℕ => scaledIntervalCutoff r i t ^ 2) := by
    apply summable_of_hasFiniteSupport
    exact (scaledIntervalCutoff_pointFinite r t).subset (by
      intro i hi
      change scaledIntervalCutoff r i t ≠ 0
      intro hzero
      exact hi (by simp [hzero]))
  calc
    ∑' i : ℕ, (scaledIntervalCutoff r i t * a) ^ 2 =
        ∑' i : ℕ, scaledIntervalCutoff r i t ^ 2 * a ^ 2 := by
      apply tsum_congr
      intro i
      ring
    _ = (∑' i : ℕ, scaledIntervalCutoff r i t ^ 2) * a ^ 2 :=
      (hsummable.hasSum.mul_right (a ^ 2)).tsum_eq
    _ = a ^ 2 := by rw [scaledIntervalCutoff_square_tsum hr]; ring

/-- The complete quantitative one-dimensional square-partition package. -/
structure ScaledIntervalSquarePartition (r D C : ℝ) (B : ℕ) where
  radius_pos : 0 < r
  dilation_nonneg : 0 ≤ D
  center : ℕ → ℝ
  cutoff : ℕ → ℝ → ℝ
  center_eq : center = intervalPartitionCenter r
  cutoff_contDiff : ∀ i, ContDiff ℝ 6 (cutoff i)
  cutoff_support : ∀ i, Function.support (cutoff i) ⊆ Metric.ball (center i) (2 * r)
  cutoff_nonnegative : ∀ i t, 0 ≤ cutoff i t
  point_finite : ∀ t, Set.Finite {i | cutoff i t ≠ 0}
  square_partition : ∀ t, ∑' i, cutoff i t ^ 2 = 1
  overlap : ∀ t (s : Finset ℕ),
    Set.ncard {i | i ∈ s ∧ t ∈ Metric.ball (center i) (D * r)} ≤ B
  scaled_cutoff : ∀ i j, j ≤ 4 → ∀ t,
    ‖iteratedFDeriv ℝ j (cutoff i) t‖ * r ^ j ≤ C


namespace ScaledIntervalSquarePartition

theorem summable_cutoff_sq {r D C : ℝ} {B : ℕ}
    (partition : ScaledIntervalSquarePartition r D C B) (t : ℝ) :
    Summable (fun i : ℕ => partition.cutoff i t ^ 2) := by
  apply summable_of_hasFiniteSupport
  exact (partition.point_finite t).subset (by
    intro i hi
    change partition.cutoff i t ≠ 0
    intro hzero
    exact hi (by simp [hzero]))

/-- The abstract package retains the exact square identity after multiplication by a scalar. -/
theorem mul_square_tsum {r D C : ℝ} {B : ℕ}
    (partition : ScaledIntervalSquarePartition r D C B) (t a : ℝ) :
    ∑' i : ℕ, (partition.cutoff i t * a) ^ 2 = a ^ 2 := by
  calc
    ∑' i : ℕ, (partition.cutoff i t * a) ^ 2 =
        ∑' i : ℕ, partition.cutoff i t ^ 2 * a ^ 2 := by
      apply tsum_congr
      intro i
      ring
    _ = (∑' i : ℕ, partition.cutoff i t ^ 2) * a ^ 2 :=
      ((partition.summable_cutoff_sq t).hasSum.mul_right (a ^ 2)).tsum_eq
    _ = a ^ 2 := by rw [partition.square_partition]; ring

end ScaledIntervalSquarePartition

/-- For every prescribed nonnegative dilation there are uniform jet and overlap constants,
valid at every positive physical scale. -/
theorem exists_scaledIntervalSquarePartition (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, ∃ B : ℕ, 1 ≤ C ∧ 0 < B ∧ ∀ r : ℝ, 0 < r →
      Nonempty (ScaledIntervalSquarePartition r D C B) := by
  obtain ⟨C, hCone, hC⟩ := intervalUnitCutoff_uniform_deriv_bound
  obtain ⟨B₀, hB₀⟩ := exists_intervalPartitionCenter_overlap_bound D hD
  let B := max B₀ 1
  refine ⟨C, B, hCone, by simp [B], ?_⟩
  intro r hr
  refine ⟨{
    radius_pos := hr
    dilation_nonneg := hD
    center := intervalPartitionCenter r
    cutoff := scaledIntervalCutoff r
    center_eq := rfl
    cutoff_contDiff := scaledIntervalCutoff_contDiff r
    cutoff_support := ?_
    cutoff_nonnegative := scaledIntervalCutoff_nonneg r
    point_finite := scaledIntervalCutoff_pointFinite r
    square_partition := scaledIntervalCutoff_square_tsum hr
    overlap := ?_
    scaled_cutoff := ?_ }⟩
  · exact support_scaledIntervalCutoff_subset hr
  · intro t s
    exact (hB₀ hr t s).trans (Nat.le_max_left _ _)
  · intro i j hj t
    exact scaledIntervalCutoff_scaled_deriv_bound hC hr i j hj t

end QuarticConvergence
end OptimalConvergenceRates
end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.PositiveValuePatch
section
open Set
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.QuarticConvergence

/-- The radius on which a value `delta` survives a gradient bound `M`.  The extra `1` in the
denominator avoids a separate zero-gradient case and the minimum keeps the argument inside the
unit ball where the intrinsic-patch estimates are available. -/
def positiveValuePersistenceRadius (delta M : ℝ) : ℝ :=
  min 1 (delta / (2 * (M + 1)))

theorem positiveValuePersistenceRadius_pos {delta M : ℝ}
    (hdelta : 0 < delta) (hM : 0 ≤ M) :
    0 < positiveValuePersistenceRadius delta M := by
  exact lt_min zero_lt_one (div_pos hdelta (mul_pos (by norm_num) (by linarith)))

theorem positiveValuePersistenceRadius_le_one (delta M : ℝ) :
    positiveValuePersistenceRadius delta M ≤ 1 :=
  min_le_left _ _

theorem mul_positiveValuePersistenceRadius_le_half {delta M : ℝ}
    (hdelta : 0 ≤ delta) (hM : 0 ≤ M) :
    M * positiveValuePersistenceRadius delta M ≤ delta / 2 := by
  have hM1 : 0 < M + 1 := by linarith
  calc
    M * positiveValuePersistenceRadius delta M ≤
        M * (delta / (2 * (M + 1))) := by
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hM
    _ ≤ delta / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hratio : M / (M + 1) ≤ 1 := (div_le_one hM1).2 (by linarith)
      have hfactor : M * (2 * (M + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
        calc
          M * (2 * (M + 1))⁻¹ = (M / (M + 1)) / 2 := by
            field_simp [hM1.ne']
          _ ≤ 1 / 2 := div_le_div_of_nonneg_right hratio (by norm_num)
          _ = (2 : ℝ)⁻¹ := by norm_num
      calc
        M * (delta * (2 * (M + 1))⁻¹) = delta * (M * (2 * (M + 1))⁻¹) := by ring
        _ ≤ delta * (2 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hfactor hdelta

/-- Quantitative persistence of a positive value under a first-derivative bound on the unit ball.
This is the positive-value alternative after intrinsic rescaling. -/
theorem lower_bound_on_positiveValueBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Phi : E → ℝ} {delta M : ℝ}
    (hdelta : 0 < delta) (hM : 0 ≤ M) (hPhi0 : delta ≤ Phi 0)
    (hPhi : Differentiable ℝ Phi)
    (hderiv : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ Phi z‖ ≤ M)
    {z : E} (hz : ‖z‖ ≤ positiveValuePersistenceRadius delta M) :
    delta / 2 ≤ Phi z := by
  have hzOne : ‖z‖ ≤ 1 := hz.trans (positiveValuePersistenceRadius_le_one delta M)
  have hbound (w : E) (hw : w ∈ segment ℝ (0 : E) z) : ‖fderiv ℝ Phi w‖ ≤ M := by
    apply hderiv w
    have hwz : ‖w - 0‖ ≤ ‖z - 0‖ := norm_sub_le_of_mem_segment hw
    have hwz' : ‖w‖ ≤ ‖z‖ := by simpa only [sub_zero] using hwz
    exact hwz'.trans hzOne
  have hmv := (convex_segment (0 : E) z).norm_image_sub_le_of_norm_fderiv_le
    (s := segment ℝ (0 : E) z) (x := (0 : E)) (y := z) (C := M)
    (fun w _ ↦ hPhi w) hbound (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  have hvariation : |Phi z - Phi 0| ≤ M * ‖z‖ := by
    simpa [Real.norm_eq_abs] using hmv
  have hsmall : M * ‖z‖ ≤ delta / 2 :=
    (mul_le_mul_of_nonneg_left hz hM).trans
      (mul_positiveValuePersistenceRadius_le_half hdelta.le hM)
  have hdrop : Phi 0 - Phi z ≤ delta / 2 := by
    calc
      Phi 0 - Phi z ≤ |Phi z - Phi 0| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ M * ‖z‖ := hvariation
      _ ≤ delta / 2 := hsmall
  linarith

section RegularizedSqrt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The everywhere-smooth square root used by the positive-value alternative. -/
def regularizedPositiveSqrt (a : ℝ) (Phi : E → ℝ) (x : E) : ℝ :=
  Real.sqrt (positiveIdentityRegularization a (Phi x))

theorem regularizedPositiveSqrt_contDiff {a : ℝ} {Phi : E → ℝ}
    (ha : 0 < a) (hPhi : ContDiff ℝ 4 Phi) :
    ContDiff ℝ 4 (regularizedPositiveSqrt a Phi) := by
  have hreg : ContDiff ℝ 4 (fun x ↦ positiveIdentityRegularization a (Phi x)) :=
    (positiveIdentityRegularization_contDiff a).comp hPhi
  exact hreg.sqrt (fun x ↦ ne_of_gt (positiveIdentityRegularization_pos ha))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem regularizedPositiveSqrt_eq {a : ℝ} {Phi : E → ℝ} {x : E}
    (ha : 0 < a) (hx : a ≤ Phi x) :
    regularizedPositiveSqrt a Phi x = Real.sqrt (Phi x) := by
  rw [regularizedPositiveSqrt, positiveIdentityRegularization_eq_self ha hx]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem regularizedPositiveSqrt_sq {a : ℝ} {Phi : E → ℝ} {x : E}
    (ha : 0 < a) (hx : a ≤ Phi x) :
    regularizedPositiveSqrt a Phi x ^ 2 = Phi x := by
  rw [regularizedPositiveSqrt_eq ha hx, Real.sq_sqrt (ha.le.trans hx)]


/-- On a bounded scalar interval, all derivatives through order four of the fixed regularized
square-root function admit one common bound. -/
theorem exists_regularizedPositiveSqrt_scalar_deriv_bound (a B : ℝ)
    (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, |t| ≤ B → ∀ j, j ≤ 4 →
        ‖iteratedFDeriv ℝ j
          (regularizedPositiveSqrt a (fun s : ℝ ↦ s)) t‖ ≤ K := by
  let outer : ℝ → ℝ := regularizedPositiveSqrt a (fun s : ℝ ↦ s)
  have houter : ContDiff ℝ 4 outer :=
    regularizedPositiveSqrt_contDiff ha contDiff_id
  have hbound (j : ℕ) (hj : j ≤ 4) :
      ∃ K : ℝ, ∀ t ∈ Set.Icc (-B) B, ‖iteratedFDeriv ℝ j outer t‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((houter.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn)
  obtain ⟨K0, hK0⟩ := hbound 0 (by norm_num)
  obtain ⟨K1, hK1⟩ := hbound 1 (by norm_num)
  obtain ⟨K2, hK2⟩ := hbound 2 (by norm_num)
  obtain ⟨K3, hK3⟩ := hbound 3 (by norm_num)
  obtain ⟨K4, hK4⟩ := hbound 4 (by norm_num)
  have hzero : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, hB⟩
  have hK0nonneg : 0 ≤ K0 := (norm_nonneg _).trans (hK0 0 hzero)
  have hK1nonneg : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0 hzero)
  have hK2nonneg : 0 ≤ K2 := (norm_nonneg _).trans (hK2 0 hzero)
  have hK3nonneg : 0 ≤ K3 := (norm_nonneg _).trans (hK3 0 hzero)
  have hK4nonneg : 0 ≤ K4 := (norm_nonneg _).trans (hK4 0 hzero)
  let K := K0 + K1 + K2 + K3 + K4
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro t ht j hj
  have htIcc : t ∈ Set.Icc (-B) B := abs_le.mp ht
  interval_cases j
  · exact (hK0 t htIcc).trans (by dsimp [K]; linarith)
  · exact (hK1 t htIcc).trans (by dsimp [K]; linarith)
  · exact (hK2 t htIcc).trans (by dsimp [K]; linarith)
  · exact (hK3 t htIcc).trans (by dsimp [K]; linarith)
  · exact (hK4 t htIcc).trans (by dsimp [K]; linarith)

/-- Bounded jets of a scalar field give dimension-independent bounded jets of its regularized
square root.  The bound depends only on the threshold and the common input-jet bound. -/
theorem exists_uniform_regularizedPositiveSqrt_deriv_bound (a M : ℝ)
    (ha : 0 < a) (hM : 1 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {Phi : (Fin n → ℝ) → ℝ}, ContDiff ℝ 4 Phi →
        ∀ x : Fin n → ℝ,
          (∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q Phi x‖ ≤ M) →
          ∀ j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j (regularizedPositiveSqrt a Phi) x‖ ≤ A := by
  obtain ⟨K, hKnonneg, houterBound⟩ :=
    exists_regularizedPositiveSqrt_scalar_deriv_bound a M ha (zero_le_one.trans hM)
  let outer : ℝ → ℝ := regularizedPositiveSqrt a (fun s : ℝ ↦ s)
  let A : ℝ := (Nat.factorial 4 : ℝ) * K * M ^ 4
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro n Phi hPhi x hPhiBound j hj
  have hvalue : |Phi x| ≤ M := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hPhiBound 0 (by norm_num)
  have houter : ContDiff ℝ 4 outer :=
    regularizedPositiveSqrt_contDiff ha contDiff_id
  have hinner (i : ℕ) (hiOne : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i Phi x‖ ≤ M ^ i := by
    calc
      ‖iteratedFDeriv ℝ i Phi x‖ ≤ M := hPhiBound i (hi.trans hj)
      _ = M ^ 1 := by ring
      _ ≤ M ^ i := pow_le_pow_right₀ hM hiOne
  have hcomp := norm_iteratedFDeriv_comp_le houter hPhi
    (by exact_mod_cast hj) x
    (C := K) (D := M)
    (fun i hi ↦ houterBound (Phi x) hvalue i (hi.trans hj)) hinner
  have hfactorial : (j.factorial : ℝ) ≤ (Nat.factorial 4 : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hpower : M ^ j ≤ M ^ 4 := pow_le_pow_right₀ hM hj
  rw [show regularizedPositiveSqrt a Phi = outer ∘ Phi by rfl]
  calc
    ‖iteratedFDeriv ℝ j (outer ∘ Phi) x‖ ≤ (j.factorial : ℝ) * K * M ^ j := hcomp
    _ ≤ (Nat.factorial 4 : ℝ) * K * M ^ 4 := by gcongr
    _ = A := rfl

end RegularizedSqrt


section CutoffRoot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The compactly supported positive-branch root.  Regularization is performed before the cutoff
is multiplied in, so the function remains globally C4 even where `Phi` is not positive. -/
def positiveValuePatchRoot (a : ℝ) (cutoff Phi : E → ℝ) (x : E) : ℝ :=
  cutoff x * regularizedPositiveSqrt a Phi x

theorem positiveValuePatchRoot_contDiff {a : ℝ} {cutoff Phi : E → ℝ}
    (ha : 0 < a) (hcutoff : ContDiff ℝ 4 cutoff) (hPhi : ContDiff ℝ 4 Phi) :
    ContDiff ℝ 4 (positiveValuePatchRoot a cutoff Phi) :=
  hcutoff.mul (regularizedPositiveSqrt_contDiff ha hPhi)

omit [NormedSpace ℝ E] in
theorem positiveValuePatchRoot_compactSupport {a : ℝ} {cutoff Phi : E → ℝ}
    (hcutoff : HasCompactSupport cutoff) :
    HasCompactSupport (positiveValuePatchRoot a cutoff Phi) :=
  hcutoff.mul_right

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem support_positiveValuePatchRoot_subset (a : ℝ) (cutoff Phi : E → ℝ) :
    Function.support (positiveValuePatchRoot a cutoff Phi) ⊆ Function.support cutoff := by
  intro x hx hcutoff
  apply hx
  simp [positiveValuePatchRoot, hcutoff]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- If the cutoff is supported in the positive region, the global root has the required exact
square, both on and off the support. -/
theorem positiveValuePatchRoot_sq {a : ℝ} {cutoff Phi : E → ℝ}
    (ha : 0 < a) (hlower : ∀ x, cutoff x ≠ 0 → a ≤ Phi x) (x : E) :
    positiveValuePatchRoot a cutoff Phi x ^ 2 = cutoff x ^ 2 * Phi x := by
  by_cases hcutoff : cutoff x = 0
  · simp [positiveValuePatchRoot, hcutoff]
  · rw [positiveValuePatchRoot, mul_pow,
      regularizedPositiveSqrt_sq ha (hlower x hcutoff)]

end CutoffRoot

/-- Uniform C4 bounds persist after multiplying the positive root by a cutoff with uniformly
bounded C4 jets. -/
theorem exists_uniform_positiveValuePatchRoot_deriv_bound
    (a Mcut MPhi : ℝ) (ha : 0 < a) (hMcut : 0 ≤ Mcut) (hMPhi : 1 ≤ MPhi) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {cutoff Phi : (Fin n → ℝ) → ℝ},
        ContDiff ℝ 4 cutoff → ContDiff ℝ 4 Phi →
        ∀ x : Fin n → ℝ,
          (∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q cutoff x‖ ≤ Mcut) →
          (∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q Phi x‖ ≤ MPhi) →
          ∀ j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j (positiveValuePatchRoot a cutoff Phi) x‖ ≤ A := by
  obtain ⟨Aroot, hAroot, hroot⟩ :=
    exists_uniform_regularizedPositiveSqrt_deriv_bound a MPhi ha hMPhi
  let A := 16 * Mcut * Aroot
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro n cutoff Phi hcutoff hPhi x hcutoffBound hPhiBound j hj
  have hrootSmooth := regularizedPositiveSqrt_contDiff ha hPhi
  have hproduct := norm_iteratedFDeriv_mul_le hcutoff hrootSmooth x
    (by exact_mod_cast hj)
  have hsum :
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i cutoff x‖ *
            ‖iteratedFDeriv ℝ (j - i) (regularizedPositiveSqrt a Phi) x‖ ≤
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mcut * Aroot := by
    apply Finset.sum_le_sum
    intro i hi
    have hiJ : i ≤ j := Finset.mem_range_succ_iff.mp hi
    have hsubJ : j - i ≤ j := Nat.sub_le j i
    gcongr
    · exact hcutoffBound i (hiJ.trans hj)
    · exact hroot hPhi x hPhiBound (j - i) (hsubJ.trans hj)
  have hchoose :
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mcut * Aroot) =
        (2 : ℝ) ^ j * Mcut * Aroot := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    norm_cast
    rw [Nat.sum_range_choose]
  have hpow : (2 : ℝ) ^ j ≤ 16 := by
    interval_cases j <;> norm_num
  change ‖iteratedFDeriv ℝ j
    (fun y ↦ cutoff y * regularizedPositiveSqrt a Phi y) x‖ ≤ A
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i cutoff x‖ *
            ‖iteratedFDeriv ℝ (j - i) (regularizedPositiveSqrt a Phi) x‖ := hproduct
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mcut * Aroot := hsum
    _ = (2 : ℝ) ^ j * Mcut * Aroot := hchoose
    _ ≤ 16 * Mcut * Aroot := by gcongr
    _ = A := rfl


section IntrinsicPatch

/-- The intrinsic patch stays uniformly positive on an explicit ball whenever its value at the
origin clears a fixed threshold.  The derivative bound is supplied by `ParentPatch`. -/
theorem intrinsicRescaledPatch_lower_bound_on_positiveValueBall
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) {delta : ℝ} (hdelta : 0 < delta)
    (hcenter : delta ≤ intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0)
    {z : Fin n → ℝ}
    (hz : ‖z‖ ≤ positiveValuePersistenceRadius delta (4 * (C + 1))) :
    delta / 2 ≤ intrinsicRescaledPatch u c (nonnegativeJetScale u c) z := by
  let Phi := intrinsicRescaledPatch u c (nonnegativeJetScale u c)
  let M := 4 * (C + 1)
  have hM : 0 ≤ M := by
    dsimp [M]
    nlinarith [hcontrol.constant_nonneg]
  have hPhi : ContDiff ℝ 6 Phi :=
    intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)
  apply lower_bound_on_positiveValueBall hdelta hM hcenter
      (hPhi.differentiable (by norm_num))
  · intro w hw
    have hbound := intrinsicRescaledPatch_uniform_deriv_on_unitBall
      hu hcontrol c hR w hw 1 (by norm_num)
    simpa only [Phi, M, norm_iteratedFDeriv_one] using hbound
  · simpa [M] using hz

/-- The globally regularized root of an intrinsically rescaled positive patch. -/
def intrinsicPositiveValueRoot {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (c : Fin n → ℝ) (R delta : ℝ) : (Fin n → ℝ) → ℝ :=
  regularizedPositiveSqrt (delta / 2) (intrinsicRescaledPatch u c R)

theorem intrinsicPositiveValueRoot_contDiff {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 6 u) (c : Fin n → ℝ) (R : ℝ) {delta : ℝ}
    (hdelta : 0 < delta) :
    ContDiff ℝ 4 (intrinsicPositiveValueRoot u c R delta) := by
  exact regularizedPositiveSqrt_contDiff (half_pos hdelta)
    ((intrinsicRescaledPatch_contDiff hu c R).of_le (by norm_num))

/-- On the persistence ball, the intrinsic positive root is the true square root. -/
theorem intrinsicPositiveValueRoot_eq_sqrt
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) {delta : ℝ} (hdelta : 0 < delta)
    (hcenter : delta ≤ intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0)
    {z : Fin n → ℝ}
    (hz : ‖z‖ ≤ positiveValuePersistenceRadius delta (4 * (C + 1))) :
    intrinsicPositiveValueRoot u c (nonnegativeJetScale u c) delta z =
      Real.sqrt (intrinsicRescaledPatch u c (nonnegativeJetScale u c) z) := by
  apply regularizedPositiveSqrt_eq (half_pos hdelta)
  exact intrinsicRescaledPatch_lower_bound_on_positiveValueBall
    hu hcontrol c hR hdelta hcenter hz

/-- Consequently, the intrinsic positive root has exactly the desired square on that ball. -/
theorem intrinsicPositiveValueRoot_sq
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) {delta : ℝ} (hdelta : 0 < delta)
    (hcenter : delta ≤ intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0)
    {z : Fin n → ℝ}
    (hz : ‖z‖ ≤ positiveValuePersistenceRadius delta (4 * (C + 1))) :
    intrinsicPositiveValueRoot u c (nonnegativeJetScale u c) delta z ^ 2 =
      intrinsicRescaledPatch u c (nonnegativeJetScale u c) z := by
  rw [intrinsicPositiveValueRoot_eq_sqrt hu hcontrol c hR hdelta hcenter hz,
    Real.sq_sqrt (intrinsicRescaledPatch_nonnegative hu.nonnegative c hR z)]

/-- A cutoff supported in the persistence ball turns the intrinsic patch into one exact global
square term after multiplication by the squared cutoff. -/
theorem intrinsic_positiveValuePatchRoot_sq
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) {delta : ℝ} (hdelta : 0 < delta)
    (hcenter : delta ≤ intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0)
    {cutoff : (Fin n → ℝ) → ℝ}
    (hsupport : ∀ z, cutoff z ≠ 0 →
      ‖z‖ ≤ positiveValuePersistenceRadius delta (4 * (C + 1)))
    (z : Fin n → ℝ) :
    positiveValuePatchRoot (delta / 2) cutoff
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) z ^ 2 =
      cutoff z ^ 2 * intrinsicRescaledPatch u c (nonnegativeJetScale u c) z := by
  apply positiveValuePatchRoot_sq (half_pos hdelta)
  intro w hw
  exact intrinsicRescaledPatch_lower_bound_on_positiveValueBall
    hu hcontrol c hR hdelta hcenter (hsupport w hw)

/-- The C4 jets of all intrinsic positive roots are bounded by a constant depending only on the
jet-control constant and the fixed positivity threshold, not on dimension, center, or scale. -/
theorem exists_uniform_intrinsicPositiveValueRoot_deriv_bound
    (C delta : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {u : (Fin n → ℝ) → ℝ}, NormalizedNonnegativeC6 u →
        NonnegativeJetControl u C → ∀ (c : Fin n → ℝ),
          0 < nonnegativeJetScale u c → ∀ z, ‖z‖ ≤ 1 →
            ∀ j, j ≤ 4 →
              ‖iteratedFDeriv ℝ j
                (intrinsicPositiveValueRoot u c (nonnegativeJetScale u c) delta) z‖ ≤ A := by
  let M := 4 * (C + 1)
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith
  obtain ⟨A, hA, hroot⟩ :=
    exists_uniform_regularizedPositiveSqrt_deriv_bound (delta / 2) M
      (half_pos hdelta) hM
  refine ⟨A, hA, ?_⟩
  intro n u hu hcontrol c hR z hz j hj
  apply hroot
    ((intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)).of_le
      (by norm_num)) z
  · intro q hq
    exact intrinsicRescaledPatch_uniform_deriv_on_unitBall
      hu hcontrol c hR z hz q (hq.trans (by norm_num))
  · exact hj

/-- The same uniform conclusion after multiplication by any cutoff with a common C4 jet bound. -/
theorem exists_uniform_intrinsicPositiveValuePatchRoot_deriv_bound
    (C delta Mcut : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) (hMcut : 0 ≤ Mcut) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {u : (Fin n → ℝ) → ℝ} {cutoff : (Fin n → ℝ) → ℝ},
        NormalizedNonnegativeC6 u → NonnegativeJetControl u C →
        ContDiff ℝ 4 cutoff → ∀ (c : Fin n → ℝ),
          0 < nonnegativeJetScale u c → ∀ z, ‖z‖ ≤ 1 →
            (∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q cutoff z‖ ≤ Mcut) →
            ∀ j, j ≤ 4 →
              ‖iteratedFDeriv ℝ j
                (positiveValuePatchRoot (delta / 2) cutoff
                  (intrinsicRescaledPatch u c (nonnegativeJetScale u c))) z‖ ≤ A := by
  let M := 4 * (C + 1)
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith
  obtain ⟨A, hA, hroot⟩ :=
    exists_uniform_positiveValuePatchRoot_deriv_bound
      (delta / 2) Mcut M (half_pos hdelta) hMcut hM
  refine ⟨A, hA, ?_⟩
  intro n u cutoff hu hcontrol hcutoff c hR z hz hcutoffBound j hj
  apply hroot hcutoff
    ((intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)).of_le
      (by norm_num)) z hcutoffBound
  · intro q hq
    exact intrinsicRescaledPatch_uniform_deriv_on_unitBall
      hu hcontrol c hR z hz q (hq.trans (by norm_num))
  · exact hj


/-- If the cutoff support lies in the intrinsic unit ball, the preceding local estimate is a
global derivative estimate: outside that ball every derivative vanishes by support localization. -/
theorem exists_uniform_intrinsicPositiveValuePatchRoot_global_deriv_bound
    (C delta Mcut : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) (hMcut : 0 ≤ Mcut) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {u : (Fin n → ℝ) → ℝ} {cutoff : (Fin n → ℝ) → ℝ},
        NormalizedNonnegativeC6 u → NonnegativeJetControl u C →
        ContDiff ℝ 4 cutoff → ∀ (c : Fin n → ℝ),
          0 < nonnegativeJetScale u c →
          Function.support cutoff ⊆ Metric.closedBall 0 1 →
          (∀ z q, q ≤ 4 → ‖iteratedFDeriv ℝ q cutoff z‖ ≤ Mcut) →
          ∀ z j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j
              (positiveValuePatchRoot (delta / 2) cutoff
                (intrinsicRescaledPatch u c (nonnegativeJetScale u c))) z‖ ≤ A := by
  obtain ⟨A, hA, hlocal⟩ :=
    exists_uniform_intrinsicPositiveValuePatchRoot_deriv_bound
      C delta Mcut hC hdelta hMcut
  refine ⟨A, hA, ?_⟩
  intro n u cutoff hu hcontrol hcutoff c hR hsupport hcutoffBound z j hj
  by_cases hz : ‖z‖ ≤ 1
  · exact hlocal hu hcontrol hcutoff c hR z hz (hcutoffBound z) j hj
  · let root : (Fin n → ℝ) → ℝ :=
      positiveValuePatchRoot (delta / 2) cutoff
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c))
    have hrootSupport : Function.support root ⊆ Function.support cutoff := by
      simpa [root] using support_positiveValuePatchRoot_subset
        (delta / 2) cutoff (intrinsicRescaledPatch u c (nonnegativeJetScale u c))
    have hrootTopologicalSupport : tsupport root ⊆ Metric.closedBall 0 1 :=
      closure_minimal (hrootSupport.trans hsupport) Metric.isClosed_closedBall
    have hzBall : z ∉ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzTopologicalSupport : z ∉ tsupport root :=
      fun hmem ↦ hzBall (hrootTopologicalSupport hmem)
    have hzDerivSupport : z ∉ Function.support (iteratedFDeriv ℝ j root) :=
      fun hmem ↦ hzTopologicalSupport (support_iteratedFDeriv_subset j hmem)
    have hzero : iteratedFDeriv ℝ j root z = 0 := by
      simpa [Function.mem_support] using hzDerivSupport
    rw [show positiveValuePatchRoot (delta / 2) cutoff
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) = root by rfl,
      hzero, norm_zero]
    exact hA

end IntrinsicPatch

end OptimalConvergenceRates.QuarticConvergence

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.PositiveValueCutoff
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/PositiveValueCutoff.lean

  A concrete geometric cutoff for the positive-value branch.
-/



open Set
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.QuarticConvergence

/-- The outer radius of the positive-value cutoff. -/
def positiveValueCutoffRadius (C delta : ℝ) : ℝ :=
  positiveValuePersistenceRadius delta (4 * (C + 1))

/-- The inner radius of the positive-value cutoff.  The factor two is exactly the ratio between
the inner and outer radii of `unitScaleBump`. -/
def positiveValueCutoffInnerRadius (C delta : ℝ) : ℝ :=
  positiveValueCutoffRadius C delta / 2

/-- The fixed radial cutoff used in the positive-value alternative.  It is one on the closed
half-radius ball and has support exactly the open persistence ball. -/
def positiveValueCutoff (n : ℕ) (C delta : ℝ) : (Fin n → ℝ) → ℝ :=
  rescaledUnitBump 0 (positiveValueCutoffInnerRadius C delta)

theorem positiveValueCutoffRadius_pos {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 < delta) :
    0 < positiveValueCutoffRadius C delta := by
  apply positiveValuePersistenceRadius_pos hdelta
  positivity

theorem positiveValueCutoffRadius_le_one (C delta : ℝ) :
    positiveValueCutoffRadius C delta ≤ 1 :=
  positiveValuePersistenceRadius_le_one _ _

theorem positiveValueCutoffInnerRadius_pos {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    0 < positiveValueCutoffInnerRadius C delta := by
  exact half_pos (positiveValueCutoffRadius_pos hC hdelta)

theorem positiveValueCutoffInnerRadius_le_one {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    positiveValueCutoffInnerRadius C delta ≤ 1 := by
  have hpos := positiveValueCutoffRadius_pos hC hdelta
  have hle := positiveValueCutoffRadius_le_one C delta
  dsimp [positiveValueCutoffInnerRadius]
  linarith

theorem two_mul_positiveValueCutoffInnerRadius (C delta : ℝ) :
    2 * positiveValueCutoffInnerRadius C delta = positiveValueCutoffRadius C delta := by
  dsimp [positiveValueCutoffInnerRadius]
  ring

theorem positiveValueCutoff_contDiff (n : ℕ) (C delta : ℝ) :
    ContDiff ℝ 6 (positiveValueCutoff n C delta) := by
  exact rescaledUnitBump_contDiff 0 (positiveValueCutoffInnerRadius C delta)

theorem positiveValueCutoff_compactSupport (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    HasCompactSupport (positiveValueCutoff n C delta) := by
  let r := positiveValueCutoffInnerRadius C delta
  have hr : 0 < r := positiveValueCutoffInnerRadius_pos hC hdelta
  rw [positiveValueCutoff, ← centeredScaleBump_eq_rescaledUnitBump (0 : Fin n → ℝ) hr]
  exact (centeredScaleBump (0 : Fin n → ℝ) r hr).hasCompactSupport

/-- The nonzero locus is exactly the explicit persistence ball, including in dimension zero. -/
theorem support_positiveValueCutoff (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    Function.support (positiveValueCutoff n C delta) =
      Metric.ball 0 (positiveValueCutoffRadius C delta) := by
  rw [positiveValueCutoff, support_rescaledUnitBump 0
    (positiveValueCutoffInnerRadius_pos hC hdelta),
    two_mul_positiveValueCutoffInnerRadius]

theorem positiveValueCutoff_eq_one (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) {z : Fin n → ℝ}
    (hz : z ∈ Metric.closedBall 0 (positiveValueCutoffInnerRadius C delta)) :
    positiveValueCutoff n C delta z = 1 := by
  exact rescaledUnitBump_eq_one 0 (positiveValueCutoffInnerRadius_pos hC hdelta) hz

theorem positiveValueCutoff_mem_Icc (n : ℕ) (C delta : ℝ) (z : Fin n → ℝ) :
    positiveValueCutoff n C delta z ∈ Set.Icc (0 : ℝ) 1 := by
  exact rescaledUnitBump_mem_Icc 0 (positiveValueCutoffInnerRadius C delta) z

/-- Every nonzero cutoff value lies where the positive patch is bounded below. -/
theorem norm_lt_positiveValueCutoffRadius_of_ne_zero (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) {z : Fin n → ℝ}
    (hz : positiveValueCutoff n C delta z ≠ 0) :
    ‖z‖ < positiveValueCutoffRadius C delta := by
  have hzSupport : z ∈ Function.support (positiveValueCutoff n C delta) := hz
  rw [support_positiveValueCutoff n hC hdelta, Metric.mem_ball, dist_zero_right] at hzSupport
  exact hzSupport

theorem support_positiveValueCutoff_subset_closedBall_one (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    Function.support (positiveValueCutoff n C delta) ⊆ Metric.closedBall 0 1 := by
  rw [support_positiveValueCutoff n hC hdelta]
  exact (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (positiveValueCutoffRadius_le_one C delta)))

/-- The fixed profile supplies scale-invariant `C⁶` bounds for the cutoff.  For each ambient
dimension the constant is independent of `C`, `delta`, and hence of the persistence radius. -/
theorem exists_positiveValueCutoff_scaled_deriv_bound (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j, j ≤ 6 → ∀ z,
      ‖iteratedFDeriv ℝ j (positiveValueCutoff n C delta) z‖ *
          positiveValueCutoffInnerRadius C delta ^ j ≤ A := by
  obtain ⟨A, hA, hprofile⟩ := unitScaleBump_uniform_deriv_bound n
  refine ⟨A, hA, ?_⟩
  intro j hj z
  exact rescaledUnitBump_scaled_deriv_bound hprofile 0
    (positiveValueCutoffInnerRadius_pos hC hdelta) j hj z

/-- A common unscaled `C⁴` bound for the concrete cutoff. -/
theorem exists_positiveValueCutoff_deriv_bound (n : ℕ) {C delta : ℝ}
    (hC : 0 ≤ C) (hdelta : 0 < delta) :
    ∃ Mcut : ℝ, 1 ≤ Mcut ∧ ∀ z j, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (positiveValueCutoff n C delta) z‖ ≤ Mcut := by
  obtain ⟨A, hA, hscaled⟩ := exists_positiveValueCutoff_scaled_deriv_bound n hC hdelta
  let r := positiveValueCutoffInnerRadius C delta
  have hr : 0 < r := positiveValueCutoffInnerRadius_pos hC hdelta
  have hrOne : r ≤ 1 := positiveValueCutoffInnerRadius_le_one hC hdelta
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hrOne
  let Mcut := A * r⁻¹ ^ 4
  have hinvPow : 1 ≤ r⁻¹ ^ 4 := by
    simpa only [pow_zero] using pow_le_pow_right₀ hinv (Nat.zero_le 4)
  have hMcut : 1 ≤ Mcut := by
    dsimp [Mcut]
    simpa only [one_mul] using
      mul_le_mul hA hinvPow (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hA)
  refine ⟨Mcut, hMcut, ?_⟩
  intro z j hj
  have hs := hscaled j (hj.trans (by norm_num)) z
  have hdiv : ‖iteratedFDeriv ℝ j (positiveValueCutoff n C delta) z‖ ≤
      A / r ^ j := (le_div_iff₀ (pow_pos hr j)).2 hs
  calc
    ‖iteratedFDeriv ℝ j (positiveValueCutoff n C delta) z‖ ≤ A / r ^ j := hdiv
    _ = A * r⁻¹ ^ j := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ A * r⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv hj) (zero_le_one.trans hA)
    _ = Mcut := rfl

/-- The concrete positive cutoff makes the regularized root an exact square globally. -/
theorem positiveValueCutoff_root_sq
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) {delta : ℝ} (hdelta : 0 < delta)
    (hcenter : delta ≤ intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0)
    (z : Fin n → ℝ) :
    positiveValuePatchRoot (delta / 2) (positiveValueCutoff n C delta)
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) z ^ 2 =
      positiveValueCutoff n C delta z ^ 2 *
        intrinsicRescaledPatch u c (nonnegativeJetScale u c) z := by
  have hC : 0 ≤ C := hcontrol.constant_nonneg
  apply intrinsic_positiveValuePatchRoot_sq hu hcontrol c hR hdelta hcenter
  intro w hw
  exact (norm_lt_positiveValueCutoffRadius_of_ne_zero n hC hdelta hw).le

/-- The complete analytic package needed for the positive branch: a globally bounded compactly
supported `C⁴` root, uniform over the normalized input and its center. -/
theorem exists_positiveValueCutoff_root_global_deriv_bound
    (n : ℕ) {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 < delta) :
    ∃ Aroot : ℝ, 0 ≤ Aroot ∧
      ∀ {u : (Fin n → ℝ) → ℝ}, NormalizedNonnegativeC6 u →
        NonnegativeJetControl u C → ∀ (c : Fin n → ℝ),
          0 < nonnegativeJetScale u c → ∀ z j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j
              (positiveValuePatchRoot (delta / 2) (positiveValueCutoff n C delta)
                (intrinsicRescaledPatch u c (nonnegativeJetScale u c))) z‖ ≤ Aroot := by
  obtain ⟨Mcut, hMcut, hcutoffBound⟩ :=
    exists_positiveValueCutoff_deriv_bound n hC hdelta
  obtain ⟨Aroot, hAroot, hroot⟩ :=
    exists_uniform_intrinsicPositiveValuePatchRoot_global_deriv_bound
      C delta Mcut hC hdelta (zero_le_one.trans hMcut)
  refine ⟨Aroot, hAroot, ?_⟩
  intro u hu hcontrol c hR z j hj
  exact hroot hu hcontrol ((positiveValueCutoff_contDiff n C delta).of_le (by norm_num))
    c hR (support_positiveValueCutoff_subset_closedBall_one n hC hdelta)
    hcutoffBound z j hj

/-- Atom-scale form of the preceding global bound.  The right side is exactly the normalization
used by `EuclideanAtomFamily.scaled_jets` when the normalized positive root is assigned the
persistence-radius ball. -/
theorem exists_positiveValueCutoff_root_atom_bound
    (n : ℕ) {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 < delta) :
    ∃ Katom : ℝ, 0 < Katom ∧
      ∀ {u : (Fin n → ℝ) → ℝ}, NormalizedNonnegativeC6 u →
        NonnegativeJetControl u C → ∀ (c : Fin n → ℝ),
          0 < nonnegativeJetScale u c → ∀ z j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j
                (positiveValuePatchRoot (delta / 2) (positiveValueCutoff n C delta)
                  (intrinsicRescaledPatch u c (nonnegativeJetScale u c))) z‖ *
                positiveValueCutoffRadius C delta ^ j ≤
              Katom * positiveValueCutoffRadius C delta ^ 2 := by
  obtain ⟨Aroot, hAroot, hroot⟩ :=
    exists_positiveValueCutoff_root_global_deriv_bound n hC hdelta
  let rho := positiveValueCutoffRadius C delta
  have hrho : 0 < rho := positiveValueCutoffRadius_pos hC hdelta
  have hrhoOne : rho ≤ 1 := positiveValueCutoffRadius_le_one C delta
  let A := max 1 Aroot
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let Katom := A / rho ^ 2
  have hKatom : 0 < Katom := div_pos hA (pow_pos hrho 2)
  refine ⟨Katom, hKatom, ?_⟩
  intro u hu hcontrol c hR z j hj
  have hpow : rho ^ j ≤ 1 := by
    simpa only [one_pow] using pow_le_one₀ (n := j) hrho.le hrhoOne
  have hnorm : ‖iteratedFDeriv ℝ j
      (positiveValuePatchRoot (delta / 2) (positiveValueCutoff n C delta)
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c))) z‖ ≤ A :=
    (hroot hu hcontrol c hR z j hj).trans (le_max_right _ _)
  calc
    ‖iteratedFDeriv ℝ j
          (positiveValuePatchRoot (delta / 2) (positiveValueCutoff n C delta)
            (intrinsicRescaledPatch u c (nonnegativeJetScale u c))) z‖ * rho ^ j
        ≤ A * 1 := mul_le_mul hnorm hpow (pow_nonneg hrho.le j) hA.le
    _ = A := mul_one A
    _ = Katom * rho ^ 2 := by
      dsimp [Katom]
      field_simp

namespace FineQuantitativeScaleCover

/-- A fine-cover cutoff written in the intrinsic coordinates of its own center. -/
def intrinsicCutoff {n : ℕ} {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) (i : ℕ) :
    (Fin n → ℝ) → ℝ :=
  fun z ↦ cover.cutoff i
    (cover.center i + nonnegativeJetScale u (cover.center i) • z)

theorem intrinsicCutoff_contDiff {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    (i : ℕ) : ContDiff ℝ 6 (cover.intrinsicCutoff i) := by
  exact (cover.cutoff_contDiff i).comp (by fun_prop)

theorem intrinsicCutoff_support_subset {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) :
    Function.support (cover.intrinsicCutoff i) ⊆ Metric.ball 0 (2 * sigma) := by
  intro z hz
  let R := nonnegativeJetScale u (cover.center i)
  let r := cover.radius i
  have hr : 0 < r := cover.radius_pos i hi
  have hrR : r ≤ R := (cover.radius_comparable i hi).1
  have hR : 0 < R := hr.trans_le hrR
  have hcut : cover.center i + R • z ∈ Function.support (cover.cutoff i) := hz
  have hball := cover.cutoff_support i hcut
  have hdist : R * ‖z‖ < 2 * r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le] using hball
  have hratio : ‖z‖ < (2 * r) / R := by
    rw [lt_div_iff₀ hR]
    simpa [mul_comm] using hdist
  have hrFine : r ≤ sigma * R := cover.radius_le_fine i hi
  have hratioFine : (2 * r) / R ≤ 2 * sigma := by
    rw [div_le_iff₀ hR]
    nlinarith
  have hzNorm : ‖z‖ < 2 * sigma := hratio.trans_le hratioFine
  simpa only [Metric.mem_ball, dist_zero_right] using hzNorm

theorem intrinsicCutoff_compactSupport {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) : HasCompactSupport (cover.intrinsicCutoff i) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin n → ℝ) (2 * sigma))
  exact (cover.intrinsicCutoff_support_subset hi).trans Metric.ball_subset_closedBall

theorem intrinsicCutoff_ne_zero_norm_lt {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) {z : Fin n → ℝ}
    (hz : cover.intrinsicCutoff i z ≠ 0) : ‖z‖ < 2 * sigma := by
  have := cover.intrinsicCutoff_support_subset hi hz
  simpa only [Metric.mem_ball, dist_zero_right] using this


/-- The derivative of an intrinsic pullback gains the expected power of the parent scale. -/
theorem norm_iteratedFDeriv_intrinsicCutoff_le {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) {i : ℕ}
    (hi : i ∈ cover.active) (j : ℕ) (hj : j ≤ 6) (z : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (cover.intrinsicCutoff i) z‖ ≤
      ‖iteratedFDeriv ℝ j (cover.cutoff i)
          (cover.center i + nonnegativeJetScale u (cover.center i) • z)‖ *
        nonnegativeJetScale u (cover.center i) ^ j := by
  let R := nonnegativeJetScale u (cover.center i)
  let shifted : (Fin n → ℝ) → ℝ := fun w ↦ cover.cutoff i (cover.center i + w)
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    R • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hr : 0 < cover.radius i := cover.radius_pos i hi
  have hR : 0 < R := hr.trans_le (cover.radius_comparable i hi).1
  have hshift : ContDiff ℝ 6 shifted := (cover.cutoff_contDiff i).comp (by fun_prop)
  have hfun : cover.intrinsicCutoff i = shifted ∘ L := rfl
  have hcomp : iteratedFDeriv ℝ j (shifted ∘ L) z =
      (iteratedFDeriv ℝ j shifted (L z)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hshift z (by exact_mod_cast hj)
  have htranslate : iteratedFDeriv ℝ j shifted (L z) =
      iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + L z) := by
    simpa [shifted] using
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (cover.center i) (L z)
  have hnormL : ‖L‖ ≤ R := by
    dsimp only [L]
    calc
      ‖R • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
          ‖R‖ * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ :=
        norm_smul_le R (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      _ ≤ R * 1 := by
        rw [Real.norm_of_nonneg hR.le]
        gcongr
        exact ContinuousLinearMap.norm_id_le
      _ = R := mul_one R
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ R ^ j := by
    calc
      (∏ _ : Fin j, ‖L‖) ≤ ∏ _ : Fin j, R :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg L) (fun _ _ ↦ hnormL)
      _ = R ^ j := by simp
  rw [hfun, hcomp, htranslate]
  calc
    ‖(iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + L z)).compContinuousLinearMap
        (fun _ ↦ L)‖ ≤
      ‖iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + L z)‖ *
        ∏ _ : Fin j, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + L z)‖ * R ^ j :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j (cover.cutoff i)
          (cover.center i + nonnegativeJetScale u (cover.center i) • z)‖ *
        nonnegativeJetScale u (cover.center i) ^ j := by
      simp only [L, R, smul_apply, ContinuousLinearMap.id_apply]

/-- Fine-cover radius comparability turns the scaled cover estimate into a global intrinsic
derivative bound independent of the ambient dimension and the active index. -/
theorem intrinsicCutoff_uniform_deriv_bound {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) (hA : 1 ≤ A)
    {i : ℕ} (hi : i ∈ cover.active) (z : Fin n → ℝ) (j : ℕ) (hj : j ≤ 6) :
    ‖iteratedFDeriv ℝ j (cover.intrinsicCutoff i) z‖ ≤ A ^ 7 := by
  let R := nonnegativeJetScale u (cover.center i)
  let r := cover.radius i
  have hr : 0 < r := cover.radius_pos i hi
  have hR : 0 < R := hr.trans_le (cover.radius_comparable i hi).1
  have hcompare : R ≤ A * r := (cover.radius_comparable i hi).2
  have hRpow : R ^ j ≤ (A * r) ^ j := pow_le_pow_left₀ hR.le hcompare j
  have hpull := cover.norm_iteratedFDeriv_intrinsicCutoff_le hi j hj z
  calc
    ‖iteratedFDeriv ℝ j (cover.intrinsicCutoff i) z‖ ≤
        ‖iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + R • z)‖ * R ^ j :=
      hpull
    _ ≤ ‖iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + R • z)‖ *
        (A * r) ^ j := mul_le_mul_of_nonneg_left hRpow (norm_nonneg _)
    _ = A ^ j *
        (‖iteratedFDeriv ℝ j (cover.cutoff i) (cover.center i + R • z)‖ * r ^ j) := by
      rw [mul_pow]
      ring
    _ ≤ A ^ j * A := by
      exact mul_le_mul_of_nonneg_left (cover.scaled_cutoff i j hj _)
        (pow_nonneg (zero_le_one.trans hA) j)
    _ = A ^ (j + 1) := by rw [pow_succ]
    _ ≤ A ^ 7 := pow_le_pow_right₀ hA (Nat.succ_le_succ hj)

/-- The natural radius of a cover cutoff in intrinsic coordinates.  After undoing the parent
normalization it becomes exactly twice the physical cover radius. -/
def intrinsicCutoffRadius {n : ℕ} {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) (i : ℕ) : ℝ :=
  2 * cover.radius i / nonnegativeJetScale u (cover.center i)

theorem intrinsicCutoffRadius_pos {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) : 0 < cover.intrinsicCutoffRadius i := by
  have hr : 0 < cover.radius i := cover.radius_pos i hi
  have hR : 0 < nonnegativeJetScale u (cover.center i) :=
    hr.trans_le (cover.radius_comparable i hi).1
  exact div_pos (mul_pos (by norm_num) hr) hR

theorem intrinsicCutoffRadius_le_two_mul {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) : cover.intrinsicCutoffRadius i ≤ 2 * sigma := by
  have hr : 0 < cover.radius i := cover.radius_pos i hi
  have hR : 0 < nonnegativeJetScale u (cover.center i) :=
    hr.trans_le (cover.radius_comparable i hi).1
  rw [intrinsicCutoffRadius, div_le_iff₀ hR]
  nlinarith [cover.radius_le_fine i hi]

theorem intrinsicCutoff_support_subset_radius {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) {i : ℕ}
    (hi : i ∈ cover.active) :
    Function.support (cover.intrinsicCutoff i) ⊆
      Metric.ball 0 (cover.intrinsicCutoffRadius i) := by
  intro z hz
  let R := nonnegativeJetScale u (cover.center i)
  let r := cover.radius i
  have hr : 0 < r := cover.radius_pos i hi
  have hR : 0 < R := hr.trans_le (cover.radius_comparable i hi).1
  have hcut : cover.center i + R • z ∈ Function.support (cover.cutoff i) := hz
  have hball := cover.cutoff_support i hcut
  have hdist : R * ‖z‖ < 2 * r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le] using hball
  rw [Metric.mem_ball, dist_zero_right, intrinsicCutoffRadius]
  rw [lt_div_iff₀ hR]
  simpa [R, r, mul_comm] using hdist

theorem intrinsicCutoff_support_subset_persistenceBall {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A C delta : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) {i : ℕ}
    (hi : i ∈ cover.active)
    (hsigma : 2 * sigma ≤ positiveValueCutoffRadius C delta) :
    Function.support (cover.intrinsicCutoff i) ⊆
      Metric.closedBall 0 (positiveValueCutoffRadius C delta) := by
  intro z hz
  have hzBall := cover.intrinsicCutoff_support_subset hi hz
  rw [Metric.mem_ball, dist_zero_right] at hzBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hzBall.le.trans hsigma

theorem intrinsicCutoff_support_subset_closedBall_one {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A C delta : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) {i : ℕ}
    (hi : i ∈ cover.active)
    (hsigma : 2 * sigma ≤ positiveValueCutoffRadius C delta) :
    Function.support (cover.intrinsicCutoff i) ⊆ Metric.closedBall 0 1 :=
  (cover.intrinsicCutoff_support_subset_persistenceBall hi hsigma).trans
    (Metric.closedBall_subset_closedBall (positiveValueCutoffRadius_le_one C delta))

/-- The positive-value root for an actual fine-cover summand, in intrinsic parent coordinates. -/
def positiveRoot {n : ℕ} {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) (i : ℕ) (delta : ℝ) :
    (Fin n → ℝ) → ℝ :=
  positiveValuePatchRoot (delta / 2) (cover.intrinsicCutoff i)
    (intrinsicRescaledPatch u (cover.center i)
      (nonnegativeJetScale u (cover.center i)))

theorem positiveRoot_contDiff {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    (hu : NormalizedNonnegativeC6 u) (i : ℕ) {delta : ℝ} (hdelta : 0 < delta) :
    ContDiff ℝ 4 (cover.positiveRoot i delta) := by
  exact positiveValuePatchRoot_contDiff (half_pos hdelta)
    ((cover.intrinsicCutoff_contDiff i).of_le (by norm_num))
    ((intrinsicRescaledPatch_contDiff hu.contDiff (cover.center i)
      (nonnegativeJetScale u (cover.center i))).of_le (by norm_num))

theorem positiveRoot_compactSupport {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) (delta : ℝ) :
    HasCompactSupport (cover.positiveRoot i delta) := by
  exact positiveValuePatchRoot_compactSupport (cover.intrinsicCutoff_compactSupport hi)

theorem support_positiveRoot_subset {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    {i : ℕ} (hi : i ∈ cover.active) (delta : ℝ) :
    Function.support (cover.positiveRoot i delta) ⊆
      Metric.ball 0 (cover.intrinsicCutoffRadius i) := by
  exact (support_positiveValuePatchRoot_subset _ _ _).trans
    (cover.intrinsicCutoff_support_subset_radius hi)

/-- In the positive alternative, the fine-cover parent summand is one exact global square. -/
theorem positiveRoot_sq {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {D sigma A C : ℝ} {B : ℕ} (cover : FineQuantitativeScaleCover u D sigma A B)
    (hu : NormalizedNonnegativeC6 u) (hcontrol : NonnegativeJetControl u C)
    {i : ℕ} (hi : i ∈ cover.active) {delta : ℝ} (hdelta : 0 < delta)
    (hcenter : delta ≤ intrinsicRescaledPatch u (cover.center i)
      (nonnegativeJetScale u (cover.center i)) 0)
    (hsigma : 2 * sigma ≤ positiveValueCutoffRadius C delta) (z : Fin n → ℝ) :
    cover.positiveRoot i delta z ^ 2 = cover.intrinsicCutoff i z ^ 2 *
      intrinsicRescaledPatch u (cover.center i)
        (nonnegativeJetScale u (cover.center i)) z := by
  have hR : 0 < nonnegativeJetScale u (cover.center i) :=
    (cover.radius_pos i hi).trans_le (cover.radius_comparable i hi).1
  apply intrinsic_positiveValuePatchRoot_sq hu hcontrol (cover.center i) hR hdelta hcenter
  intro w hw
  have hmem := cover.intrinsicCutoff_support_subset_persistenceBall hi hsigma hw
  simpa only [positiveValueCutoffRadius, Metric.mem_closedBall, dist_zero_right] using hmem

/-- A single constant controls every positive fine-cover root in every ambient dimension.  The
only cutoff constant entering the bound is the scale-cover constant `A`; intrinsic rescaling
removes both the parent radius and the fine parameter. -/
theorem exists_positiveRoot_uniform_global_deriv_bound
    (C delta A : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) (hA : 1 ≤ A) :
    ∃ Aroot : ℝ, 0 ≤ Aroot ∧
      ∀ {n : ℕ} {u : (Fin n → ℝ) → ℝ} {D sigma : ℝ} {B : ℕ}
        (cover : FineQuantitativeScaleCover u D sigma A B),
        NormalizedNonnegativeC6 u → NonnegativeJetControl u C →
        ∀ {i : ℕ}, i ∈ cover.active →
          2 * sigma ≤ positiveValueCutoffRadius C delta →
          ∀ z j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j (cover.positiveRoot i delta) z‖ ≤ Aroot := by
  obtain ⟨Aroot, hAroot, hroot⟩ :=
    exists_uniform_intrinsicPositiveValuePatchRoot_global_deriv_bound
      C delta (A ^ 7) hC hdelta (pow_nonneg (zero_le_one.trans hA) 7)
  refine ⟨Aroot, hAroot, ?_⟩
  intro n u D sigma B cover hu hcontrol i hi hsigma z j hj
  have hR : 0 < nonnegativeJetScale u (cover.center i) :=
    (cover.radius_pos i hi).trans_le (cover.radius_comparable i hi).1
  simpa only [positiveRoot] using
    hroot hu hcontrol ((cover.intrinsicCutoff_contDiff i).of_le (by norm_num))
      (cover.center i) hR (cover.intrinsicCutoff_support_subset_closedBall_one hi hsigma)
      (fun w q hq ↦ cover.intrinsicCutoff_uniform_deriv_bound hA hi w q
        (hq.trans (by norm_num))) z j hj

/-- Uniform atom normalization for the positive parent root at its natural intrinsic radius.
This is the exact inequality expected by `EuclideanAtomFamily.scaled_jets`; importantly, its
constant is independent of dimension, the parent index, and the parent scale. -/
theorem exists_positiveRoot_uniform_atom_bound
    (C delta A : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) (hA : 1 ≤ A) :
    ∃ Katom : ℝ, 0 < Katom ∧
      ∀ {n : ℕ} {u : (Fin n → ℝ) → ℝ} {D sigma : ℝ} {B : ℕ}
        (cover : FineQuantitativeScaleCover u D sigma A B),
        NormalizedNonnegativeC6 u → NonnegativeJetControl u C →
        ∀ {i : ℕ}, i ∈ cover.active →
          2 * sigma ≤ positiveValueCutoffRadius C delta →
          ∀ z j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j (cover.positiveRoot i delta) z‖ *
                cover.intrinsicCutoffRadius i ^ j ≤
              Katom * cover.intrinsicCutoffRadius i ^ 2 := by
  obtain ⟨Aroot, hAroot, hroot⟩ :=
    exists_positiveRoot_uniform_global_deriv_bound C delta A hC hdelta hA
  let Aroot' := max 1 Aroot
  have hAroot' : 0 < Aroot' := zero_lt_one.trans_le (le_max_left _ _)
  let Katom := Aroot' * A ^ 2
  have hKatom : 0 < Katom := mul_pos hAroot' (pow_pos (zero_lt_one.trans_le hA) 2)
  refine ⟨Katom, hKatom, ?_⟩
  intro n u D sigma B cover hu hcontrol i hi hsigma z j hj
  let R := nonnegativeJetScale u (cover.center i)
  let r := cover.radius i
  let s := cover.intrinsicCutoffRadius i
  have hr : 0 < r := cover.radius_pos i hi
  have hR : 0 < R := hr.trans_le (cover.radius_comparable i hi).1
  have hs : 0 < s := cover.intrinsicCutoffRadius_pos hi
  have hsOne : s ≤ 1 := by
    calc
      s ≤ 2 * sigma := cover.intrinsicCutoffRadius_le_two_mul hi
      _ ≤ positiveValueCutoffRadius C delta := hsigma
      _ ≤ 1 := positiveValueCutoffRadius_le_one C delta
  have hbase : 1 ≤ A * r / R := by
    rw [le_div_iff₀ hR]
    simpa only [one_mul] using (cover.radius_comparable i hi).2
  have hdouble : A * r / R ≤ A * (2 * r) / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hA)
  have hAs : 1 ≤ A * s := by
    calc
      1 ≤ A * r / R := hbase
      _ ≤ A * (2 * r) / R := hdouble
      _ = A * s := by
        dsimp [s, intrinsicCutoffRadius, r, R]
        ring
  have hAsSq : 1 ≤ A ^ 2 * s ^ 2 := by
    calc
      1 = 1 ^ 2 := by norm_num
      _ ≤ (A * s) ^ 2 := pow_le_pow_left₀ zero_le_one hAs 2
      _ = A ^ 2 * s ^ 2 := mul_pow A s 2
  have hsPow : s ^ j ≤ 1 := by
    simpa only [one_pow] using pow_le_one₀ (n := j) hs.le hsOne
  have hnorm : ‖iteratedFDeriv ℝ j (cover.positiveRoot i delta) z‖ ≤ Aroot' :=
    (hroot cover hu hcontrol hi hsigma z j hj).trans (le_max_right _ _)
  calc
    ‖iteratedFDeriv ℝ j (cover.positiveRoot i delta) z‖ * s ^ j ≤
        Aroot' * 1 := mul_le_mul hnorm hsPow (pow_nonneg hs.le j) hAroot'.le
    _ = Aroot' := mul_one Aroot'
    _ ≤ Aroot' * (A ^ 2 * s ^ 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hAsSq hAroot'.le
    _ = Katom * s ^ 2 := by
      dsimp [Katom]
      ring

/-- An inactive fine-cover cutoff remains identically zero after intrinsic pullback. -/
theorem intrinsicCutoff_eq_zero_of_not_active {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) {i : ℕ}
    (hi : i ∉ cover.active) : cover.intrinsicCutoff i = 0 := by
  funext z
  simp [intrinsicCutoff, cover.cutoff_eq_zero_of_not_active i hi]

/-- Consequently the positive root attached to an inactive cover index is identically zero. -/
theorem positiveRoot_eq_zero_of_not_active {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma A : ℝ} {B : ℕ}
    (cover : FineQuantitativeScaleCover u D sigma A B) {i : ℕ}
    (hi : i ∉ cover.active) (delta : ℝ) : cover.positiveRoot i delta = 0 := by
  funext z
  simp [positiveRoot, intrinsicCutoff_eq_zero_of_not_active cover hi,
    positiveValuePatchRoot]
end FineQuantitativeScaleCover
end OptimalConvergenceRates.QuarticConvergence

end
end
