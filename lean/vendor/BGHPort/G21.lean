import BGHPort.G13Radial
-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G20Main
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import BGHPort.G12
import BGHPort.G13
import BGHPort.G19Early
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

import BGHPort.G21Early
-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterContinuousCancellation
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/FilterContinuousCancellation.lean

  Axial-reflection cancellation for arbitrary continuous sphere functions.
-/



open MvPolynomial Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers
open SpherePolynomialQuadrature

/-- The signed one-step normalized zonal-filter error for a continuous sphere function.
This name is deliberately distinct from the finite-packing copy, so this module remains upstream of
`FinitePacking`. -/
noncomputable def packingContinuousZonalFilterError {n : ℕ}
    (p k : ℕ) (base : sphereSet n) (v : sphereSet n → ℝ) (x : sphereSet n) : ℝ :=
  normalizedFunctionZonalKernelValue p k base v x.1 - v x

/-- A continuous sphere function times a zonal-kernel section is integrable. -/
theorem packingContinuous_integrable_mul_sphereDirichletZonalKernel_section
    {n : ℕ} (hn : 0 < n) (p k : ℕ) (v : sphereSet n → ℝ)
    (hv : Continuous v) (x : Fin n → ℝ) :
    MeasureTheory.Integrable (fun y : sphereSet n ↦ v y *
      MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x))
      (normalizedSphereMeasure n) := by
  letI : CompactSpace (sphereSet n) :=
    isCompact_iff_compactSpace.mp sphereSet_compact
  letI : MeasureTheory.IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n hn
  apply Continuous.integrable_of_hasCompactSupport
  · exact hv.mul (continuous_sphereDirichletZonalKernel_section p k x)
  · exact (isCompact_univ : IsCompact (Set.univ : Set (sphereSet n))).of_isClosed_subset
      (isClosed_tsupport _) (Set.subset_univ _)

/-- Reflection pairing cancels the first-order kernel increment for every continuous sphere
function. -/
theorem packingContinuous_two_mul_integral_kernel_increment_eq_symmetricIncrement
    {n : ℕ} (hn : 0 < n) (p k : ℕ) (v : sphereSet n → ℝ)
    (hv : Continuous v) (x : sphereSet n) :
    2 * (∫ y : sphereSet n, (v y - v x) *
        MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
          ∂normalizedSphereMeasure n) =
      ∫ y : sphereSet n,
        (v y + v (sphereAxialReflection x y) - 2 * v x) *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n := by
  let f : sphereSet n → ℝ := fun y ↦
    (v y - v x) *
      MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
  have hf : MeasureTheory.Integrable f (normalizedSphereMeasure n) := by
    apply packingContinuous_integrable_mul_sphereDirichletZonalKernel_section
      hn p k (fun y ↦ v y - v x)
    exact hv.sub continuous_const
  have hfcomp : MeasureTheory.Integrable
      (fun y ↦ f (sphereAxialReflection x y)) (normalizedSphereMeasure n) := by
    change MeasureTheory.Integrable (f ∘ sphereAxialReflection x)
      (normalizedSphereMeasure n)
    exact ((sphereAxialReflection_measurePreserving x).integrable_comp_emb
      (sphereAxialReflection_measurableEmbedding x)).2 hf
  calc
    2 * (∫ y : sphereSet n, (v y - v x) *
        MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
          ∂normalizedSphereMeasure n) =
        2 * ∫ y : sphereSet n, f y ∂normalizedSphereMeasure n := by rfl
    _ = (∫ y : sphereSet n, f y ∂normalizedSphereMeasure n) +
        ∫ y : sphereSet n, f (sphereAxialReflection x y)
          ∂normalizedSphereMeasure n := by
      rw [integral_comp_sphereAxialReflection]
      ring
    _ = ∫ y : sphereSet n, (f y + f (sphereAxialReflection x y))
          ∂normalizedSphereMeasure n :=
      (MeasureTheory.integral_add hf hfcomp).symm
    _ = ∫ y : sphereSet n,
        (v y + v (sphereAxialReflection x y) - 2 * v x) *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      dsimp [f]
      rw [← sphereAxialReflection_coe x y]
      rw [eval_sphereDirichletZonalKernel_sphereAxialReflection]
      ring

/-- A symmetric second-difference estimate gives the corresponding integrated second-moment
remainder bound. -/
theorem packingContinuous_abs_integral_kernel_increment_le_of_symmetricIncrement
    {n : ℕ} (hn : 0 < n) (p k : ℕ) (A : ℝ)
    (v : sphereSet n → ℝ) (hv : Continuous v) (x : sphereSet n)
    (hsymmetric : ∀ y : sphereSet n,
      |v y + v (sphereAxialReflection x y) - 2 * v x| ≤
        (2 * A) * sphereChordalSq y.1 x.1) :
    |∫ y : sphereSet n, (v y - v x) *
        MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
          ∂normalizedSphereMeasure n| ≤
      A * continuousZonalKernelSecondMoment p k x.1 := by
  have hmajor : MeasureTheory.Integrable (fun y : sphereSet n ↦
      (2 * A) * (sphereChordalSq y.1 x.1 *
        MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)))
      (normalizedSphereMeasure n) :=
    (integrable_sphereChordalSq_mul_sphereDirichletZonalKernel_section
      hn p k x.1).const_mul (2 * A)
  have hsymIntegral :
      |∫ y : sphereSet n,
        (v y + v (sphereAxialReflection x y) - 2 * v x) *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n| ≤
        2 * (A * continuousZonalKernelSecondMoment p k x.1) := by
    calc
      |∫ y : sphereSet n,
        (v y + v (sphereAxialReflection x y) - 2 * v x) *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n| ≤
          ∫ y : sphereSet n, (2 * A) *
            (sphereChordalSq y.1 x.1 *
              MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1))
              ∂normalizedSphereMeasure n := by
        change ‖∫ y : sphereSet n,
          (v y + v (sphereAxialReflection x y) - 2 * v x) *
            MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
              ∂normalizedSphereMeasure n‖ ≤ _
        apply MeasureTheory.norm_integral_le_of_norm_le hmajor
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (eval_sphereDirichletZonalKernel_nonneg p k y.1 x.1)]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (hsymmetric y)
            (eval_sphereDirichletZonalKernel_nonneg p k y.1 x.1)
      _ = 2 * (A * continuousZonalKernelSecondMoment p k x.1) := by
        rw [MeasureTheory.integral_const_mul]
        unfold continuousZonalKernelSecondMoment
        ring
  have hpair :=
    packingContinuous_two_mul_integral_kernel_increment_eq_symmetricIncrement
      hn p k v hv x
  have habs :
      2 * |∫ y : sphereSet n, (v y - v x) *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n| =
        |∫ y : sphereSet n,
          (v y + v (sphereAxialReflection x y) - 2 * v x) *
            MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
              ∂normalizedSphereMeasure n| := by
    calc
      2 * |∫ y : sphereSet n, (v y - v x) *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n| =
          |2 * (∫ y : sphereSet n, (v y - v x) *
            MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
              ∂normalizedSphereMeasure n)| := by
        rw [abs_mul]
        norm_num
      _ = |∫ y : sphereSet n,
          (v y + v (sphereAxialReflection x y) - 2 * v x) *
            MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
              ∂normalizedSphereMeasure n| := congrArg abs hpair
  linarith

/-- The normalized filter error is the normalized integral of increments from the evaluation
point. -/
theorem packingContinuous_filterError_eq_integral_increment
    {n : ℕ} (hn : 0 < n) (p k : ℕ) (base : sphereSet n)
    (v : sphereSet n → ℝ) (hv : Continuous v) (x : sphereSet n)
    (hmass : continuousZonalKernelMass p k x.1 =
      continuousZonalKernelMass p k base.1) :
    packingContinuousZonalFilterError p k base v x =
      (∫ y : sphereSet n, (v y - v x) *
        MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
          ∂normalizedSphereMeasure n) /
        continuousZonalKernelMass p k base.1 := by
  have hZpos : 0 < continuousZonalKernelMass p k base.1 :=
    continuousZonalKernelMass_pos hn p k base.1 base.2
  have hkernel := integrable_sphereDirichletZonalKernel_section hn p k x.1
  have hmul := packingContinuous_integrable_mul_sphereDirichletZonalKernel_section
    hn p k v hv x.1
  have hint : (fun y : sphereSet n ↦ (v y - v x) *
      MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)) =
      (fun y ↦ v y * MvPolynomial.eval y.1
        (sphereDirichletZonalKernel p k x.1) -
        v x * MvPolynomial.eval y.1
          (sphereDirichletZonalKernel p k x.1)) := by
    funext y
    ring
  have horient :
      (∫ y : sphereSet n, v y *
          MvPolynomial.eval x.1 (sphereDirichletZonalKernel p k y.1)
            ∂normalizedSphereMeasure n) =
        ∫ y : sphereSet n, v y *
          MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
            ∂normalizedSphereMeasure n := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    rw [eval_sphereDirichletZonalKernel_comm]
  unfold packingContinuousZonalFilterError normalizedFunctionZonalKernelValue
  rw [horient, hint, MeasureTheory.integral_sub hmul (hkernel.const_mul (v x))]
  rw [MeasureTheory.integral_const_mul,
    show (∫ y : sphereSet n,
      MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
        ∂normalizedSphereMeasure n) =
      continuousZonalKernelMass p k base.1 from hmass]
  field_simp [hZpos.ne']

/-- A symmetric second-difference bound and a normalized second-moment bound give a pointwise
second-order estimate for the continuous zonal filter. -/
theorem packingContinuous_abs_filterError_le_of_symmetricIncrement
    {n : ℕ} (hn : 0 < n) (p k : ℕ) (base : sphereSet n)
    (v : sphereSet n → ℝ) (hv : Continuous v) (x : sphereSet n)
    (A B : ℝ) (hA : 0 ≤ A)
    (hmass : continuousZonalKernelMass p k x.1 =
      continuousZonalKernelMass p k base.1)
    (hsymmetric : ∀ y : sphereSet n,
      |v y + v (sphereAxialReflection x y) - 2 * v x| ≤
        (2 * A) * sphereChordalSq y.1 x.1)
    (hmoment : continuousZonalKernelSecondMoment p k x.1 /
      continuousZonalKernelMass p k base.1 ≤ B) :
    |packingContinuousZonalFilterError p k base v x| ≤ A * B := by
  have hZpos : 0 < continuousZonalKernelMass p k base.1 :=
    continuousZonalKernelMass_pos hn p k base.1 base.2
  rw [packingContinuous_filterError_eq_integral_increment
    hn p k base v hv x hmass]
  rw [abs_div, abs_of_pos hZpos]
  have hinter :=
    packingContinuous_abs_integral_kernel_increment_le_of_symmetricIncrement
      hn p k A v hv x hsymmetric
  calc
    |∫ y : sphereSet n, (v y - v x) *
        MvPolynomial.eval y.1 (sphereDirichletZonalKernel p k x.1)
          ∂normalizedSphereMeasure n| /
        continuousZonalKernelMass p k base.1 ≤
      (A * continuousZonalKernelSecondMoment p k x.1) /
        continuousZonalKernelMass p k base.1 :=
      div_le_div_of_nonneg_right hinter hZpos.le
    _ = A * (continuousZonalKernelSecondMoment p k x.1 /
        continuousZonalKernelMass p k base.1) := by ring
    _ ≤ A * B := mul_le_mul_of_nonneg_left hmoment hA

/-- The fixed-power second-moment estimate yields a uniform `k⁻²` error bound for every
continuous sphere function satisfying an axial symmetric-increment estimate. -/
theorem packingContinuous_exists_fixedPower_filterError_bound
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ (base : sphereSet n) (v : sphereSet n → ℝ), Continuous v →
      ∀ (x : sphereSet n) (A : ℝ), 0 ≤ A →
      (∀ y : sphereSet n,
        |v y + v (sphereAxialReflection x y) - 2 * v x| ≤
          (2 * A) * sphereChordalSq y.1 x.1) →
      |packingContinuousZonalFilterError (n + 3) k base v x| ≤
        A * (C / (k : ℝ) ^ 2) := by
  obtain ⟨C, hC, hmoment⟩ := continuousZonalKernel_fixedPower_secondMoment hn
  refine ⟨C, hC, ?_⟩
  intro k hk base v hv x A hA hsymmetric
  have hmass := continuousZonalKernelMass_eq_on_sphere
    (by omega) (sphereKernelPower n) k x base
  have hmass' : continuousZonalKernelMass (n + 3) k x.1 =
      continuousZonalKernelMass (n + 3) k base.1 := by
    simpa [sphereKernelPower] using hmass
  apply packingContinuous_abs_filterError_le_of_symmetricIncrement
    (by omega) (n + 3) k base v hv x A (C / (k : ℝ) ^ 2) hA
  · exact hmass'
  · exact hsymmetric
  · rw [← hmass']
    simpa [sphereKernelPower] using hmoment k hk x

end QuarticConvergence
end OptimalConvergenceRates
end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterRotation
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/FilterRotation.lean

  Quantitative finite-difference lemmas used to commute the spherical filter
  with rotations.  This module deliberately stays below `FinitePacking` in
  the import graph.
-/






open Finset MeasureTheory MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A global Hessian bound gives a (deliberately non-sharp) first-order
Taylor remainder bound.  The factor `1`, rather than `1 / 2`, is convenient
for the later centered pullback estimate. -/
theorem norm_sub_sub_fderiv_le_of_global_hessian_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {M : ℝ} (hM : 0 ≤ M) (hF : ContDiff ℝ 2 F)
    (hessian : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M)
    (x y : E) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have hDFdiff (u v : E) :
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ M * ‖v - u‖ := by
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ ((hF.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)).differentiableAt)
      (fun z _ ↦ hessian z) (Set.mem_univ u) (Set.mem_univ v)
  let H : E → G := fun z ↦ F z - fderiv ℝ F x z
  have hHdiff : Differentiable ℝ H := by
    exact (hF.differentiable (by norm_num)).sub (fderiv ℝ F x).differentiable
  have hHderiv (z : E) :
      fderiv ℝ H z = fderiv ℝ F z - fderiv ℝ F x := by
    have hH : H = F - (fderiv ℝ F x : E → G) := by
      funext w
      rfl
    rw [hH]
    exact (((hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt).sub
      (fderiv ℝ F x).hasFDerivAt).fderiv
  have hHbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ H z‖ ≤ (M * ‖y - x‖) := by
    intro z hz
    rw [hHderiv]
    exact (hDFdiff x z).trans <| by
      gcongr
      exact norm_sub_le_of_mem_segment hz
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hHdiff.differentiableAt) hHbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  dsimp [H] at hmean
  calc
    ‖F y - F x - fderiv ℝ F x (y - x)‖ =
        ‖(F y - fderiv ℝ F x y) - (F x - fderiv ℝ F x x)‖ := by
          congr 1
          rw [map_sub]
          abel
    _ ≤ (M * ‖y - x‖) * ‖y - x‖ := hmean
    _ = M * ‖y - x‖ ^ 2 := by ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterRotationBounds
section
/- Quantitative centered-pullback bounds used by the spherical filter. -/


open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A globally Lipschitz derivative gives a coarse first-order Taylor
remainder bound. -/
theorem norm_sub_sub_fderiv_le_of_global_fderiv_lipschitz
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {M : ℝ} (hM : 0 ≤ M) (hF : ContDiff ℝ 1 F)
    (hDFLip : ∀ u v, ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ M * ‖v - u‖)
    (x y : E) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  let H : E → G := fun z ↦ F z - fderiv ℝ F x z
  have hHdiff : Differentiable ℝ H :=
    (hF.differentiable (by norm_num)).sub (fderiv ℝ F x).differentiable
  have hHderiv (z : E) :
      fderiv ℝ H z = fderiv ℝ F z - fderiv ℝ F x := by
    have hH : H = F - (fderiv ℝ F x : E → G) := by
      funext w
      rfl
    rw [hH]
    exact (((hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt).sub
      (fderiv ℝ F x).hasFDerivAt).fderiv
  have hHbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ H z‖ ≤ M * ‖y - x‖ := by
    intro z hz
    rw [hHderiv]
    exact (hDFLip x z).trans <| by
      gcongr
      exact norm_sub_le_of_mem_segment hz
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hHdiff.differentiableAt) hHbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  dsimp [H] at hmean
  calc
    ‖F y - F x - fderiv ℝ F x (y - x)‖ =
        ‖(F y - fderiv ℝ F x y) - (F x - fderiv ℝ F x x)‖ := by
          congr 1
          rw [map_sub]
          abel
    _ ≤ (M * ‖y - x‖) * ‖y - x‖ := hmean
    _ = M * ‖y - x‖ ^ 2 := by ring

-- Bounds on both argument maps remain explicit for symmetry with the value-map hypotheses.
set_option linter.unusedVariables false in
/-- A centered pair of inverse-like pullbacks gains two powers of the
displacement. The maps `L,R` act on arguments and `P,Q` on values. -/
theorem norm_centered_transformed_pair_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {M B delta : ℝ}
    (hM : 0 ≤ M) (hB : 1 ≤ B) (hdelta : 0 ≤ delta)
    (hF : ContDiff ℝ 1 F)
    (hFzero : ∀ z, ‖F z‖ ≤ M)
    (hFone : ∀ z, ‖fderiv ℝ F z‖ ≤ M)
    (hFderiv_lipschitz : ∀ u v, ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ M * ‖v - u‖)
    (L R : E →L[ℝ] E) (P Q : G →L[ℝ] G)
    (hL : ‖L‖ ≤ B) (hR : ‖R‖ ≤ B)
    (hP : ‖P‖ ≤ B) (hQ : ‖Q‖ ≤ B)
    (hLd : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ B * delta)
    (hRd : ‖R - ContinuousLinearMap.id ℝ E‖ ≤ B * delta)
    (hPd : ‖P - ContinuousLinearMap.id ℝ G‖ ≤ B * delta)
    (hQd : ‖Q - ContinuousLinearMap.id ℝ G‖ ≤ B * delta)
    (hLcenter :
      ‖L + R - 2 • ContinuousLinearMap.id ℝ E‖ ≤ B ^ 2 * delta ^ 2)
    (hPcenter :
      ‖P + Q - 2 • ContinuousLinearMap.id ℝ G‖ ≤ B ^ 2 * delta ^ 2)
    (z : E) (hz : ‖z‖ ≤ 1) :
    ‖P (F (L z)) + Q (F (R z)) - 2 • F z‖ ≤
      6 * B ^ 3 * M * delta ^ 2 := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hLd0 : 0 ≤ B * delta := mul_nonneg hB0 hdelta
  have hpointL : ‖L z - z‖ ≤ B * delta := by
    calc
      ‖L z - z‖ = ‖(L - ContinuousLinearMap.id ℝ E) z‖ := by simp
      _ ≤ ‖L - ContinuousLinearMap.id ℝ E‖ * ‖z‖ :=
        (L - ContinuousLinearMap.id ℝ E).le_opNorm z
      _ ≤ (B * delta) * 1 := by gcongr
      _ = B * delta := mul_one _
  have hpointR : ‖R z - z‖ ≤ B * delta := by
    calc
      ‖R z - z‖ = ‖(R - ContinuousLinearMap.id ℝ E) z‖ := by simp
      _ ≤ ‖R - ContinuousLinearMap.id ℝ E‖ * ‖z‖ :=
        (R - ContinuousLinearMap.id ℝ E).le_opNorm z
      _ ≤ (B * delta) * 1 := by gcongr
      _ = B * delta := mul_one _
  let remL : G := F (L z) - F z - fderiv ℝ F z (L z - z)
  let remR : G := F (R z) - F z - fderiv ℝ F z (R z - z)
  have hremL : ‖remL‖ ≤ M * (B * delta) ^ 2 := by
    exact
      (norm_sub_sub_fderiv_le_of_global_fderiv_lipschitz
        hM hF hFderiv_lipschitz z (L z)).trans <| by
        gcongr
  have hremR : ‖remR‖ ≤ M * (B * delta) ^ 2 := by
    exact
      (norm_sub_sub_fderiv_le_of_global_fderiv_lipschitz
        hM hF hFderiv_lipschitz z (R z)).trans <| by
        gcongr
  have hexpand :
      P (F (L z)) + Q (F (R z)) - 2 • F z =
        P remL + Q remR +
          (P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z) +
          fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z) +
          (P - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((L - ContinuousLinearMap.id ℝ E) z)) +
          (Q - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((R - ContinuousLinearMap.id ℝ E) z)) := by
    have hFL : F (L z) = remL + F z + fderiv ℝ F z (L z - z) := by
      dsimp [remL]
      abel
    have hFR : F (R z) = remR + F z + fderiv ℝ F z (R z - z) := by
      dsimp [remR]
      abel
    rw [hFL, hFR]
    simp only [map_add, map_sub, add_apply,
      sub_apply, FunLike.coe_smul,
      ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, map_nsmul]
    abel
  have hterm (T : G →L[ℝ] G) (u : G) {a b : ℝ}
      (hT : ‖T‖ ≤ a) (hu : ‖u‖ ≤ b) (ha : 0 ≤ a) :
      ‖T u‖ ≤ a * b := by
    exact (T.le_opNorm u).trans (mul_le_mul hT hu (norm_nonneg u) ha)
  rw [hexpand]
  have hsum :
      ‖P remL + Q remR +
          (P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z) +
          fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z) +
          (P - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((L - ContinuousLinearMap.id ℝ E) z)) +
          (Q - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((R - ContinuousLinearMap.id ℝ E) z))‖ ≤
        ‖P remL‖ + ‖Q remR‖ +
          ‖(P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z)‖ +
          ‖fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z)‖ +
          ‖(P - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((L - ContinuousLinearMap.id ℝ E) z))‖ +
          ‖(Q - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((R - ContinuousLinearMap.id ℝ E) z))‖ := by
    have h12 : ‖P remL + Q remR‖ ≤ ‖P remL‖ + ‖Q remR‖ :=
      norm_add_le _ _
    have h123 :
        ‖P remL + Q remR +
          (P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z)‖ ≤
        ‖P remL‖ + ‖Q remR‖ +
          ‖(P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z)‖ :=
      (norm_add_le _ _).trans (by gcongr)
    have h1234 :
        ‖P remL + Q remR +
            (P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z) +
          fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z)‖ ≤
        ‖P remL‖ + ‖Q remR‖ +
            ‖(P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z)‖ +
          ‖fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z)‖ :=
      (norm_add_le _ _).trans (by gcongr)
    have h12345 :
        ‖P remL + Q remR +
              (P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z) +
            fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z) +
          (P - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((L - ContinuousLinearMap.id ℝ E) z))‖ ≤
        ‖P remL‖ + ‖Q remR‖ +
              ‖(P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z)‖ +
            ‖fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z)‖ +
          ‖(P - ContinuousLinearMap.id ℝ G)
            (fderiv ℝ F z ((L - ContinuousLinearMap.id ℝ E) z))‖ :=
      (norm_add_le _ _).trans (by gcongr)
    exact (norm_add_le _ _).trans (by gcongr)
  apply hsum.trans
  have hBsq : B ^ 2 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
  have hremCommon : B * (M * (B * delta) ^ 2) ≤
      B ^ 3 * M * delta ^ 2 := le_of_eq (by ring)
  have hcenterCommon : (B ^ 2 * delta ^ 2) * M ≤
      B ^ 3 * M * delta ^ 2 := by
    calc
      _ = B ^ 2 * M * delta ^ 2 := by ring_nf
      _ ≤ _ := by gcongr
  have hcrossCommon : (B * delta) * (M * (B * delta)) ≤
      B ^ 3 * M * delta ^ 2 := by
    calc
      _ = B ^ 2 * M * delta ^ 2 := by ring_nf
      _ ≤ _ := by gcongr
  have h1 : ‖P remL‖ ≤ B ^ 3 * M * delta ^ 2 :=
    (hterm P remL hP hremL hB0).trans hremCommon
  have h2 : ‖Q remR‖ ≤ B ^ 3 * M * delta ^ 2 :=
    (hterm Q remR hQ hremR hB0).trans hremCommon
  have h3 : ‖(P + Q - 2 • ContinuousLinearMap.id ℝ G) (F z)‖ ≤
      B ^ 3 * M * delta ^ 2 :=
    (hterm _ _ hPcenter (hFzero z) (by positivity)).trans hcenterCommon
  have h4 :
      ‖fderiv ℝ F z ((L + R - 2 • ContinuousLinearMap.id ℝ E) z)‖ ≤
        B ^ 3 * M * delta ^ 2 := by
    have hcenterZ :
        ‖(L + R - 2 • ContinuousLinearMap.id ℝ E) z‖ ≤
          B ^ 2 * delta ^ 2 := by
      calc
        _ ≤ ‖L + R - 2 • ContinuousLinearMap.id ℝ E‖ * ‖z‖ :=
          (L + R - 2 • ContinuousLinearMap.id ℝ E).le_opNorm z
        _ ≤ (B ^ 2 * delta ^ 2) * 1 := by gcongr
        _ = _ := mul_one _
    calc
      _ ≤ ‖fderiv ℝ F z‖ *
          ‖(L + R - 2 • ContinuousLinearMap.id ℝ E) z‖ :=
        (fderiv ℝ F z).le_opNorm _
      _ ≤ M * (B ^ 2 * delta ^ 2) :=
        mul_le_mul (hFone z) hcenterZ (norm_nonneg _) hM
      _ ≤ _ := by
        calc
          _ = (B ^ 2 * delta ^ 2) * M := by ring_nf
          _ ≤ _ := hcenterCommon
  have h5 : ‖(P - ContinuousLinearMap.id ℝ G)
        (fderiv ℝ F z ((L - ContinuousLinearMap.id ℝ E) z))‖ ≤
      B ^ 3 * M * delta ^ 2 := by
    have harg : ‖(L - ContinuousLinearMap.id ℝ E) z‖ ≤ B * delta := by
      simpa using hpointL
    apply (hterm _ _ hPd ?_ hLd0).trans hcrossCommon
    exact ((fderiv ℝ F z).le_opNorm _).trans <| by
      exact mul_le_mul (hFone z) harg (norm_nonneg _) hM
  have h6 : ‖(Q - ContinuousLinearMap.id ℝ G)
        (fderiv ℝ F z ((R - ContinuousLinearMap.id ℝ E) z))‖ ≤
      B ^ 3 * M * delta ^ 2 := by
    have harg : ‖(R - ContinuousLinearMap.id ℝ E) z‖ ≤ B * delta := by
      simpa using hpointR
    apply (hterm _ _ hQd ?_ hLd0).trans hcrossCommon
    exact ((fderiv ℝ F z).le_opNorm _).trans
      (mul_le_mul (hFone z) harg (norm_nonneg _) hM)
  linarith

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterRotationAction
section
/- Pullback actions on iterated derivative tensors. -/


noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Pullback of a homogeneous iterated derivative by a continuous linear map,
bundled as a continuous linear map in the derivative tensor. -/
noncomputable def iteratedDerivativePullbackAction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : E →L[ℝ] E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ L)

@[simp] theorem iteratedDerivativePullbackAction_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : E →L[ℝ] E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ) :
    iteratedDerivativePullbackAction j L A =
      A.compContinuousLinearMap (fun _ ↦ L) := rfl

theorem norm_iteratedDerivativePullbackAction_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : E →L[ℝ] E) :
    ‖iteratedDerivativePullbackAction j L‖ ≤ ‖L‖ ^ j := by
  simpa [iteratedDerivativePullbackAction] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
      (G := ℝ) (fun _ : Fin j ↦ L))

@[simp] theorem iteratedDerivativePullbackAction_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    iteratedDerivativePullbackAction j (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ) := by
  ext A m
  simp [iteratedDerivativePullbackAction]

theorem iteratedDerivativePullbackAction_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L R : E →L[ℝ] E) :
    (iteratedDerivativePullbackAction j L).comp
        (iteratedDerivativePullbackAction j R) =
      iteratedDerivativePullbackAction j (R.comp L) := by
  ext A m
  simp [iteratedDerivativePullbackAction]

/-- For derivative orders at most two, the induced tensor pullback is
Lipschitz in the underlying linear map with a dimension-free coarse factor. -/
theorem norm_iteratedDerivativePullbackAction_sub_id_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (hj : j ≤ 2) (L : E →L[ℝ] E) {C d : ℝ}
    (hC : 1 ≤ C) (hL : ‖L‖ ≤ C)
    (hLd : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ d) :
    ‖iteratedDerivativePullbackAction j L -
        ContinuousLinearMap.id ℝ
          (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ)‖ ≤
      2 * C * d := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hd : 0 ≤ d := (norm_nonneg _).trans hLd
  interval_cases j
  · have hzero :
        iteratedDerivativePullbackAction 0 L =
          ContinuousLinearMap.id ℝ
            (ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) ℝ) := by
      ext A m
      simp only [iteratedDerivativePullbackAction,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.coe_id',
        id_eq]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [hzero]
    calc
      _ = 0 := by
        rw [sub_self]
        exact @norm_zero
          (ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) ℝ) inferInstance
      _ ≤ _ := mul_nonneg (mul_nonneg (by norm_num) hC0) hd
  · have heq :
        iteratedDerivativePullbackAction 1 L -
            ContinuousLinearMap.id ℝ
              (ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) ℝ) =
          ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin 1 ↦ L - ContinuousLinearMap.id ℝ E) := by
      ext A m
      simp only [iteratedDerivativePullbackAction, FunLike.coe_sub,
        ContinuousLinearMap.coe_id', Pi.sub_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply, id_eq,
        sub_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have h := (A.map_update_sub m 0 (L (m 0)) (m 0)).symm
      convert h using 1
      · congr 1
        · congr 1
          funext i
          fin_cases i
          simp
        · congr 1
          funext i
          fin_cases i
          simp
      · congr 1
        funext i
        fin_cases i
        simp
    rw [heq]
    have hnorm :
        ‖(ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 ↦ L - ContinuousLinearMap.id ℝ E) :
            ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) ℝ →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) ℝ)‖ ≤
          ‖L - ContinuousLinearMap.id ℝ E‖ := by
      calc
        _ ≤ ∏ _ : Fin 1, ‖L - ContinuousLinearMap.id ℝ E‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
            (G := ℝ) (fun _ : Fin 1 ↦ L - ContinuousLinearMap.id ℝ E)
        _ = _ := by simp
    exact hnorm.trans (hLd.trans (by nlinarith [mul_nonneg hC0 hd]))
  · let S₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL
          ![L - ContinuousLinearMap.id ℝ E, L]
    let S₁ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL
          ![ContinuousLinearMap.id ℝ E, L - ContinuousLinearMap.id ℝ E]
    have heq :
        iteratedDerivativePullbackAction 2 L -
            ContinuousLinearMap.id ℝ
              (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ) = S₀ + S₁ := by
      ext A m
      simp only [iteratedDerivativePullbackAction, FunLike.coe_sub,
        ContinuousLinearMap.coe_id', Pi.sub_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply, id_eq,
        sub_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, add_apply,
        add_apply, S₀, S₁]
      let lm : Fin 2 → E := fun i => L (m i)
      let mid : Fin 2 → E := Function.update lm 0 (m 0)
      have hll : Function.update lm 0 (L (m 0)) = lm := by
        funext i
        fin_cases i <;> simp [lm]
      have hmm : Function.update m 1 (m 1) = m := by
        funext i
        fin_cases i <;> simp
      have hmid : Function.update m 1 (L (m 1)) = mid := by
        funext i
        fin_cases i <;> simp [lm, mid]
      have h0 : A lm - A mid =
          A (Function.update lm 0 (L (m 0) - m 0)) := by
        rw [A.map_update_sub, hll]
      have h1 : A mid - A m =
          A (Function.update m 1 (L (m 1) - m 1)) := by
        rw [A.map_update_sub, hmid, hmm]
      calc
        A lm - A m = (A lm - A mid) + (A mid - A m) := by abel
        _ = A (Function.update lm 0 (L (m 0) - m 0)) +
            A (Function.update m 1 (L (m 1) - m 1)) := by rw [h0, h1]
        _ = (A fun i => (![L - ContinuousLinearMap.id ℝ E, L] i) (m i)) +
            A (fun i => (![ContinuousLinearMap.id ℝ E,
              L - ContinuousLinearMap.id ℝ E] i) (m i)) := by
          congr 1
          · congr 1
            funext i
            fin_cases i <;> simp [lm]
          · congr 1
            funext i
            fin_cases i <;> simp
    rw [heq]
    have hS0 : ‖S₀‖ ≤ ‖L - ContinuousLinearMap.id ℝ E‖ * ‖L‖ := by
      dsimp [S₀]
      simpa using
        (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
          (G := ℝ) ![L - ContinuousLinearMap.id ℝ E, L])
    have hS1 : ‖S₁‖ ≤ ‖L - ContinuousLinearMap.id ℝ E‖ := by
      dsimp [S₁]
      calc
        _ ≤ ∏ i : Fin 2,
            ‖![ContinuousLinearMap.id ℝ E,
              L - ContinuousLinearMap.id ℝ E] i‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
            (G := ℝ) ![ContinuousLinearMap.id ℝ E,
              L - ContinuousLinearMap.id ℝ E]
        _ ≤ 1 * ‖L - ContinuousLinearMap.id ℝ E‖ := by
          rw [Fin.prod_univ_two]
          change ‖ContinuousLinearMap.id ℝ E‖ *
            ‖L - ContinuousLinearMap.id ℝ E‖ ≤
              1 * ‖L - ContinuousLinearMap.id ℝ E‖
          exact mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
            (norm_nonneg _)
        _ = _ := one_mul _
    calc
      ‖S₀ + S₁‖ ≤ ‖S₀‖ + ‖S₁‖ := norm_add_le S₀ S₁
      _ ≤ ‖L - ContinuousLinearMap.id ℝ E‖ * ‖L‖ +
          ‖L - ContinuousLinearMap.id ℝ E‖ := add_le_add hS0 hS1
      _ ≤ d * C + d := by gcongr
      _ ≤ 2 * C * d := by nlinarith [mul_nonneg hC0 hd]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterLinearGeometry
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/FilterLinearGeometry.lean

  Elementary operator identities for a map and its inverse, used in the centered
  rotation estimate for the spherical filter.
-/


noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- If `Q R = I`, the centered sum `Q + R - 2I` factors as a product of the two
first-order displacements. -/
theorem clm_add_inverse_sub_two_id_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q R : E →L[ℝ] E)
    (hQR : Q.comp R = ContinuousLinearMap.id ℝ E) :
    Q + R - 2 • ContinuousLinearMap.id ℝ E =
      (Q - ContinuousLinearMap.id ℝ E).comp
        (ContinuousLinearMap.id ℝ E - R) := by
  ext x
  have hQRx : Q (R x) = x := by
    have := DFunLike.congr_fun hQR x
    simpa using this
  simp [hQRx]
  abel

/-- Consequently, first-order displacement bounds for inverse maps automatically give a
quadratic bound for their centered sum. -/
theorem norm_clm_add_inverse_sub_two_id_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q R : E →L[ℝ] E)
    (hQR : Q.comp R = ContinuousLinearMap.id ℝ E)
    {dQ dR : ℝ}
    (hQ : ‖Q - ContinuousLinearMap.id ℝ E‖ ≤ dQ)
    (hR : ‖R - ContinuousLinearMap.id ℝ E‖ ≤ dR) :
    ‖Q + R - 2 • ContinuousLinearMap.id ℝ E‖ ≤ dQ * dR := by
  rw [clm_add_inverse_sub_two_id_factor Q R hQR]
  calc
    _ ≤ ‖Q - ContinuousLinearMap.id ℝ E‖ *
        ‖ContinuousLinearMap.id ℝ E - R‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖Q - ContinuousLinearMap.id ℝ E‖ *
        ‖R - ContinuousLinearMap.id ℝ E‖ := by
      have hnormR : ‖ContinuousLinearMap.id ℝ E - R‖ =
          ‖R - ContinuousLinearMap.id ℝ E‖ := norm_sub_rev _ _
      rw [hnormR]
    _ ≤ dQ * dR := mul_le_mul hQ hR (norm_nonneg _)
      ((norm_nonneg _).trans hQ)

/-- If `R Q = I`, the displacement of `R` is the negative of `R` composed with the
displacement of `Q`. -/
theorem inverse_sub_id_eq_neg_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q R : E →L[ℝ] E)
    (hRQ : R.comp Q = ContinuousLinearMap.id ℝ E) :
    R - ContinuousLinearMap.id ℝ E =
      -(R.comp (Q - ContinuousLinearMap.id ℝ E)) := by
  ext x
  have hRQx : R (Q x) = x := by
    have := DFunLike.congr_fun hRQ x
    simpa using this
  simp [hRQx]

/-- A bounded inverse inherits a first-order displacement bound from the original map. -/
theorem norm_inverse_sub_id_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q R : E →L[ℝ] E)
    (hRQ : R.comp Q = ContinuousLinearMap.id ℝ E)
    {B d : ℝ} (hR : ‖R‖ ≤ B)
    (hQ : ‖Q - ContinuousLinearMap.id ℝ E‖ ≤ d)
    (hB : 0 ≤ B) :
    ‖R - ContinuousLinearMap.id ℝ E‖ ≤ B * d := by
  rw [inverse_sub_id_eq_neg_comp Q R hRQ, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hR hQ (norm_nonneg _) hB)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterRotationGeometry
section
/- Quantitative geometry for products of two axial reflections. -/



open Finset Set
open scoped RealInnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The repository's axial reflection, transported to the ambient coordinate norm. -/
noncomputable def sphereAxialReflectionCoordinateEquiv {n : ℕ}
    (x : sphereSet n) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (((EuclideanSpace.equiv (Fin n) ℝ).symm.trans
      (sphereAxialReflectionLinearIsometry x).toContinuousLinearEquiv).trans
    (EuclideanSpace.equiv (Fin n) ℝ))

/-- The continuous-linear-map version used in derivative pullbacks. -/
noncomputable def sphereAxialReflectionCoordinateCLM {n : ℕ}
    (x : sphereSet n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (sphereAxialReflectionCoordinateEquiv x).toContinuousLinearMap

@[simp] theorem sphereAxialReflectionCoordinateEquiv_apply {n : ℕ}
    (x : sphereSet n) (y : Fin n → ℝ) :
    sphereAxialReflectionCoordinateEquiv x y =
      sphereAxialReflectionRaw x.1 y := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).symm.injective
  change sphereAxialReflectionLinearIsometry x
      ((EuclideanSpace.equiv (Fin n) ℝ).symm y) =
    (EuclideanSpace.equiv (Fin n) ℝ).symm
      (sphereAxialReflectionRaw x.1 y)
  rw [sphereAxialReflectionLinearIsometry_apply]
  congr 1

@[simp] theorem sphereAxialReflectionCoordinateCLM_apply {n : ℕ}
    (x : sphereSet n) (y : Fin n → ℝ) :
    sphereAxialReflectionCoordinateCLM x y =
      sphereAxialReflectionRaw x.1 y :=
  sphereAxialReflectionCoordinateEquiv_apply x y

/-- The raw reflection formula is involutive on the entire ambient space. -/
theorem sphereAxialReflectionRaw_involutive {n : ℕ}
    (x : sphereSet n) :
    Function.Involutive (sphereAxialReflectionRaw x.1) := by
  intro y
  funext i
  change 2 *
      (∑ j, sphereAxialReflectionRaw x.1 y j * x.1 j) * x.1 i -
        sphereAxialReflectionRaw x.1 y i = y i
  rw [sum_sphereAxialReflectionRaw_mul_axis x.2 y]
  unfold sphereAxialReflectionRaw
  ring

@[simp] theorem sphereAxialReflectionCoordinateCLM_comp_self {n : ℕ}
    (x : sphereSet n) :
    (sphereAxialReflectionCoordinateCLM x).comp
        (sphereAxialReflectionCoordinateCLM x) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext y
  simp only [ContinuousLinearMap.comp_apply,
    sphereAxialReflectionCoordinateCLM_apply,
    ContinuousLinearMap.id_apply]
  exact congrFun (sphereAxialReflectionRaw_involutive x y) _

/-- Reflections through nearby unit axes are close in Euclidean operator norm. -/
theorem norm_reflection_sub_reflection_apply_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x u : E) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    ‖(ℝ ∙ a).reflection u - (ℝ ∙ x).reflection u‖ ≤
      4 * ‖a - x‖ * ‖u‖ := by
  have hexpand :
      (ℝ ∙ a).reflection u - (ℝ ∙ x).reflection u =
        (2 : ℝ) • ((inner ℝ a u) • (a - x) +
          (inner ℝ (a - x) u) • x) := by
    rw [Submodule.reflection_singleton_apply,
      Submodule.reflection_singleton_apply, ha, hx]
    norm_num
    rw [inner_sub_left]
    module
  rw [hexpand, norm_smul]
  have hiau : ‖inner ℝ a u‖ ≤ ‖u‖ := by
    simpa [ha] using (norm_inner_le_norm (𝕜 := ℝ) a u)
  have hidx : ‖inner ℝ (a - x) u‖ ≤ ‖a - x‖ * ‖u‖ :=
    norm_inner_le_norm (𝕜 := ℝ) (a - x) u
  calc
    ‖(2 : ℝ)‖ * ‖(inner ℝ a u) • (a - x) +
        (inner ℝ (a - x) u) • x‖ ≤
      2 * (‖(inner ℝ a u) • (a - x)‖ +
        ‖(inner ℝ (a - x) u) • x‖) := by
          rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          gcongr
          exact norm_add_le _ _
    _ = 2 * (‖inner ℝ a u‖ * ‖a - x‖ +
        ‖inner ℝ (a - x) u‖ * ‖x‖) := by
          rw [norm_smul, norm_smul]
    _ ≤ 2 * (‖u‖ * ‖a - x‖ +
        (‖a - x‖ * ‖u‖) * 1) := by
          gcongr
          exact hx.le
    _ = 4 * ‖a - x‖ * ‖u‖ := by ring

/-- The Euclidean distance between two algebraic sphere points is the square
root of their chordal square. -/
theorem norm_sphereSetEuclideanCoordinates_sub_eq_sqrt_chordalSq
    {n : ℕ} (a x : sphereSet n) :
    ‖(sphereSetEuclideanCoordinates a).1 -
        (sphereSetEuclideanCoordinates x).1‖ =
      Real.sqrt (sphereChordalSq a.1 x.1) := by
  have hsq := sphereChordalSq_euclideanSphereCoordinates_eq_dist_sq
    (sphereSetEuclideanCoordinates a) (sphereSetEuclideanCoordinates x)
  change sphereChordalSq a.1 x.1 =
      dist (sphereSetEuclideanCoordinates a)
        (sphereSetEuclideanCoordinates x) ^ 2 at hsq
  calc
    _ = dist (sphereSetEuclideanCoordinates a)
        (sphereSetEuclideanCoordinates x) := by
      rw [Subtype.dist_eq, dist_eq_norm]
    _ = Real.sqrt (sphereChordalSq a.1 x.1) := by
      rw [hsq, Real.sqrt_sq (dist_nonneg)]

/-- If an axial reflection sends `x` to `y` and its axis has nonnegative
inner product with `x`, then the axis is no farther from `x` than `y` is. -/
theorem sphereChordalSq_axis_le_of_reflection_eq
    {n : ℕ} (a x y : sphereSet n)
    (hs : 0 ≤ ∑ i, x.1 i * a.1 i)
    (hmap : sphereAxialReflection a x = y) :
    sphereChordalSq a.1 x.1 ≤ sphereChordalSq y.1 x.1 := by
  let s : ℝ := ∑ i, x.1 i * a.1 i
  have has : ∑ i, a.1 i * x.1 i = s := by
    unfold s
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsle : s ≤ 1 := by
    have hdot := (sphereDot_mem_Icc a.2 x.2).2
    rw [has] at hdot
    exact hdot
  have hyx : ∑ i, y.1 i * x.1 i = 2 * s ^ 2 - 1 := by
    calc
      _ = ∑ i, (2 * s * a.1 i - x.1 i) * x.1 i := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := congrFun (congrArg Subtype.val hmap) i
        change 2 * s * a.1 i - x.1 i = y.1 i at hi
        rw [← hi]
      _ = ∑ i, (2 * s * (a.1 i * x.1 i) - x.1 i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 2 * s * (∑ i, a.1 i * x.1 i) -
          ∑ i, x.1 i ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * s ^ 2 - 1 := by
        rw [has]
        have hxnorm : ∑ i, x.1 i ^ 2 = 1 := by
          simpa [sphereSet, sphereQuadratic, pow_two] using x.2
        rw [hxnorm]
        ring
  rw [sphereChordalSq_eq_two_mul_one_sub_dot a.2 x.2,
    sphereChordalSq_eq_two_mul_one_sub_dot y.2 x.2, has, hyx]
  have hfac : 0 ≤ (1 - s) * (1 + 2 * s) :=
    mul_nonneg (sub_nonneg.mpr hsle) (by dsimp [s] at hs ⊢; linarith)
  nlinarith

/-- In dimension at least two the reflecting axis may be chosen on the
`x`-hemisphere, and hence quantitatively close to `x`. -/
theorem exists_sphereAxialReflection_eq_axis_chordalSq_le
    {n : ℕ} (hn : 2 ≤ n) (x y : sphereSet n) :
    ∃ a : sphereSet n,
      sphereAxialReflection a x = y ∧
        sphereChordalSq a.1 x.1 ≤ sphereChordalSq y.1 x.1 := by
  obtain ⟨a, hmap⟩ := exists_sphereAxialReflection_eq hn x y
  let s : ℝ := ∑ i, x.1 i * a.1 i
  by_cases hs : 0 ≤ s
  · exact ⟨a, hmap,
      sphereChordalSq_axis_le_of_reflection_eq a x y hs hmap⟩
  · let aneg : sphereSet n := ⟨-a.1, by
      simpa [sphereSet, sphereQuadratic, pow_two] using a.2⟩
    have hrefl : sphereAxialReflection aneg x = sphereAxialReflection a x := by
      apply Subtype.ext
      funext i
      change 2 * (∑ j, x.1 j * (-a.1 j)) * (-a.1 i) - x.1 i =
        2 * (∑ j, x.1 j * a.1 j) * a.1 i - x.1 i
      have hsum : (∑ j, x.1 j * (-a.1 j)) = -s := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp
      rw [hsum]
      unfold s
      ring
    have hmapneg : sphereAxialReflection aneg x = y := hrefl.trans hmap
    have hsneg : 0 ≤ ∑ i, x.1 i * aneg.1 i := by
      change 0 ≤ ∑ i, x.1 i * (-a.1 i)
      rw [show (∑ i, x.1 i * (-a.1 i)) = -s by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp]
      exact neg_nonneg.mpr (le_of_not_ge hs)
    exact ⟨aneg, hmapneg,
      sphereChordalSq_axis_le_of_reflection_eq aneg x y hsneg hmapneg⟩

/-- Distortion caused only by transporting between the Euclidean `L²` model
and the repository's product norm on coordinate functions. -/
noncomputable def sphereCoordinateNormDistortion (n : ℕ) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap‖

theorem sphereCoordinateNormDistortion_nonneg (n : ℕ) :
    0 ≤ sphereCoordinateNormDistortion n := by
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Every coordinate axial reflection has a norm bound depending only on the
ambient dimension, not on its axis. -/
theorem norm_sphereAxialReflectionCoordinateCLM_le {n : ℕ}
    (a : sphereSet n) :
    ‖sphereAxialReflectionCoordinateCLM a‖ ≤
      sphereCoordinateNormDistortion n := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (sphereCoordinateNormDistortion_nonneg n)
  intro y
  let u : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm y
  change ‖(EuclideanSpace.equiv (Fin n) ℝ)
      (sphereAxialReflectionLinearIsometry a u)‖ ≤
    sphereCoordinateNormDistortion n * ‖y‖
  calc
    _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
        ‖sphereAxialReflectionLinearIsometry a u‖ :=
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.le_opNorm _
    _ = ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
        ‖u‖ := by rw [(sphereAxialReflectionLinearIsometry a).norm_map]
    _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
        (‖(EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap‖ *
          ‖y‖) := by
      gcongr
      exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.le_opNorm y
    _ = sphereCoordinateNormDistortion n * ‖y‖ := by
      unfold sphereCoordinateNormDistortion
      ring

/-- Coordinate axial reflections are Lipschitz in the axis, with all norm
conversion isolated in `sphereCoordinateNormDistortion`. -/
theorem norm_sphereAxialReflectionCoordinateCLM_sub_le {n : ℕ}
    (a x : sphereSet n) :
    ‖sphereAxialReflectionCoordinateCLM a -
        sphereAxialReflectionCoordinateCLM x‖ ≤
      4 * sphereCoordinateNormDistortion n *
        Real.sqrt (sphereChordalSq a.1 x.1) := by
  have hC : 0 ≤ 4 * sphereCoordinateNormDistortion n *
      Real.sqrt (sphereChordalSq a.1 x.1) := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (sphereCoordinateNormDistortion_nonneg n))
      (Real.sqrt_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro y
  let u : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm y
  have ha : ‖(sphereSetEuclideanCoordinates a).1‖ = 1 := by
    simp
  have hx : ‖(sphereSetEuclideanCoordinates x).1‖ = 1 := by
    simp
  change ‖(EuclideanSpace.equiv (Fin n) ℝ)
      (sphereAxialReflectionLinearIsometry a u) -
    (EuclideanSpace.equiv (Fin n) ℝ)
      (sphereAxialReflectionLinearIsometry x u)‖ ≤ _
  rw [← map_sub]
  calc
    _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
        ‖sphereAxialReflectionLinearIsometry a u -
          sphereAxialReflectionLinearIsometry x u‖ :=
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.le_opNorm _
    _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
        (4 * ‖(sphereSetEuclideanCoordinates a).1 -
            (sphereSetEuclideanCoordinates x).1‖ * ‖u‖) := by
      gcongr
      change ‖(ℝ ∙ (sphereSetEuclideanCoordinates a).1).reflection u -
          (ℝ ∙ (sphereSetEuclideanCoordinates x).1).reflection u‖ ≤ _
      exact norm_reflection_sub_reflection_apply_le _ _ _ ha hx
    _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap‖ *
        (4 * ‖(sphereSetEuclideanCoordinates a).1 -
            (sphereSetEuclideanCoordinates x).1‖ *
          (‖(EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap‖ *
            ‖y‖)) := by
      gcongr
      exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.le_opNorm y
    _ = (4 * sphereCoordinateNormDistortion n *
          Real.sqrt (sphereChordalSq a.1 x.1)) * ‖y‖ := by
      rw [norm_sphereSetEuclideanCoordinates_sub_eq_sqrt_chordalSq]
      unfold sphereCoordinateNormDistortion
      ring
@[simp] theorem sphereAxialReflectionCoordinateCLM_self {n : ℕ}
    (x : sphereSet n) :
    sphereAxialReflectionCoordinateCLM x x.1 = x.1 := by
  rw [sphereAxialReflectionCoordinateCLM_apply]
  funext i
  change 2 * (∑ j, x.1 j * x.1 j) * x.1 i - x.1 i = x.1 i
  have hx : ∑ j, x.1 j * x.1 j = 1 := by
    simpa [sphereSet, sphereQuadratic, pow_two] using x.2
  rw [hx]
  ring

/-- The forward product of axial reflections, sending `x` to any point reached
by the reflection with axis `a`. -/
noncomputable def sphereForwardRotationCLM {n : ℕ}
    (a x : sphereSet n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (sphereAxialReflectionCoordinateCLM a).comp
    (sphereAxialReflectionCoordinateCLM x)

/-- The inverse product, with the reflection order reversed. -/
noncomputable def sphereReverseRotationCLM {n : ℕ}
    (a x : sphereSet n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (sphereAxialReflectionCoordinateCLM x).comp
    (sphereAxialReflectionCoordinateCLM a)

@[simp] theorem sphereForwardRotationCLM_apply_axis {n : ℕ}
    (a x : sphereSet n) :
    sphereForwardRotationCLM a x x.1 =
      (sphereAxialReflection a x).1 := by
  rw [sphereForwardRotationCLM, ContinuousLinearMap.comp_apply,
    sphereAxialReflectionCoordinateCLM_self,
    sphereAxialReflectionCoordinateCLM_apply]
  rfl

@[simp] theorem sphereReverseRotationCLM_apply_axis {n : ℕ}
    (a x : sphereSet n) :
    sphereReverseRotationCLM a x x.1 =
      (sphereAxialReflection x (sphereAxialReflection a x)).1 := by
  simp [sphereReverseRotationCLM, sphereAxialReflection_coe]

@[simp] theorem sphereForwardRotationCLM_comp_reverse {n : ℕ}
    (a x : sphereSet n) :
    (sphereForwardRotationCLM a x).comp (sphereReverseRotationCLM a x) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext z
  simp only [sphereForwardRotationCLM, sphereReverseRotationCLM,
    ContinuousLinearMap.comp_apply]
  rw [show sphereAxialReflectionCoordinateCLM x
      (sphereAxialReflectionCoordinateCLM x
        (sphereAxialReflectionCoordinateCLM a z)) =
      sphereAxialReflectionCoordinateCLM a z by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun
        (sphereAxialReflectionCoordinateCLM_comp_self x)
        (sphereAxialReflectionCoordinateCLM a z)]
  exact congrFun (by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun
        (sphereAxialReflectionCoordinateCLM_comp_self a) z) _

@[simp] theorem sphereReverseRotationCLM_comp_forward {n : ℕ}
    (a x : sphereSet n) :
    (sphereReverseRotationCLM a x).comp (sphereForwardRotationCLM a x) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext z
  simp only [sphereForwardRotationCLM, sphereReverseRotationCLM,
    ContinuousLinearMap.comp_apply]
  rw [show sphereAxialReflectionCoordinateCLM a
      (sphereAxialReflectionCoordinateCLM a
        (sphereAxialReflectionCoordinateCLM x z)) =
      sphereAxialReflectionCoordinateCLM x z by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun
        (sphereAxialReflectionCoordinateCLM_comp_self a)
        (sphereAxialReflectionCoordinateCLM x z)]
  exact congrFun (by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun
        (sphereAxialReflectionCoordinateCLM_comp_self x) z) _

/-- A reflecting axis can be chosen so that the corresponding coordinate
reflection differs from the base reflection by first order in chordal distance. -/
theorem exists_axis_reflectionCLM_sub_le {n : ℕ} (hn : 2 ≤ n)
    (x y : sphereSet n) :
    ∃ a : sphereSet n,
      sphereAxialReflection a x = y ∧
      ‖sphereAxialReflectionCoordinateCLM a -
          sphereAxialReflectionCoordinateCLM x‖ ≤
        4 * sphereCoordinateNormDistortion n *
          Real.sqrt (sphereChordalSq y.1 x.1) := by
  obtain ⟨a, hmap, haxis⟩ :=
    exists_sphereAxialReflection_eq_axis_chordalSq_le hn x y
  refine ⟨a, hmap, (norm_sphereAxialReflectionCoordinateCLM_sub_le a x).trans ?_⟩
  have hsqrt : Real.sqrt (sphereChordalSq a.1 x.1) ≤
      Real.sqrt (sphereChordalSq y.1 x.1) := Real.sqrt_le_sqrt haxis
  exact mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg (by norm_num) (sphereCoordinateNormDistortion_nonneg n))
/-- The forward two-reflection product has a dimension-only norm bound. -/
theorem norm_sphereForwardRotationCLM_le {n : ℕ} (a x : sphereSet n) :
    ‖sphereForwardRotationCLM a x‖ ≤ sphereCoordinateNormDistortion n ^ 2 := by
  calc
    _ ≤ ‖sphereAxialReflectionCoordinateCLM a‖ *
        ‖sphereAxialReflectionCoordinateCLM x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ sphereCoordinateNormDistortion n * sphereCoordinateNormDistortion n :=
      mul_le_mul (norm_sphereAxialReflectionCoordinateCLM_le a)
        (norm_sphereAxialReflectionCoordinateCLM_le x) (norm_nonneg _)
        (sphereCoordinateNormDistortion_nonneg n)
    _ = _ := by ring

/-- The reverse two-reflection product has the same dimension-only norm bound. -/
theorem norm_sphereReverseRotationCLM_le {n : ℕ} (a x : sphereSet n) :
    ‖sphereReverseRotationCLM a x‖ ≤ sphereCoordinateNormDistortion n ^ 2 := by
  calc
    _ ≤ ‖sphereAxialReflectionCoordinateCLM x‖ *
        ‖sphereAxialReflectionCoordinateCLM a‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ sphereCoordinateNormDistortion n * sphereCoordinateNormDistortion n :=
      mul_le_mul (norm_sphereAxialReflectionCoordinateCLM_le x)
        (norm_sphereAxialReflectionCoordinateCLM_le a) (norm_nonneg _)
        (sphereCoordinateNormDistortion_nonneg n)
    _ = _ := by ring

/-- The forward displacement factors through the difference of its two
reflection axes. -/
theorem sphereForwardRotationCLM_sub_id_factor {n : ℕ}
    (a x : sphereSet n) :
    sphereForwardRotationCLM a x - ContinuousLinearMap.id ℝ (Fin n → ℝ) =
      (sphereAxialReflectionCoordinateCLM a -
        sphereAxialReflectionCoordinateCLM x).comp
          (sphereAxialReflectionCoordinateCLM x) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sphereForwardRotationCLM, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply]
  have hxx : sphereAxialReflectionCoordinateCLM x
      (sphereAxialReflectionCoordinateCLM x z) = z := by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun
        (sphereAxialReflectionCoordinateCLM_comp_self x) z
  rw [hxx]

/-- The reverse displacement has the symmetric factorization. -/
theorem sphereReverseRotationCLM_sub_id_factor {n : ℕ}
    (a x : sphereSet n) :
    sphereReverseRotationCLM a x - ContinuousLinearMap.id ℝ (Fin n → ℝ) =
      (sphereAxialReflectionCoordinateCLM x -
        sphereAxialReflectionCoordinateCLM a).comp
          (sphereAxialReflectionCoordinateCLM a) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sphereReverseRotationCLM, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply]
  have haa : sphereAxialReflectionCoordinateCLM a
      (sphereAxialReflectionCoordinateCLM a z) = z := by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun
        (sphereAxialReflectionCoordinateCLM_comp_self a) z
  rw [haa]

/-- Quantitative first-order displacement of the forward product. -/
theorem norm_sphereForwardRotationCLM_sub_id_le {n : ℕ}
    (a x : sphereSet n) :
    ‖sphereForwardRotationCLM a x -
        ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
      4 * sphereCoordinateNormDistortion n ^ 2 *
        Real.sqrt (sphereChordalSq a.1 x.1) := by
  rw [sphereForwardRotationCLM_sub_id_factor]
  calc
    _ ≤ ‖sphereAxialReflectionCoordinateCLM a -
          sphereAxialReflectionCoordinateCLM x‖ *
        ‖sphereAxialReflectionCoordinateCLM x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (4 * sphereCoordinateNormDistortion n *
          Real.sqrt (sphereChordalSq a.1 x.1)) *
        sphereCoordinateNormDistortion n :=
      mul_le_mul (norm_sphereAxialReflectionCoordinateCLM_sub_le a x)
        (norm_sphereAxialReflectionCoordinateCLM_le x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num)
          (sphereCoordinateNormDistortion_nonneg n)) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Quantitative first-order displacement of the reverse product. -/
theorem norm_sphereReverseRotationCLM_sub_id_le {n : ℕ}
    (a x : sphereSet n) :
    ‖sphereReverseRotationCLM a x -
        ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
      4 * sphereCoordinateNormDistortion n ^ 2 *
        Real.sqrt (sphereChordalSq a.1 x.1) := by
  rw [sphereReverseRotationCLM_sub_id_factor]
  calc
    _ ≤ ‖sphereAxialReflectionCoordinateCLM x -
          sphereAxialReflectionCoordinateCLM a‖ *
        ‖sphereAxialReflectionCoordinateCLM a‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖sphereAxialReflectionCoordinateCLM a -
          sphereAxialReflectionCoordinateCLM x‖ *
        ‖sphereAxialReflectionCoordinateCLM a‖ := by
      rw [norm_sub_rev]
    _ ≤ (4 * sphereCoordinateNormDistortion n *
          Real.sqrt (sphereChordalSq a.1 x.1)) *
        sphereCoordinateNormDistortion n :=
      mul_le_mul (norm_sphereAxialReflectionCoordinateCLM_sub_le a x)
        (norm_sphereAxialReflectionCoordinateCLM_le a) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num)
          (sphereCoordinateNormDistortion_nonneg n)) (Real.sqrt_nonneg _))
    _ = _ := by ring
/-- Complete quantitative package for the inverse pair of two-reflection maps
used to compare the filter error at `x`, `y`, and the axial reflection of `y`. -/
theorem exists_sphereRotationPair_bounds {n : ℕ} (hn : 2 ≤ n)
    (x y : sphereSet n) :
    ∃ a : sphereSet n,
      sphereAxialReflection a x = y ∧
      ‖sphereForwardRotationCLM a x‖ ≤ sphereCoordinateNormDistortion n ^ 2 ∧
      ‖sphereReverseRotationCLM a x‖ ≤ sphereCoordinateNormDistortion n ^ 2 ∧
      ‖sphereForwardRotationCLM a x -
          ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        (4 * sphereCoordinateNormDistortion n ^ 2) *
          Real.sqrt (sphereChordalSq y.1 x.1) ∧
      ‖sphereReverseRotationCLM a x -
          ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        (4 * sphereCoordinateNormDistortion n ^ 2) *
          Real.sqrt (sphereChordalSq y.1 x.1) ∧
      ‖sphereForwardRotationCLM a x + sphereReverseRotationCLM a x -
          2 • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        ((4 * sphereCoordinateNormDistortion n ^ 2) *
          Real.sqrt (sphereChordalSq y.1 x.1)) ^ 2 := by
  obtain ⟨a, hmap, haxis⟩ :=
    exists_sphereAxialReflection_eq_axis_chordalSq_le hn x y
  have hsqrt : Real.sqrt (sphereChordalSq a.1 x.1) ≤
      Real.sqrt (sphereChordalSq y.1 x.1) := Real.sqrt_le_sqrt haxis
  have hcoef : 0 ≤ 4 * sphereCoordinateNormDistortion n ^ 2 := by
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hforward :
      ‖sphereForwardRotationCLM a x -
          ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        (4 * sphereCoordinateNormDistortion n ^ 2) *
          Real.sqrt (sphereChordalSq y.1 x.1) :=
    (norm_sphereForwardRotationCLM_sub_id_le a x).trans
      (mul_le_mul_of_nonneg_left hsqrt hcoef)
  have hreverse :
      ‖sphereReverseRotationCLM a x -
          ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        (4 * sphereCoordinateNormDistortion n ^ 2) *
          Real.sqrt (sphereChordalSq y.1 x.1) :=
    (norm_sphereReverseRotationCLM_sub_id_le a x).trans
      (mul_le_mul_of_nonneg_left hsqrt hcoef)
  refine ⟨a, hmap, norm_sphereForwardRotationCLM_le a x,
    norm_sphereReverseRotationCLM_le a x, hforward, hreverse, ?_⟩
  have hcenter := norm_clm_add_inverse_sub_two_id_le
    (sphereForwardRotationCLM a x) (sphereReverseRotationCLM a x)
    (sphereForwardRotationCLM_comp_reverse a x) hforward hreverse
  simpa only [pow_two] using hcenter
end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterRotationJets
section
/-
  Quantitative C2 jets of the centered inverse-rotation pullback.
-/



open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers
/-- The centered pair of pullbacks by the two inverse products of axial
reflections. -/
def centeredLinearPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (L R : E →L[ℝ] E) : E → ℝ := (v ∘ L) + (v ∘ R) + ((-2 : ℝ) • v)

/-- Iterated derivatives of a centered linear pullback are obtained by the
corresponding pullback actions on derivative tensors. -/
theorem iteratedFDeriv_centeredLinearPullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {v : E → ℝ} (hv : ContDiff ℝ j v)
    (L R : E →L[ℝ] E) (z : E) :
    iteratedFDeriv ℝ j (centeredLinearPullback v L R) z =
      iteratedDerivativePullbackAction j L (iteratedFDeriv ℝ j v (L z)) +
        iteratedDerivativePullbackAction j R (iteratedFDeriv ℝ j v (R z)) -
          (2 : ℝ) • iteratedFDeriv ℝ j v z := by
  have hL : iteratedFDeriv ℝ j (v ∘ L) z =
      (iteratedFDeriv ℝ j v (L z)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hv z le_rfl
  have hR : iteratedFDeriv ℝ j (v ∘ R) z =
      (iteratedFDeriv ℝ j v (R z)).compContinuousLinearMap (fun _ ↦ R) :=
    R.iteratedFDeriv_comp_right hv z le_rfl
  have hvL : ContDiffAt ℝ j (v ∘ L) z := (hv.comp L.contDiff).contDiffAt
  have hvR : ContDiffAt ℝ j (v ∘ R) z := (hv.comp R.contDiff).contDiffAt
  have hvz : ContDiffAt ℝ j v z := hv.contDiffAt
  have hvLR : ContDiffAt ℝ j ((v ∘ L) + (v ∘ R)) z := by
    change ContDiffAt ℝ j (fun w ↦ (v ∘ L) w + (v ∘ R) w) z
    exact hvL.add hvR
  have hneg : ContDiffAt ℝ j ((-2 : ℝ) • v) z := by
    exact (hv.const_smul (-(2 : ℝ))).contDiffAt
  unfold centeredLinearPullback
  rw [iteratedFDeriv_add_apply hvLR hneg,
    iteratedFDeriv_add_apply hvL hvR,
    iteratedFDeriv_const_smul_apply hvz, hL, hR]
  simp [iteratedDerivativePullbackAction_apply, sub_eq_add_neg]

/-- The derivative of `D^j v` is globally Lipschitz when `D^(j+2) v` is
uniformly bounded.  Currying the derivative tensors is isometric. -/
theorem fderiv_iteratedFDeriv_lipschitz
    {n j : ℕ} {v : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hv : ContDiff ℝ (j + 2) v)
    (hjet : ∀ z, ‖iteratedFDeriv ℝ (j + 2) v z‖ ≤ M)
    (x y : Fin n → ℝ) :
    ‖fderiv ℝ (iteratedFDeriv ℝ j v) y -
        fderiv ℝ (iteratedFDeriv ℝ j v) x‖ ≤ M * ‖y - x‖ := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ (j + 1) v) :=
    hv.differentiable_iteratedFDeriv (by
      exact_mod_cast Nat.lt_succ_self (j + 1))
  have hbase :
      ‖iteratedFDeriv ℝ (j + 1) v y -
          iteratedFDeriv ℝ (j + 1) v x‖ ≤ M * ‖y - x‖ := by
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff.differentiableAt)
      (fun z _ ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        simpa [Nat.add_assoc] using hjet z)
      (Set.mem_univ x) (Set.mem_univ y)
  rw [fderiv_iteratedFDeriv]
  let curry := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (j + 1) ↦ (Fin n → ℝ)) ℝ
  change ‖curry (iteratedFDeriv ℝ (j + 1) v y) -
      curry (iteratedFDeriv ℝ (j + 1) v x)‖ ≤ _
  rw [← curry.map_sub, curry.norm_map]
  exact hbase

/-- A coarse dimension-only constant dominating all spatial and tensor
pullback norms used through derivative order two. -/
noncomputable def sphereRotationJetConstant (n : ℕ) : ℝ :=
  8 * (max 1 (sphereCoordinateNormDistortion n ^ 2)) ^ 2

theorem sphereRotationJetConstant_one_le (n : ℕ) :
    1 ≤ sphereRotationJetConstant n := by
  have hmax : 1 ≤ max 1 (sphereCoordinateNormDistortion n ^ 2) := le_max_left _ _
  dsimp [sphereRotationJetConstant]
  nlinarith [sq_nonneg (max 1 (sphereCoordinateNormDistortion n ^ 2) - 1)]

/-- For orders at most two, a tensor pullback by a map of norm at most `C`
has norm at most the coarse bound `8*C^2`. -/
theorem norm_iteratedDerivativePullbackAction_le_eight_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (hj : j ≤ 2) (L : E →L[ℝ] E) {C : ℝ}
    (hC : 1 ≤ C) (hL : ‖L‖ ≤ C) :
    ‖iteratedDerivativePullbackAction j L‖ ≤ 8 * C ^ 2 := by
  have hraw := norm_iteratedDerivativePullbackAction_le j L
  interval_cases j
  · calc
      _ ≤ ‖L‖ ^ 0 := hraw
      _ = 1 := by simp
      _ ≤ 8 * C ^ 2 := by nlinarith [sq_nonneg C]
  · calc
      _ ≤ ‖L‖ ^ 1 := hraw
      _ = ‖L‖ := by simp
      _ ≤ C := hL
      _ ≤ 8 * C ^ 2 := by nlinarith [sq_nonneg C]
  · calc
      _ ≤ ‖L‖ ^ 2 := hraw
      _ ≤ C ^ 2 := by gcongr
      _ ≤ 8 * C ^ 2 := by nlinarith [sq_nonneg C]

/-- The centered inverse-rotation pullback has all ambient jets through order
two bounded by `M` times chordal distance squared.  The constant depends only
on the ambient dimension and is uniform in the two sphere points. -/
theorem exists_centeredRotationPullback_c2_jet_bound
    {n : ℕ} (hn : 2 ≤ n) (v : (Fin n → ℝ) → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hv : ContDiff ℝ 4 v)
    (hjet : ∀ j, j ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ j v z‖ ≤ M)
    (x y : sphereSet n) :
    ∃ a : sphereSet n,
      sphereAxialReflection a x = y ∧
      ContDiff ℝ 2 (centeredLinearPullback v
        (sphereForwardRotationCLM a x) (sphereReverseRotationCLM a x)) ∧
      ∀ j, j ≤ 2 → ∀ z, ‖z‖ ≤ 1 →
        ‖iteratedFDeriv ℝ j (centeredLinearPullback v
          (sphereForwardRotationCLM a x) (sphereReverseRotationCLM a x)) z‖ ≤
          6 * sphereRotationJetConstant n ^ 3 * M *
            sphereChordalSq y.1 x.1 := by
  let D := sphereCoordinateNormDistortion n
  let S := max 1 (D ^ 2)
  let B := sphereRotationJetConstant n
  let delta := Real.sqrt (sphereChordalSq y.1 x.1)
  have hD0 : 0 ≤ D := by
    exact sphereCoordinateNormDistortion_nonneg n
  have hS1 : 1 ≤ S := by
    exact le_max_left _ _
  have hS0 : 0 ≤ S := zero_le_one.trans hS1
  have hDsqS : D ^ 2 ≤ S := by
    exact le_max_right _ _
  have hSS : S ≤ S ^ 2 := by
    nlinarith [sq_nonneg (S - 1)]
  have hBdef : B = 8 * S ^ 2 := by
    rfl
  have hB1 : 1 ≤ B := by
    simpa [B] using sphereRotationJetConstant_one_le n
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hDsqB : D ^ 2 ≤ B := by
    calc
      D ^ 2 ≤ S := hDsqS
      _ ≤ S ^ 2 := hSS
      _ ≤ 8 * S ^ 2 := by nlinarith [sq_nonneg S]
      _ = B := hBdef.symm
  have hfourDsqB : 4 * D ^ 2 ≤ B := by
    calc
      4 * D ^ 2 ≤ 4 * S := by nlinarith
      _ ≤ 8 * S ^ 2 := by nlinarith [sq_nonneg S]
      _ = B := hBdef.symm
  have hdelta : 0 ≤ delta := Real.sqrt_nonneg _
  have hdeltasq : delta ^ 2 = sphereChordalSq y.1 x.1 := by
    dsimp [delta]
    exact Real.sq_sqrt (sphereChordalSq_nonneg y.1 x.1)
  obtain ⟨a, hmap, hLnormRaw, hRnormRaw, hLdiffRaw, hRdiffRaw,
      hLcenterRaw⟩ := exists_sphereRotationPair_bounds hn x y
  let L := sphereForwardRotationCLM a x
  let R := sphereReverseRotationCLM a x
  have hLnorm0 : ‖L‖ ≤ D ^ 2 := by
    simpa [L, D] using hLnormRaw
  have hRnorm0 : ‖R‖ ≤ D ^ 2 := by
    simpa [R, D] using hRnormRaw
  have hLnorm : ‖L‖ ≤ B := hLnorm0.trans hDsqB
  have hRnorm : ‖R‖ ≤ B := hRnorm0.trans hDsqB
  have hLdiff0 :
      ‖L - ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        (4 * D ^ 2) * delta := by
    simpa [L, D, delta] using hLdiffRaw
  have hRdiff0 :
      ‖R - ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        (4 * D ^ 2) * delta := by
    simpa [R, D, delta] using hRdiffRaw
  have hLdiff :
      ‖L - ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤ B * delta :=
    hLdiff0.trans (mul_le_mul_of_nonneg_right hfourDsqB hdelta)
  have hRdiff :
      ‖R - ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤ B * delta :=
    hRdiff0.trans (mul_le_mul_of_nonneg_right hfourDsqB hdelta)
  have hLcenter :
      ‖L + R - 2 • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        B ^ 2 * delta ^ 2 := by
    apply (show ‖L + R - 2 • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
        ((4 * D ^ 2) * delta) ^ 2 by
      simpa [L, R, D, delta] using hLcenterRaw).trans
    calc
      ((4 * D ^ 2) * delta) ^ 2 ≤ (B * delta) ^ 2 := by
        gcongr
      _ = B ^ 2 * delta ^ 2 := by ring
  have hg : ContDiff ℝ 2 (centeredLinearPullback v L R) := by
    have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
    unfold centeredLinearPullback
    change ContDiff ℝ 2 (fun z ↦ v (L z) + v (R z) + (-2 : ℝ) • v z)
    exact ((hv2.comp L.contDiff).add (hv2.comp R.contDiff)).add
      (hv2.const_smul (-2))
  refine ⟨a, hmap, ?_, ?_⟩
  · simpa [L, R] using hg
  · intro j hj z hz
    have hj4 : j ≤ 4 := by omega
    have hvj : ContDiff ℝ j v := hv.of_le (by exact_mod_cast hj4)
    have hF : ContDiff ℝ 1 (iteratedFDeriv ℝ j v) :=
      hv.iteratedFDeriv_right (m := 1) (i := j) (by
        exact_mod_cast (show 1 + j ≤ 4 by omega))
    have hFzero : ∀ w, ‖iteratedFDeriv ℝ j v w‖ ≤ M :=
      hjet j hj4
    have hFone : ∀ w, ‖fderiv ℝ (iteratedFDeriv ℝ j v) w‖ ≤ M := by
      intro w
      rw [norm_fderiv_iteratedFDeriv]
      exact hjet (j + 1) (by omega) w
    have hvj2 : ContDiff ℝ (j + 2) v :=
      hv.of_le (by exact_mod_cast (show j + 2 ≤ 4 by omega))
    have hFlip : ∀ u w,
        ‖fderiv ℝ (iteratedFDeriv ℝ j v) w -
          fderiv ℝ (iteratedFDeriv ℝ j v) u‖ ≤ M * ‖w - u‖ := by
      intro u w
      exact fderiv_iteratedFDeriv_lipschitz hvj2
        (fun q ↦ hjet (j + 2) (by omega) q) u w
    let P := iteratedDerivativePullbackAction j L
    let Q := iteratedDerivativePullbackAction j R
    have hPnorm : ‖P‖ ≤ B := by
      calc
        _ ≤ 8 * S ^ 2 := norm_iteratedDerivativePullbackAction_le_eight_sq
          hj L hS1 (hLnorm0.trans hDsqS)
        _ = B := hBdef.symm
    have hQnorm : ‖Q‖ ≤ B := by
      calc
        _ ≤ 8 * S ^ 2 := norm_iteratedDerivativePullbackAction_le_eight_sq
          hj R hS1 (hRnorm0.trans hDsqS)
        _ = B := hBdef.symm
    have hactionDiff :
        2 * S * ((4 * D ^ 2) * delta) ≤ B * delta := by
      calc
        2 * S * ((4 * D ^ 2) * delta) = (8 * S * D ^ 2) * delta := by ring
        _ ≤ (8 * S * S) * delta := by gcongr
        _ = B * delta := by rw [hBdef]; ring
    have hPdiff :
        ‖P - ContinuousLinearMap.id ℝ
          (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin n → ℝ)) ℝ)‖ ≤
          B * delta := by
      apply (norm_iteratedDerivativePullbackAction_sub_id_le hj L hS1
        (hLnorm0.trans hDsqS) hLdiff0).trans
      exact hactionDiff
    have hQdiff :
        ‖Q - ContinuousLinearMap.id ℝ
          (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin n → ℝ)) ℝ)‖ ≤
          B * delta := by
      apply (norm_iteratedDerivativePullbackAction_sub_id_le hj R hS1
        (hRnorm0.trans hDsqS) hRdiff0).trans
      exact hactionDiff
    have hPQ : P.comp Q = ContinuousLinearMap.id ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin n → ℝ)) ℝ) := by
      dsimp [P, Q]
      rw [iteratedDerivativePullbackAction_comp,
        show R.comp L = ContinuousLinearMap.id ℝ (Fin n → ℝ) by
          simp [R, L],
        iteratedDerivativePullbackAction_id]
    have hPcenter :
        ‖P + Q - 2 • ContinuousLinearMap.id ℝ
          (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin n → ℝ)) ℝ)‖ ≤
          B ^ 2 * delta ^ 2 := by
      have h := norm_clm_add_inverse_sub_two_id_le P Q hPQ hPdiff hQdiff
      calc
        _ ≤ (B * delta) * (B * delta) := h
        _ = B ^ 2 * delta ^ 2 := by ring
    have hbound := norm_centered_transformed_pair_le hM hB1 hdelta
      hF hFzero hFone hFlip L R P Q hLnorm hRnorm hPnorm hQnorm
      hLdiff hRdiff hPdiff hQdiff hLcenter hPcenter z hz
    rw [iteratedFDeriv_centeredLinearPullback hvj]
    change ‖P (iteratedFDeriv ℝ j v (L z)) +
      Q (iteratedFDeriv ℝ j v (R z)) -
        (2 : ℝ) • iteratedFDeriv ℝ j v z‖ ≤ _
    have hboundFinal := hbound.trans_eq (by rw [hdeltasq])
    simpa only [two_nsmul, two_smul] using hboundFinal

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FilterSphereTaylor
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/FilterSphereTaylor.lean

  Ambient Taylor control of an axial second difference on the sphere.
-/


open Finset Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- Every point of the algebraic unit sphere has product norm at most one. -/
theorem norm_coe_sphereSet_le_one {n : ℕ} (x : sphereSet n) :
    ‖x.1‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hxsum : ∑ j, x.1 j ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic, pow_two] using x.2
  have hxi : x.1 i ^ 2 ≤ 1 := by
    rw [← hxsum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.1 j))
      (Finset.mem_univ i)
  constructor <;> nlinarith [sq_nonneg (x.1 i - 1), sq_nonneg (x.1 i + 1)]

/-- Product distance between sphere points is bounded by the square root of
their chordal square. -/
theorem norm_sub_le_sqrt_sphereChordalSq {n : ℕ} (y x : sphereSet n) :
    ‖y.1 - x.1‖ ≤ Real.sqrt (sphereChordalSq y.1 x.1) := by
  rw [← dist_eq_norm]
  apply dist_le_of_sphereChordalSq_le_sq (Real.sqrt_nonneg _)
  exact (Real.sq_sqrt (sphereChordalSq_nonneg y.1 x.1)).ge

/-- Squaring the preceding product-distance estimate removes the square root. -/
theorem norm_sub_sq_le_sphereChordalSq {n : ℕ} (y x : sphereSet n) :
    ‖y.1 - x.1‖ ^ 2 ≤ sphereChordalSq y.1 x.1 := by
  have h := pow_le_pow_left₀ (norm_nonneg (y.1 - x.1))
    (norm_sub_le_sqrt_sphereChordalSq y x) 2
  simpa [Real.sq_sqrt (sphereChordalSq_nonneg y.1 x.1)] using h

/-- The two reflected displacement vectors fail to cancel by exactly the
radial chordal-square term. -/
theorem sphereAxialReflection_displacements_add {n : ℕ} (x y : sphereSet n) :
    (y.1 - x.1) + ((sphereAxialReflection x y).1 - x.1) =
      (-sphereChordalSq y.1 x.1) • x.1 := by
  funext i
  rw [sphereAxialReflection_coe]
  unfold sphereAxialReflectionRaw
  rw [sphereChordalSq_eq_two_mul_one_sub_dot y.2 x.2]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A Hessian bound on the closed unit ball gives a Taylor remainder bound
between any two points of that ball. -/
theorem norm_sub_sub_fderiv_le_of_unitBall_hessian_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {M : ℝ} (hM : 0 ≤ M) (hF : ContDiff ℝ 2 F)
    (hessian : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  let s : Set E := Metric.closedBall 0 1
  have hmem (z : E) (hz : ‖z‖ ≤ 1) : z ∈ s := by
    simpa [s, Metric.mem_closedBall, dist_eq_norm] using hz
  have hDFdiff (u v : E) (hu : u ∈ s) (hv : v ∈ s) :
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ M * ‖v - u‖ := by
    have hbound : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M := by
      intro z hz
      apply hessian z
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hz
    exact (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ ((hF.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)).differentiableAt)
      hbound hu hv
  let H : E → G := fun z ↦ F z - fderiv ℝ F x z
  have hHdiff : Differentiable ℝ H := by
    exact (hF.differentiable (by norm_num)).sub (fderiv ℝ F x).differentiable
  have hHderiv (z : E) :
      fderiv ℝ H z = fderiv ℝ F z - fderiv ℝ F x := by
    have hH : H = F - (fderiv ℝ F x : E → G) := by
      funext w
      rfl
    rw [hH]
    exact (((hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt).sub
      (fderiv ℝ F x).hasFDerivAt).fderiv
  have hHbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ H z‖ ≤ M * ‖y - x‖ := by
    intro z hz
    rw [hHderiv]
    have hzball : z ∈ s :=
      (convex_closedBall (0 : E) 1).segment_subset (hmem x hx) (hmem y hy) hz
    exact (hDFdiff x z (hmem x hx) hzball).trans <| by
      gcongr
      exact norm_sub_le_of_mem_segment hz
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (s := segment ℝ x y) (x := x) (y := y) (C := M * ‖y - x‖)
    (fun z _ ↦ hHdiff.differentiableAt) hHbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  dsimp [H] at hmean
  calc
    ‖F y - F x - fderiv ℝ F x (y - x)‖ =
        ‖(F y - fderiv ℝ F x y) - (F x - fderiv ℝ F x x)‖ := by
          congr 1
          rw [map_sub]
          abel
    _ ≤ (M * ‖y - x‖) * ‖y - x‖ := hmean
    _ = M * ‖y - x‖ ^ 2 := by ring

/-- Unit-ball first- and second-derivative bounds control the axial symmetric
second difference of an ambient function by chordal distance squared. The
coarse factor four is dimension-free for the repository's product norm. -/
theorem abs_ambient_sphereAxial_secondDifference_le
    {n : ℕ} {F : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hF : ContDiff ℝ 2 F)
    (hFone : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ F z‖ ≤ M)
    (hFtwo : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M)
    (x y : sphereSet n) :
    |F y.1 + F (sphereAxialReflection x y).1 - 2 * F x.1| ≤
      4 * M * sphereChordalSq y.1 x.1 := by
  let yr := (sphereAxialReflection x y).1
  let remY := F y.1 - F x.1 - fderiv ℝ F x.1 (y.1 - x.1)
  let remR := F yr - F x.1 - fderiv ℝ F x.1 (yr - x.1)
  have hremY : ‖remY‖ ≤ M * sphereChordalSq y.1 x.1 := by
    apply (norm_sub_sub_fderiv_le_of_unitBall_hessian_bound
      hM hF hFtwo (norm_coe_sphereSet_le_one x)
        (norm_coe_sphereSet_le_one y)).trans
    exact mul_le_mul_of_nonneg_left (norm_sub_sq_le_sphereChordalSq y x) hM
  have hreflectChord :
      sphereChordalSq yr x.1 = sphereChordalSq y.1 x.1 := by
    exact sphereChordalSq_sphereAxialReflection x y
  have hyrMem : yr ∈ sphereSet n := (sphereAxialReflection x y).2
  have hremR : ‖remR‖ ≤ M * sphereChordalSq y.1 x.1 := by
    apply (norm_sub_sub_fderiv_le_of_unitBall_hessian_bound
      hM hF hFtwo (norm_coe_sphereSet_le_one x)
        (norm_coe_sphereSet_le_one ⟨yr, hyrMem⟩)).trans
    have hsq := norm_sub_sq_le_sphereChordalSq ⟨yr, hyrMem⟩ x
    rw [hreflectChord] at hsq
    exact mul_le_mul_of_nonneg_left hsq hM
  have hlinear :
      ‖fderiv ℝ F x.1 ((y.1 - x.1) + (yr - x.1))‖ ≤
        M * sphereChordalSq y.1 x.1 := by
    calc
      _ ≤ ‖fderiv ℝ F x.1‖ * ‖(y.1 - x.1) + (yr - x.1)‖ :=
        (fderiv ℝ F x.1).le_opNorm _
      _ ≤ M * ‖(y.1 - x.1) + (yr - x.1)‖ :=
        mul_le_mul_of_nonneg_right
          (hFone x.1 (norm_coe_sphereSet_le_one x)) (norm_nonneg _)
      _ = M * (sphereChordalSq y.1 x.1 * ‖x.1‖) := by
        rw [sphereAxialReflection_displacements_add]
        simp only [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (sphereChordalSq_nonneg y.1 x.1)]
      _ ≤ M * (sphereChordalSq y.1 x.1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact mul_le_mul_of_nonneg_left (norm_coe_sphereSet_le_one x)
          (sphereChordalSq_nonneg y.1 x.1)
      _ = M * sphereChordalSq y.1 x.1 := by ring
  have hexpand :
      F y.1 + F yr - 2 * F x.1 =
        remY + remR +
          fderiv ℝ F x.1 ((y.1 - x.1) + (yr - x.1)) := by
    dsimp [remY, remR]
    rw [map_add]
    ring
  rw [hexpand, ← Real.norm_eq_abs]
  calc
    ‖remY + remR + fderiv ℝ F x.1 ((y.1 - x.1) + (yr - x.1))‖ ≤
        ‖remY‖ + ‖remR‖ +
          ‖fderiv ℝ F x.1 ((y.1 - x.1) + (yr - x.1))‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le remY remR) le_rfl)
    _ ≤ M * sphereChordalSq y.1 x.1 +
        M * sphereChordalSq y.1 x.1 +
          M * sphereChordalSq y.1 x.1 := by gcongr
    _ ≤ 4 * M * sphereChordalSq y.1 x.1 := by
      have hchord := sphereChordalSq_nonneg y.1 x.1
      nlinarith [mul_nonneg hM hchord]

end QuarticConvergence
end OptimalConvergenceRates

end
end
