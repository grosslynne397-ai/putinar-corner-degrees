-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G11
import BGHPort.G04
import BGHPort.G19
import BGHPort.G20Main
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Module.Normalize
import OptimalConvergenceRates.BasicNotions.SOS

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Repair
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Kernel/Repair.lean

  Finite-dimensional near-identity repair lemmas for positive spherical kernel operators.
-/










noncomputable section
open MeasureTheory
open scoped Pointwise

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers
open SpherePolynomialQuadrature

/-- The fixed-power localization package at `p = n + 3`: rotation-invariance of kernel
mass, preservation of the degree filtration, the axial-reflection second-order remainder
bound, and the normalized `C / k²` chordal second-moment bound. -/
theorem continuousPositiveSphereKernelLocalizations_fixedPower
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ D k : ℕ, 1 ≤ D → 1 ≤ k →
        Nonempty (ContinuousPositiveSphereKernelSymmetricLocalization
          n D (sphereKernelPower n) k ((D : ℝ) ^ 2)
            (C / (k : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hmoment⟩ :=
    continuousZonalKernel_fixedPower_secondMoment hn
  refine ⟨C, hC, ?_⟩
  intro D k hD hk
  have hnpos : 0 < n := by omega
  obtain ⟨x₀, hx₀⟩ := sphereSet_nonempty hnpos
  let base : sphereSet n := ⟨x₀, hx₀⟩
  have hmass : ∀ x ∈ sphereSet n,
      continuousZonalKernelMass (sphereKernelPower n) k x =
        continuousZonalKernelMass (sphereKernelPower n) k base.1 := by
    intro x hx
    exact continuousZonalKernelMass_eq_on_sphere (by omega)
      (sphereKernelPower n) k ⟨x, hx⟩ base
  refine ⟨{
    hn := hnpos
    base := base
    mass := hmass
    range_mem := ?_
    symmetricIncrement := ?_
    secondMoment := ?_ }⟩
  · intro v
    exact continuousZonalKernelPolynomialMap_fixedPower_range_mem hn base v
  · intro v x hx y
    exact spherePolynomial_axialReflection_secondDifference_le
      hn hD v ⟨x, hx⟩ y
  · intro x hx
    rw [← hmass x hx]
    exact hmoment k hk ⟨x, hx⟩

/-- The separated localization estimates imply the bundled continuous
candidate family. The sup-norm integration step is discharged by
`ContinuousPositiveSphereKernelLocalization.toCandidate`. -/
theorem continuousPositiveSphereKernelCandidates_fixedPower
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      HasContinuousPositiveSphereKernelCandidates
        (n := n) (sphereKernelPower n) C := by
  obtain ⟨C, hC, hlocal⟩ :=
    continuousPositiveSphereKernelLocalizations_fixedPower hn
  refine ⟨C, hC, ?_⟩
  intro D k hD hk
  obtain ⟨L⟩ := hlocal D k hD hk
  have hcandidate := L.toCandidate (sq_nonneg (D : ℝ))
  exact ⟨by
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      hcandidate⟩

/-- The candidate kernel family has positive normalization automatically, so
it supplies the original continuous data interface. -/
theorem continuousPositiveSphereKernelData_fixedPower
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      HasContinuousPositiveSphereKernelEstimates
        (n := n) (sphereKernelPower n) C := by
  obtain ⟨C, hC, hdata⟩ :=
    continuousPositiveSphereKernelCandidates_fixedPower hn
  have hnpos : 0 < n := by omega
  exact ⟨C, hC,
    hasContinuousPositiveSphereKernelEstimates_of_candidates hnpos hdata⟩

/-- Package the fixed-power continuous kernel construction in the existential
parameter format consumed by the repair pipeline. -/
theorem continuousPositiveSphereKernelEstimates {n : ℕ} (hn : 3 ≤ n) :
    ∃ (p : ℕ) (C : ℝ), 1 ≤ p ∧ 0 ≤ C ∧
      HasContinuousPositiveSphereKernelEstimates (n := n) p C := by
  obtain ⟨C, hC, hdata⟩ := continuousPositiveSphereKernelData_fixedPower hn
  exact ⟨sphereKernelPower n, C, sphereKernelPower_pos n, hC, hdata⟩

/-- Exact positive quadrature discretizes the continuous kernel estimates,
giving the finite data required by the Gram/SOS construction. -/
theorem finitePositiveSphereKernelEstimates {n : ℕ} (hn : 3 ≤ n) :
    ∃ (p : ℕ) (C : ℝ), 1 ≤ p ∧ 0 ≤ C ∧
      HasFinitePositiveSphereKernelEstimates (n := n) p C := by
  obtain ⟨p, C, hp, hC, hcontinuous⟩ :=
    continuousPositiveSphereKernelEstimates hn
  have hnpos : 0 < n := by omega
  exact ⟨p, C, hp, hC,
    hasFinitePositiveSphereKernelEstimates_of_continuous hnpos hcontinuous⟩

/-- The abstract positive-kernel estimate follows from finite quadrature through the
endomorphism and Gram/SOS bridge. -/
theorem positiveSphereKernelEstimates {n : ℕ} (hn : 3 ≤ n) :
    ∃ (p : ℕ) (C : ℝ), 1 ≤ p ∧ 0 ≤ C ∧
      HasPositiveSphereKernelEstimates (n := n) p C := by
  obtain ⟨p, C, hp, hC, hfinite⟩ := finitePositiveSphereKernelEstimates hn
  exact ⟨p, C, hp, hC, hasPositiveSphereKernelEstimates_of_finite hfinite⟩

/-- Quantitative `C D² / k²` kernel estimates imply a uniform degree-linear
half-contraction after choosing one bandwidth multiplier independent of `D`. -/
theorem hasSpherePolynomialKernelRepair_of_estimates
    {n p : ℕ} {C : ℝ} (hp : 1 ≤ p) (_hC : 0 ≤ C)
    (hK : HasPositiveSphereKernelEstimates (n := n) p C) :
    ∃ A : ℕ, 1 ≤ A ∧ HasSpherePolynomialKernelRepair (n := n) A := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max (2 * C) 1)
  have hp0 : 0 < p := lt_of_lt_of_le Nat.zero_lt_one hp
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) < a := (le_max_right _ _).trans_lt ha
    exact_mod_cast this.le
  have ha0 : 0 < a := lt_of_lt_of_le Nat.zero_lt_one ha1
  refine ⟨p * a, Nat.mul_pos hp0 ha0, ?_⟩
  intro D hD
  have hDpos : 0 < D := lt_of_lt_of_le Nat.zero_lt_one hD
  obtain ⟨K, hfix, hnear, hpositive⟩ :=
    hK D (a * D) hD (Nat.mul_pos ha0 hDpos)
  refine ⟨K, hfix, ?_, ?_⟩
  · intro v
    apply (hnear v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha0
    have haR1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hDR : 0 < (D : ℝ) := Nat.cast_pos.mpr hDpos
    have htwoC : 2 * C < (a : ℝ) := (le_max_left _ _).trans_lt ha
    have haa : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
    have hCa : 2 * C ≤ (a : ℝ) ^ 2 := (htwoC.trans_le haa).le
    rw [Nat.cast_mul]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos haR hDR))).2
    nlinarith [sq_pos_of_pos hDR]
  · intro v hv
    simpa [Nat.mul_assoc] using hpositive v hv

/-- In dimensions at least three, the defining quadratic generates the kernel of
restriction to the real sphere. -/
theorem sphereRestrictionKernelPrincipal_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    SphereRestrictionKernelPrincipal n := by
  intro p hp
  cases n with
  | zero => omega
  | succ m =>
      apply sphere_vanishing_dvd_relation m p
      intro x hx
      have h := DFunLike.congr_fun hp ⟨x, hx⟩
      simpa using h

/-- The positive polynomial kernel supplies uniformly degree-linear repair operators on
every bounded-degree sphere polynomial space. -/
theorem spherePolynomialKernelRepair {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : ℕ, 1 ≤ A ∧ HasSpherePolynomialKernelRepair (n := n) A := by
  obtain ⟨p, C, hp, hC, hK⟩ := positiveSphereKernelEstimates hn
  exact hasSpherePolynomialKernelRepair_of_estimates hp hC hK
/-- A family of positive, near-identity operators on bounded-degree sphere polynomial
functions supplies the degree-linear repair interface used by the certificate assembly.
The only additional algebraic input is that the restriction kernel is generated by the
sphere equation. -/
theorem hasDegreeLinearRepair_of_spherePolynomialKernels
    {n A : ℕ} (hn : 0 < n)
    (hkernel : SphereRestrictionKernelPrincipal n)
    (hK : HasSpherePolynomialKernelRepair (n := n) A) :
    HasDegreeLinearRepair (n := n) A := by
  intro D h hD hdeg
  obtain ⟨K, hfix, hnear, hpositive⟩ := hK D hD
  let v : spherePolynomialSpace n D :=
    ⟨sphereRestrictionLinear n h,
      (mem_spherePolynomialSpace_iff (D := D) _).2 ⟨h, hdeg, rfl⟩⟩
  have hvSOS :
      SpherePolynomialSOS
        (v + spherePolynomialConst n D (2 * ‖v‖)) (A * D) :=
    spherePolynomial_repair K hfix hnear hpositive v
  have hvnorm : ‖v‖ = sphereSupNorm h := by
    change ‖sphereRestrictionLinear n h‖ = sphereSupNorm h
    exact norm_sphereRestrictionLinear_eq hn h
  apply hvSOS.toSphereSOSMod hkernel
    (h + MvPolynomial.C (2 * sphereSupNorm h))
  ext x
  simp [v, hvnorm]

end QuarticConvergence
end OptimalConvergenceRates

end
end

