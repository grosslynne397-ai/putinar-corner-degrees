import BGHPort.G13Radial
-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G23
import BGHPort.G04
import BGHPort.G20
import Mathlib.Analysis.MeanInequalities
import BGHPort.G13
import BGHPort.G14
import BGHPort.G15
import OptimalConvergenceRates.BasicNotions.SOS
import BGHPort.G19

import BGHPort.G24Early

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.ControlledRoots
section
/-
  Controlled retained roots for the Putinar extension.

  This file is deliberately an adapter over `Analysis/FiniteAtomFilter`: it
  keeps the exact retained roots constructed there, together with their
  regularity, dyadic labels, and canonical Boolean-filter polynomials, while
  retaining the atom-side overlap/jet budget needed by the later cube repair.
-/


open MvPolynomial Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- Decreasing the analytic error constant preserves the complete atom-side
manuscript input. In particular, no roots, radii, scale labels, or regularity
data are changed. -/
def finiteRetainedRootManuscriptInput_monoErrorConstant
    {n : ℕ} {C E₁ E₂ : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    {atoms : FiniteRetainedRootData n C k F}
    (input : FiniteRetainedRootManuscriptInput atoms E₂)
    (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂) :
    FiniteRetainedRootManuscriptInput atoms E₁ := by
  have hjet : 0 ≤ input.regular.jetBound := input.regular.jetBound_nonneg
  have hoverlap : 0 ≤ (atoms.overlapBound : ℝ) := Nat.cast_nonneg _
  have hfar : 0 ≤
      (atoms.overlapBound : ℝ) + 2 * input.farShellConstant :=
    add_nonneg hoverlap (mul_nonneg (by norm_num) input.farShellConstant_nonneg)
  have hjetE : input.regular.jetBound * E₁ ≤
      input.regular.jetBound * E₂ :=
    mul_le_mul_of_nonneg_left hE hjet
  have hjetE₁ : 0 ≤ input.regular.jetBound * E₁ :=
    mul_nonneg hjet hE₁
  refine {
    regular := input.regular
    dyadic := input.dyadic
    filterIncrementOscillation := input.filterIncrementOscillation
    farShellCount := input.farShellCount
    farShell := input.farShell
    farShellConstant := input.farShellConstant
    farShellConstant_nonneg := input.farShellConstant_nonneg
    scale_far_shell_distance := input.scale_far_shell_distance
    scale_far_shell_card_budget := input.scale_far_shell_card_budget
    cross_constant_budget := ?_
    square_constant_budget := ?_ }
  · apply le_trans _ input.cross_constant_budget
    apply mul_le_mul_of_nonneg_left _ hoverlap
    apply mul_le_mul_of_nonneg_left hjetE hjet
  · apply le_trans _ input.square_constant_budget
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 16 / 15)
    apply mul_le_mul_of_nonneg_right _ hfar
    exact pow_le_pow_left₀ hjetE₁ hjetE 2

/-- The public controlled-root package. The Boolean-filter data are dependent
on `atoms`, so the polynomial approximants are definitionally the filters of
the same roots carrying `regular` and `dyadic` control. The final field is
the atom budget needed before any root-count-dependent estimate is attempted. -/
structure FiniteControlledRootData (n : ℕ) (C : ℝ) (k : ℕ)
    (F : MvPolynomial (Fin n) ℝ) where
  atoms : FiniteRetainedRootData n C k F
  regular : FiniteRetainedRootRegularity atoms
  dyadic : FiniteRetainedRootDyadic atoms
  filterIncrementOscillation :
    FiniteRetainedRootFilterIncrementOscillation atoms regular
  manuscript : FiniteBooleanFilterManuscriptBounds atoms regular
  filter : FiniteBooleanFilterData atoms
  overlap_jetBound_sq_le :
    (atoms.overlapBound : ℝ) * regular.jetBound ^ 2 ≤ C / 4

/-- Recombine a controlled package into the established scale-resolved API.
This is the compatibility map used by all existing quartic sphere assembly
theorems. -/
def FiniteControlledRootData.toFilteredRootScaleData
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) :
    FiniteFilteredRootScaleData n C k F :=
  data.atoms.withBooleanFilterData data.filter

/-- The combined package retains exactly the original root family. -/
@[simp] theorem FiniteControlledRootData.toFilteredRootScaleData_root
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) :
    data.toFilteredRootScaleData.root = data.atoms.root := rfl

/-- The combined package retains exactly the canonical filtered polynomial
family stored in its Boolean-filter data. -/
@[simp] theorem FiniteControlledRootData.toFilteredRootScaleData_polynomial
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) :
    data.toFilteredRootScaleData.polynomial = data.filter.polynomial := rfl

/-- The controlled package retains the second-difference estimate for the
one-step filter error on the same roots used by its Boolean-filter
polynomials. -/
def FiniteControlledRootData.filterErrorSecondDifference
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) (hn : 2 ≤ n) :
    FiniteRetainedRootFilterErrorSecondDifference data.atoms data.regular :=
  data.filterIncrementOscillation.toSecondDifference hn

/-- Uniform existence of controlled retained roots. -/
def HasFiniteControlledRootData (n : ℕ) (C : ℝ) (k₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℝ, SphereNonnegative F → sphereC6Norm F ≤ 1 →
    ∀ k, k₀ ≤ k → Nonempty (FiniteControlledRootData n C k F)

/-- For every sphere dimension at least three, the existing atom construction
produces positive uniform constants and a controlled retained-root package.

The construction asks the atom layer for the enlarged constant `E + 1`.
Downward coercion supplies the actual Boolean-filter constant `E`, while the
extra unit yields the independent budget
`overlapBound * jetBound² ≤ C / 4` on the very same roots. -/
theorem finiteControlledRootData {n : ℕ} (hn : 3 ≤ n) :
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ k₀ ∧
      HasFiniteControlledRootData n C k₀ := by
  obtain ⟨E, hE, hmake⟩ :=
    exists_finiteBooleanFilterManuscriptBounds_of_secondDifference hn
  have hEshift : 0 ≤ E + 1 := by linarith
  obtain ⟨C, k₀, hC, hk₀, hinput⟩ :=
    finiteRetainedRootManuscriptInput hn (E + 1) hEshift
  refine ⟨C, k₀, hC, hk₀, ?_⟩
  intro F hF hnorm k hk
  let stage := Classical.choice (hinput F hF hnorm k hk)
  let atoms := stage.1
  let shifted := stage.2
  let input : FiniteRetainedRootManuscriptInput atoms E :=
    finiteRetainedRootManuscriptInput_monoErrorConstant shifted hE (by linarith)
  let packingConstant : ℝ :=
    (atoms.overlapBound : ℝ) + 2 * input.farShellConstant
  have hkone : 1 ≤ k := hk₀.trans hk
  have hpackingConstant : 0 ≤ packingConstant :=
    add_nonneg (Nat.cast_nonneg atoms.overlapBound)
      (mul_nonneg (by norm_num) input.farShellConstant_nonneg)
  have hpacking : ∀ x ∈ sphereSet n, ∀ j : Fin atoms.J,
      ∑ i ∈ Finset.univ.filter (fun i => atoms.scale i = j),
        sphereChordalDecayWeight (2 * (n + 3))
          (atoms.center i) (atoms.radius i) x ≤ packingConstant := by
    intro x hx j
    apply atoms.sum_scale_decayWeight_le_overlap_add_of_far x hx j
    exact atoms.sum_scale_far_decayWeight_le_two_mul_of_shell_bounds x j
      (input.farShell ⟨x, hx⟩) input.farShellConstant_nonneg
      (by
        intro q
        exact atoms.sum_decayWeight_le_half_pow_of_shell
          ((Finset.univ.filter (fun i => atoms.scale i = j ∧
            ¬ sphereChordalSq x (atoms.center i).1 ≤ atoms.radius i ^ 2)).filter
              (fun i => input.farShell ⟨x, hx⟩ i = q)) x
          (input.scale_far_shell_distance x hx j q)
          (input.scale_far_shell_card_budget x hx j q))
  have hbounds := hmake atoms input.regular hkone
    (input.filterIncrementOscillation.toSecondDifference (by omega))
    packingConstant hpackingConstant hpacking input.cross_constant_budget
    input.square_constant_budget
  let manuscript := Classical.choice hbounds
  let localized := manuscript.toLocalizedBounds input.dyadic hkone
  let analytic := localized.toAnalyticBounds hkone
  let bounds := analytic.toBooleanFilterBounds hkone
  let filter := bounds.toBooleanFilterData input.regular (by omega)
  have hcontrolled :
      (atoms.overlapBound : ℝ) * input.regular.jetBound ^ 2 ≤ C / 4 := by
    apply le_trans _ shifted.cross_constant_budget
    have hoverlap : 0 ≤ (atoms.overlapBound : ℝ) := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_left _ hoverlap
    rw [pow_two]
    have hjet := input.regular.jetBound_nonneg
    calc
      input.regular.jetBound * input.regular.jetBound =
          input.regular.jetBound * (input.regular.jetBound * 1) := by ring
      _ ≤ input.regular.jetBound * (input.regular.jetBound * (E + 1)) := by
        gcongr
        linarith
  exact ⟨{
    atoms := atoms
    regular := input.regular
    dyadic := input.dyadic
    filterIncrementOscillation := input.filterIncrementOscillation
    manuscript := manuscript
    filter := filter
    overlap_jetBound_sq_le := hcontrolled }⟩

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Approximation
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Approximation.lean

  Analytic quartic approximation on the sphere by degree-bounded sums of squares.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The normalized analytic approximation statement obtained from the scale-resolved
decomposition and Boolean-filter construction. Normalization makes the analytic constants
independent of the size of the input polynomial. -/
def HasNormalizedQuarticSOSApproximation (n : ℕ) (C : ℝ) (b k₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℝ,
    SphereNonnegative F → sphereC6Norm F ≤ 1 →
      HasQuarticSOSApproximation F 1 C b k₀

/-- The coarse finite filtered-root conclusion follows from the scale data, overlap bounds,
and dyadic summation lemmas. -/
theorem finiteFilteredRootApproximation {n : ℕ} (hn : 3 ≤ n) :
    ∃ (C : ℝ) (b k₀ : ℕ),
      0 < C ∧ 1 ≤ b ∧ HasFiniteFilteredRootApproximation n C b k₀ := by
  obtain ⟨C, k₀, hC, _hk₀, hscale⟩ := finiteFilteredRootScaleData hn
  exact ⟨C, 2 * (n + 3), k₀, hC, by omega,
    finiteFilteredRootApproximation_of_scaleData hscale⟩

/-- Normalized nonnegative sphere polynomials admit quartic-rate approximation by
ordinary SOS with root degree linear in the scale.

This follows from the explicit finite filtered-root estimate above by the finite
error-assembly lemma. -/
theorem normalizedQuarticSOSApproximation {n : ℕ} (hn : 3 ≤ n) :
    ∃ (C : ℝ) (b k₀ : ℕ),
      0 < C ∧ 1 ≤ b ∧ HasNormalizedQuarticSOSApproximation n C b k₀ := by
  obtain ⟨C, b, k₀, hC, hb, hfiltered⟩ :=
    finiteFilteredRootApproximation hn
  refine ⟨C, b, k₀, hC, hb, ?_⟩
  intro F hF hnorm k hk
  obtain ⟨N, a, p, hdegree, hcross, hsquare, hremainder⟩ :=
    hfiltered F hF hnorm k hk
  obtain ⟨Q, hQ, herror⟩ :=
    finite_filtered_square_approximation (by omega : 0 < n) F a p
      (C / (4 * (k : ℝ) ^ 4))
      (C / (4 * (k : ℝ) ^ 4))
      (C / (4 * (k : ℝ) ^ 4))
      hdegree hcross hsquare hremainder
  refine ⟨Q, hQ, herror.trans_eq ?_⟩
  ring

/-- Quartic approximation of every nonnegative sphere polynomial by an ordinary
bounded-degree SOS. This general form follows formally from the normalized analytic
input by homogeneity, including the zero-seminorm case. -/
theorem quarticSOSApproximation {n : ℕ} (hn : 3 ≤ n) :
    ∃ (C : ℝ) (b k₀ : ℕ),
      0 < C ∧ 1 ≤ b ∧
      ∀ F : MvPolynomial (Fin n) ℝ, SphereNonnegative F →
        HasQuarticSOSApproximation F (sphereC6Norm F) C b k₀ := by
  obtain ⟨C, b, k₀, hC, hb, hnormalized⟩ :=
    normalizedQuarticSOSApproximation hn
  refine ⟨C, b, k₀, hC, hb, ?_⟩
  intro F hF
  have hnpos : 0 < n := by omega
  let M := sphereC6Norm F
  have hMnonneg : 0 ≤ M := sphereC6Norm_nonneg hnpos F
  by_cases hMzero : M = 0
  · intro k hk
    refine ⟨0, ⟨DegreeBoundedSOS.zero n (b * k)⟩, ?_⟩
    change sphereSupNorm (F - 0) ≤ C * M / (k : ℝ) ^ 4
    have hsup : sphereSupNorm F = 0 := by
      apply le_antisymm
      · exact (sphereSupNorm_le_sphereRotNorm hnpos 6 F).trans_eq hMzero
      · exact sphereSupNorm_nonneg hnpos F
    simpa only [sub_zero, hMzero, mul_zero, zero_div] using hsup.le
  · have hMpos : 0 < M := lt_of_le_of_ne hMnonneg (Ne.symm hMzero)
    let Fn : MvPolynomial (Fin n) ℝ := M⁻¹ • F
    have hFnnonneg : SphereNonnegative Fn := by
      intro x hx
      dsimp [Fn]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
      exact mul_nonneg (inv_nonneg.mpr hMnonneg) (hF x hx)
    have hFnnorm : sphereC6Norm Fn ≤ 1 := by
      dsimp [Fn]
      rw [sphereC6Norm_smul hnpos, abs_of_pos (inv_pos.mpr hMpos)]
      exact le_of_eq (inv_mul_cancel₀ hMzero)
    have happrox := hnormalized Fn hFnnonneg hFnnorm
    intro k hk
    obtain ⟨Q, ⟨hQ⟩, herr⟩ := happrox k hk
    refine ⟨MvPolynomial.C M * Q,
      ⟨DegreeBoundedSOS.nonnegScale hQ M hMnonneg⟩, ?_⟩
    change sphereSupNorm (F - MvPolynomial.C M * Q) ≤
      C * M / (k : ℝ) ^ 4
    have hpoly : F - MvPolynomial.C M * Q = M • (Fn - Q) := by
      dsimp [Fn]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hMzero, one_smul,
        MvPolynomial.smul_eq_C_mul]
    rw [hpoly, sphereSupNorm_smul hnpos, abs_of_pos hMpos]
    calc
      M * sphereSupNorm (Fn - Q) ≤ M * (C * 1 / (k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left herr hMnonneg
      _ = C * M / (k : ℝ) ^ 4 := by ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.QuarticRate
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/QuarticRate.lean

  Quartic sphere certificates and their hierarchy consequences, including nonnegative,
  fixed-objective, and centered formulations.
-/





open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The uniform centered quartic certificate statement on the sphere. -/
def QuarticSphereCertificateStatement (n : ℕ) : Prop :=
  ∃ (A : ℝ) (c : ℕ),
    0 < A ∧ 0 < c ∧
    ∀ (f : MvPolynomial (Fin n) ℝ) (d r : ℕ),
      f.totalDegree ≤ d → c * max d 1 ≤ r →
        SphereSOSMod
          (f - MvPolynomial.C (spherePolyMin f) +
            MvPolynomial.C
              (A * sphereC6Norm (f - MvPolynomial.C (spherePolyMin f)) / (r : ℝ) ^ 4))
          r

/-- The direct nonnegative form of the sphere certificate statement. -/
def QuarticSphereCertificateOfNonnegStatement (n : ℕ) : Prop :=
  ∃ (A : ℝ) (c : ℕ),
    0 < A ∧ 0 < c ∧
    ∀ (F : MvPolynomial (Fin n) ℝ) (d r : ℕ),
      F.totalDegree ≤ d → SphereNonnegative F → c * max d 1 ≤ r →
        SphereSOSMod
          (F + MvPolynomial.C (A * sphereC6Norm F / (r : ℝ) ^ 4)) r

/-- The two substantive analytic interfaces imply the public nonnegative certificate
statement at every sufficiently large hierarchy order.  This is the exact algebraic
assembly point: later analytic files only need to provide the uniform approximation
constants and the degree-linear repair theorem. -/
theorem quarticSphereCertificateOfNonneg_of_approximation_repair
    {n A b k₀ : ℕ} {C : ℝ} (hn : 3 ≤ n)
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : 0 < C)
    (happrox : ∀ F : MvPolynomial (Fin n) ℝ, SphereNonnegative F →
      HasQuarticSOSApproximation F (sphereC6Norm F) C b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    QuarticSphereCertificateOfNonnegStatement n := by
  let s : ℕ := 2 * A * b
  refine
    ⟨2 * C * (((2 * s : ℕ) : ℝ) ^ 4), s * max k₀ 1, ?_, ?_, ?_⟩
  · exact mul_pos (mul_pos (by norm_num) hC) (by positivity)
  · exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by omega)
  · intro F d r hdeg hF hr
    let L : ℕ := max d 1
    have hL : 1 ≤ L := by
      exact le_max_right d 1
    have hk₀Bound : k₀ ≤ max k₀ 1 * L := by
      calc
        k₀ ≤ max k₀ 1 := le_max_left _ _
        _ ≤ max k₀ 1 * L := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (max k₀ 1) hL
    have hLBound : L ≤ max k₀ 1 * L := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right L (le_max_right k₀ 1)
    have hinner : max k₀ L ≤ max k₀ 1 * L :=
      max_le hk₀Bound hLBound
    have hassembly : s * max k₀ (max d 1) ≤ r := by
      calc
        s * max k₀ (max d 1) = s * max k₀ L := by rfl
        _ ≤ s * (max k₀ 1 * L) := Nat.mul_le_mul_left s hinner
        _ = (s * max k₀ 1) * max d 1 := by
          simp only [L, Nat.mul_assoc]
        _ ≤ r := by simpa only [s] using hr
    have hcert :=
      assembleQuarticCertificateAtArbitraryOrder hA hb hC.le
        (sphereC6Norm_nonneg (by omega) F) hdeg hassembly
        (happrox F hF) hrepair
    convert hcert using 1
    dsimp only [s]
    ring_nf

/-- Public nonnegative certificate assembly from quartic approximation and concrete
positive near-identity operators on the finite-dimensional sphere polynomial spaces. -/
theorem quarticSphereCertificateOfNonneg_of_approximation_spherePolynomialKernels
    {n A b k₀ : ℕ} {C : ℝ} (hn : 3 ≤ n)
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : 0 < C)
    (happrox : ∀ F : MvPolynomial (Fin n) ℝ, SphereNonnegative F →
      HasQuarticSOSApproximation F (sphereC6Norm F) C b k₀)
    (hkernel : SphereRestrictionKernelPrincipal n)
    (hK : HasSpherePolynomialKernelRepair (n := n) A) :
    QuarticSphereCertificateOfNonnegStatement n :=
  quarticSphereCertificateOfNonneg_of_approximation_repair
    hn hA hb hC happrox
      (hasDegreeLinearRepair_of_spherePolynomialKernels
        (by omega) hkernel hK)

/-- The unconditional nonnegative quartic sphere certificate, assembled from the analytic
approximation and polynomial-kernel repair results. -/
theorem quarticSphereCertificateOfNonneg {n : ℕ} (hn : 3 ≤ n) :
    QuarticSphereCertificateOfNonnegStatement n := by
  obtain ⟨C, b, k₀, hC, hb, happrox⟩ := quarticSOSApproximation hn
  obtain ⟨A, hA, hK⟩ := spherePolynomialKernelRepair hn
  exact quarticSphereCertificateOfNonneg_of_approximation_spherePolynomialKernels
    hn hA hb hC happrox (sphereRestrictionKernelPrincipal_of_three_le hn) hK


/-- The direct nonnegative certificate theorem implies the centered formulation used by
the hierarchy. -/
theorem quarticSphereCertificateStatement_of_nonnegative {n : ℕ}
    (hmain : QuarticSphereCertificateOfNonnegStatement n) :
    QuarticSphereCertificateStatement n := by
  obtain ⟨A, c, hA, hc, hcert⟩ := hmain
  refine ⟨A, c, hA, hc, ?_⟩
  intro f d r hdeg hr
  apply hcert (f - MvPolynomial.C (spherePolyMin f)) d r
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hdeg (by simp))
  · exact centerAtSphereMin_nonnegative f
  · exact hr

/-- The unconditional centered quartic sphere certificate. -/
theorem quarticSphereCertificate {n : ℕ} (hn : 3 ≤ n) :
    QuarticSphereCertificateStatement n :=
  quarticSphereCertificateStatement_of_nonnegative
    (quarticSphereCertificateOfNonneg hn)

/-- The approximation and repair interfaces imply the centered certificate statement. -/
theorem quarticSphereCertificateStatement_of_approximation_repair
    {n A b k₀ : ℕ} {C : ℝ} (hn : 3 ≤ n)
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : 0 < C)
    (happrox : ∀ F : MvPolynomial (Fin n) ℝ, SphereNonnegative F →
      HasQuarticSOSApproximation F (sphereC6Norm F) C b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    QuarticSphereCertificateStatement n :=
  quarticSphereCertificateStatement_of_nonnegative
    (quarticSphereCertificateOfNonneg_of_approximation_repair
      hn hA hb hC happrox hrepair)

/-- The uniform nonnegative certificate target implies fixed-objective quartic convergence
with a strictly positive numerator constant. -/
theorem quarticSphereFixedObjective_of_nonnegativeStatement {n : ℕ} (hn : 3 ≤ n)
    (hmain : QuarticSphereCertificateOfNonnegStatement n)
    (F : MvPolynomial (Fin n) ℝ) (hF : SphereNonnegative F) :
    ∃ (C_F : ℝ) (r_F : ℕ),
      0 < C_F ∧ 0 < r_F ∧
      ∀ r : ℕ, max r_F 1 ≤ r →
        SphereSOSMod (F + MvPolynomial.C (C_F / (r : ℝ) ^ 4)) r := by
  obtain ⟨A, c, hA, hc, hcert⟩ := hmain
  refine ⟨A * (sphereC6Norm F + 1), c * max F.totalDegree 1, ?_, ?_, ?_⟩
  · exact mul_pos hA (by have hnorm := sphereC6Norm_nonneg (by omega) F; linarith)
  · exact Nat.mul_pos hc (by omega)
  · intro r hr
    have hrmain : c * max F.totalDegree 1 ≤ r :=
      (le_max_left _ _).trans hr
    have hrpos : 0 < r := lt_of_lt_of_le (Nat.mul_pos hc (by omega)) hrmain
    have hden : 0 < (r : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hrpos) _
    have hbase := hcert F F.totalDegree r le_rfl hF hrmain
    have hnum :
        A * sphereC6Norm F ≤ A * (sphereC6Norm F + 1) := by
      nlinarith
    have hquot :
        A * sphereC6Norm F / (r : ℝ) ^ 4 ≤
          A * (sphereC6Norm F + 1) / (r : ℝ) ^ 4 :=
      (div_le_div_iff_of_pos_right hden).2 hnum
    have hconst :
        SphereSOSMod
          (MvPolynomial.C
            (A * (sphereC6Norm F + 1) / (r : ℝ) ^ 4 -
              A * sphereC6Norm F / (r : ℝ) ^ 4) :
            MvPolynomial (Fin n) ℝ)
          r :=
      sphereSOSMod_const (sub_nonneg.mpr hquot)
    have hadd := hbase.add hconst
    convert hadd using 1
    simp only [map_sub]
    ring

/-- For each fixed nonnegative objective, the unrestricted sphere certificate rate is
quartic. -/
theorem quarticSphereFixedObjective {n : ℕ} (hn : 3 ≤ n)
    (F : MvPolynomial (Fin n) ℝ) (hF : SphereNonnegative F) :
    ∃ (C_F : ℝ) (r_F : ℕ),
      0 < C_F ∧ 0 < r_F ∧
      ∀ r : ℕ, max r_F 1 ≤ r →
        SphereSOSMod (F + MvPolynomial.C (C_F / (r : ℝ) ^ 4)) r :=
  quarticSphereFixedObjective_of_nonnegativeStatement hn
    (quarticSphereCertificateOfNonneg hn) F hF


/-- Once the exact certificate statement is proved, it immediately controls the actual
`WithBot` hierarchy bound. -/
theorem sphereHierarchyError_of_quarticCertificateStatement {n : ℕ} (hn : 3 ≤ n)
    (hmain : QuarticSphereCertificateStatement n) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (f : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        f.totalDegree ≤ d → c * max d 1 ≤ r →
          ∃ b : ℝ,
            sphereSOSBound f r = (b : WithBot ℝ) ∧
            0 ≤ spherePolyMin f - b ∧
            spherePolyMin f - b ≤
              A * sphereC6Norm (f - MvPolynomial.C (spherePolyMin f)) / (r : ℝ) ^ 4 := by
  obtain ⟨A, c, hA, hc, hcert⟩ := hmain
  refine ⟨A, c, hA, hc, ?_⟩
  intro f d r hdeg hr
  exact sphereSOSBound_error_of_certificate (sphereSet_nonempty (by omega)) f r _
    (hcert f d r hdeg hr)

/-- The actual `WithBot`-valued sphere SOS hierarchy satisfies the quartic error estimate. -/
theorem quarticSphereHierarchyError {n : ℕ} (hn : 3 ≤ n) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (f : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        f.totalDegree ≤ d → c * max d 1 ≤ r →
          ∃ b : ℝ,
            sphereSOSBound f r = (b : WithBot ℝ) ∧
            0 ≤ spherePolyMin f - b ∧
            spherePolyMin f - b ≤
              A * sphereC6Norm
                (f - MvPolynomial.C (spherePolyMin f)) / (r : ℝ) ^ 4 :=
  sphereHierarchyError_of_quarticCertificateStatement hn
    (quarticSphereCertificate hn)

/-- The same two analytic interfaces imply the explicit error estimate for the actual
`WithBot`-valued sphere SOS hierarchy. -/
theorem quarticSphereHierarchyError_of_approximation_repair
    {n A b k₀ : ℕ} {C : ℝ} (hn : 3 ≤ n)
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : 0 < C)
    (happrox : ∀ F : MvPolynomial (Fin n) ℝ, SphereNonnegative F →
      HasQuarticSOSApproximation F (sphereC6Norm F) C b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    ∃ (A' : ℝ) (c : ℕ),
      0 < A' ∧ 0 < c ∧
      ∀ (f : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        f.totalDegree ≤ d → c * max d 1 ≤ r →
          ∃ q : ℝ,
            sphereSOSBound f r = (q : WithBot ℝ) ∧
            0 ≤ spherePolyMin f - q ∧
            spherePolyMin f - q ≤
              A' * sphereC6Norm
                (f - MvPolynomial.C (spherePolyMin f)) / (r : ℝ) ^ 4 :=
  sphereHierarchyError_of_quarticCertificateStatement hn
    (quarticSphereCertificateStatement_of_approximation_repair
      hn hA hb hC happrox hrepair)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.CircleRoots
section
/-
  Restriction of the controlled filtered sphere roots to the product of circles.

  This module deliberately keeps the polynomial family supplied by
  `FiniteFilteredRootScaleData`: restriction is only the linear
  `productCircleSubstitution`, so the degree and approximation estimates refer
  to the same roots.  The last part records exact angular differentiation
  identities; it does not postulate a derivative bound.
-/




open MvPolynomial Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The standard cosine/sine parametrization of the product of unit circles. -/
def cosineSineCirclePoint {n : ℕ} (theta : Fin n → ℝ) : CubeCircleVar n → ℝ
  | (i, false) => Real.cos (theta i)
  | (i, true) => Real.sin (theta i)

@[simp] theorem cosineSineCirclePoint_first {n : ℕ} (theta : Fin n → ℝ)
    (i : Fin n) :
    cosineSineCirclePoint theta (i, false) = Real.cos (theta i) := rfl

@[simp] theorem cosineSineCirclePoint_second {n : ℕ} (theta : Fin n → ℝ)
    (i : Fin n) :
    cosineSineCirclePoint theta (i, true) = Real.sin (theta i) := rfl

/-- Every cosine/sine point lies on the product of circles. -/
theorem cosineSineCirclePoint_mem {n : ℕ} (theta : Fin n → ℝ) :
    cosineSineCirclePoint theta ∈ ProductCircle n := by
  intro i
  exact Real.cos_sq_add_sin_sq (theta i)

/-- Restrict one polynomial root in scale-resolved sphere data to paired
circle variables. -/
def FiniteFilteredRootScaleData.productCirclePolynomial
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteFilteredRootScaleData (2 * n + 1) C k F)
    (i : Fin data.N) : MvPolynomial (CubeCircleVar n) ℝ :=
  productCircleSubstitution n (data.polynomial i)

/-- Evaluation of a restricted filtered root is evaluation of the original
root polynomial at the scaled sphere point. -/
@[simp] theorem FiniteFilteredRootScaleData.eval_productCirclePolynomial
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteFilteredRootScaleData (2 * n + 1) C k F)
    (i : Fin data.N) (z : CubeCircleVar n → ℝ) :
    MvPolynomial.eval z
        (FiniteFilteredRootScaleData.productCirclePolynomial data i) =
      MvPolynomial.eval (productCircleSpherePoint n z) (data.polynomial i) := by
  exact eval_productCircleSubstitution n z (data.polynomial i)

/-- Product-circle restriction preserves the established linear root-degree
bound. -/
theorem FiniteFilteredRootScaleData.productCirclePolynomial_totalDegree_le
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteFilteredRootScaleData (2 * n + 1) C k F)
    (i : Fin data.N) :
    (FiniteFilteredRootScaleData.productCirclePolynomial data i).totalDegree ≤
      (2 * (2 * n + 1 + 3)) * k := by
  exact (productCircleSubstitution_totalDegree_le n (data.polynomial i)).trans
    (data.polynomial_totalDegree_le i)

/-- On angular points, a restricted root is literally the corresponding
sphere polynomial evaluated on the scaled cosine/sine inclusion. -/
@[simp] theorem FiniteFilteredRootScaleData.eval_productCirclePolynomial_angle
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteFilteredRootScaleData (2 * n + 1) C k F)
    (i : Fin data.N) (theta : Fin n → ℝ) :
    MvPolynomial.eval (cosineSineCirclePoint theta)
        (FiniteFilteredRootScaleData.productCirclePolynomial data i) =
      MvPolynomial.eval
        (productCircleSpherePoint n (cosineSineCirclePoint theta))
        (data.polynomial i) := by
  exact FiniteFilteredRootScaleData.eval_productCirclePolynomial
    data i (cosineSineCirclePoint theta)

/-- The filtered-root family for a lifted cube polynomial gives the expected
quartic pointwise square approximation on the whole product of circles.

The proof uses the three error fields already stored in
`FiniteFilteredRootScaleData`; no new approximation family is selected. -/
theorem FiniteFilteredRootScaleData.productCircle_square_approximation
    {n : ℕ} (hn : 0 < n) {C : ℝ} {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteFilteredRootScaleData (2 * n + 1) C k (cubeSphereLift n h))
    {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n) :
    |MvPolynomial.eval (fun i ↦ z (i, false)) h -
        ∑ i, (MvPolynomial.eval z
          (FiniteFilteredRootScaleData.productCirclePolynomial data i)) ^ 2| ≤
      C / (k : ℝ) ^ 4 := by
  let x := productCircleSpherePoint n z
  have hx : x ∈ sphereSet (2 * n + 1) := productCircleSpherePoint_mem_sphere hn hz
  let E : ℝ := C / (4 * (k : ℝ) ^ 4)
  have hnorm :
      sphereSupNorm
          (cubeSphereLift n h - ∑ i, (data.polynomial i) ^ 2) ≤
        2 * E + E + E :=
    finite_filtered_square_approximation_bound (by omega : 0 < 2 * n + 1)
      (cubeSphereLift n h) data.root data.polynomial E E E
      data.cross_error_le data.square_error_le data.remainder
  have hpoint :
      |MvPolynomial.eval x
          (cubeSphereLift n h - ∑ i, (data.polynomial i) ^ 2)| ≤
        sphereSupNorm (cubeSphereLift n h - ∑ i, (data.polynomial i) ^ 2) :=
    sphereSupNorm_eval_le _ x hx
  calc
    |MvPolynomial.eval (fun i ↦ z (i, false)) h -
        ∑ i, (MvPolynomial.eval z
          (FiniteFilteredRootScaleData.productCirclePolynomial data i)) ^ 2| =
        |MvPolynomial.eval x
          (cubeSphereLift n h - ∑ i, (data.polynomial i) ^ 2)| := by
      rw [map_sub, map_sum]
      simp only [map_pow]
      rw [eval_cubeSphereLift_eq_map]
      have hmap : cubeSphereMap n x = fun i ↦ z (i, false) := by
        funext i
        rw [cubeSphereMap, ← eval_productCircleSubstitution]
        exact eval_productCircleSubstitution_cubeSphereCoordinate hn hz i
      rw [hmap]
      congr 2
      apply Finset.sum_congr rfl
      intro i _hi
      rw [FiniteFilteredRootScaleData.eval_productCirclePolynomial]
    _ ≤ sphereSupNorm
          (cubeSphereLift n h - ∑ i, (data.polynomial i) ^ 2) := hpoint
    _ ≤ 2 * E + E + E := hnorm
    _ = C / (k : ℝ) ^ 4 := by
      dsimp [E]
      ring

/-- The angular form of the preceding product-circle estimate. -/
theorem FiniteFilteredRootScaleData.cosineSine_square_approximation
    {n : ℕ} (hn : 0 < n) {C : ℝ} {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteFilteredRootScaleData (2 * n + 1) C k (cubeSphereLift n h))
    (theta : Fin n → ℝ) :
    |MvPolynomial.eval (fun i ↦ Real.cos (theta i)) h -
        ∑ i, (MvPolynomial.eval (cosineSineCirclePoint theta)
          (FiniteFilteredRootScaleData.productCirclePolynomial data i)) ^ 2| ≤
      C / (k : ℝ) ^ 4 := by
  simpa using FiniteFilteredRootScaleData.productCircle_square_approximation
    hn data (cosineSineCirclePoint_mem theta)

/-- The same restricted polynomial family, exposed directly from the public
controlled-root package. -/
def FiniteControlledRootData.productCirclePolynomial
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (i : Fin data.atoms.N) : MvPolynomial (CubeCircleVar n) ℝ :=
  productCircleSubstitution n (data.filter.polynomial i)

/-- Evaluation of a restricted controlled root uses exactly its stored Boolean-filter
polynomial at the scaled sphere point. -/
@[simp] theorem FiniteControlledRootData.eval_productCirclePolynomial
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (i : Fin data.atoms.N) (z : CubeCircleVar n → ℝ) :
    MvPolynomial.eval z (data.productCirclePolynomial i) =
      MvPolynomial.eval (productCircleSpherePoint n z)
        (data.filter.polynomial i) := by
  exact eval_productCircleSubstitution n z (data.filter.polynomial i)

/-- Controlled data inherit the same root-degree estimate without changing
their roots or Boolean filters. -/
theorem FiniteControlledRootData.productCirclePolynomial_totalDegree_le
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (i : Fin data.atoms.N) :
    (data.productCirclePolynomial i).totalDegree ≤
      (2 * (2 * n + 1 + 3)) * k := by
  exact (productCircleSubstitution_totalDegree_le n (data.filter.polynomial i)).trans
    (data.toFilteredRootScaleData.polynomial_totalDegree_le i)

/-- Controlled roots give the product-circle square approximation through
their canonical scale-data compatibility map. -/
theorem FiniteControlledRootData.productCircle_square_approximation
    {n : ℕ} (hn : 0 < n) {C : ℝ} {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData
      (2 * n + 1) C k (cubeSphereLift n h))
    {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n) :
    |MvPolynomial.eval (fun i ↦ z (i, false)) h -
        ∑ i, (MvPolynomial.eval z (data.productCirclePolynomial i)) ^ 2| ≤
      C / (k : ℝ) ^ 4 := by
  change |MvPolynomial.eval (fun i ↦ z (i, false)) h -
      ∑ i, (MvPolynomial.eval z (productCircleSubstitution n
        (data.filter.polynomial i))) ^ 2| ≤ C / (k : ℝ) ^ 4
  exact FiniteFilteredRootScaleData.productCircle_square_approximation
    hn data.toFilteredRootScaleData hz

/-- The infinitesimal rotation in the `i`-th paired circle variables. -/
def circleRotationDeriv {n : ℕ} (i : Fin n)
    (p : MvPolynomial (CubeCircleVar n) ℝ) :
    MvPolynomial (CubeCircleVar n) ℝ :=
  X (i, false) * pderiv (i, true) p -
    X (i, true) * pderiv (i, false) p

@[simp] theorem circleRotationDeriv_zero {n : ℕ} (i : Fin n) :
    circleRotationDeriv i (0 : MvPolynomial (CubeCircleVar n) ℝ) = 0 := by
  simp [circleRotationDeriv]

@[simp] theorem circleRotationDeriv_add {n : ℕ} (i : Fin n)
    (p q : MvPolynomial (CubeCircleVar n) ℝ) :
    circleRotationDeriv i (p + q) =
      circleRotationDeriv i p + circleRotationDeriv i q := by
  simp only [circleRotationDeriv, map_add]
  ring

theorem circleRotationDeriv_mul {n : ℕ} (i : Fin n)
    (p q : MvPolynomial (CubeCircleVar n) ℝ) :
    circleRotationDeriv i (p * q) =
      circleRotationDeriv i p * q + p * circleRotationDeriv i q := by
  simp only [circleRotationDeriv, pderiv_mul]
  ring

/-- The product-circle substitution intertwines an ambient block rotation with
the corresponding paired-variable circle rotation. -/
theorem circleRotationDeriv_productCircleSubstitution_X
    {n : ℕ} (i : Fin n) (j : Fin (2 * n + 1)) :
    circleRotationDeriv i (productCircleSubstitution n (X j)) =
      productCircleSubstitution n
        (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i) (X j)) := by
  rcases h : (cubeSphereEquiv n).symm j with _ | ⟨l, b⟩
  · have hj : j = cubeSphereEquiv n none :=
      (Equiv.symm_apply_eq (cubeSphereEquiv n)).mp h
    subst j
    simp [productCircleSubstitution, circleRotationDeriv, rotationDeriv,
      cubeSphereFirst, cubeSphereSecond, h]
  · have hj : j = cubeSphereEquiv n (some (l, b)) :=
      (Equiv.symm_apply_eq (cubeSphereEquiv n)).mp h
    subst j
    cases b <;> by_cases hli : l = i
    · subst l
      simp [productCircleSubstitution, circleRotationDeriv, rotationDeriv,
        cubeSphereFirst, cubeSphereSecond, h]
      ring
    · simp [productCircleSubstitution, circleRotationDeriv, rotationDeriv,
        cubeSphereFirst, cubeSphereSecond, h, hli]
    · subst l
      simp [productCircleSubstitution, circleRotationDeriv, rotationDeriv,
        cubeSphereFirst, cubeSphereSecond, h]
      ring
    · simp [productCircleSubstitution, circleRotationDeriv, rotationDeriv,
        cubeSphereFirst, cubeSphereSecond, h, hli]

/-- Exact algebraic commutation of product-circle restriction with a block
rotation derivative. -/
theorem circleRotationDeriv_productCircleSubstitution
    {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin (2 * n + 1)) ℝ) :
    circleRotationDeriv i (productCircleSubstitution n p) =
      productCircleSubstitution n
        (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp [productCircleSubstitution, circleRotationDeriv, rotationDeriv]
  | add p q hp hq =>
      simp [map_add, circleRotationDeriv_add, rotationDeriv_add, hp, hq]
  | mul_X p j hp =>
      have hrotmul :
          rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i) (p * X j) =
            rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i) p * X j +
              p * rotationDeriv
                (cubeSphereFirst n i) (cubeSphereSecond n i) (X j) := by
        simp only [rotationDeriv, pderiv_mul]
        ring
      rw [map_mul, circleRotationDeriv_mul, hp,
        circleRotationDeriv_productCircleSubstitution_X]
      rw [hrotmul, map_add, map_mul, map_mul]

/-- Two angular algebraic derivatives commute with restriction as the same
ordered pair of ambient block rotations. -/
theorem circleRotationDeriv_two_productCircleSubstitution
    {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin (2 * n + 1)) ℝ) :
    circleRotationDeriv i
        (circleRotationDeriv j (productCircleSubstitution n p)) =
      productCircleSubstitution n
        (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i)
          (rotationDeriv (cubeSphereFirst n j) (cubeSphereSecond n j) p)) := by
  rw [circleRotationDeriv_productCircleSubstitution,
    circleRotationDeriv_productCircleSubstitution]

/-- Replacing one angle by a scalar parameter. -/
def replaceAngle {n : ℕ} (theta : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun j ↦ if j = i then t else theta j

@[simp] theorem replaceAngle_self {n : ℕ} (theta : Fin n → ℝ) (i : Fin n) :
    replaceAngle theta i (theta i) = theta := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [replaceAngle]
  · simp [replaceAngle, hji]

/-- Exact first angular chain rule for a paired-variable polynomial. -/
theorem hasDerivAt_eval_cosineSineCirclePoint_replaceAngle
    {n : ℕ} (p : MvPolynomial (CubeCircleVar n) ℝ)
    (theta : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t ↦ MvPolynomial.eval
        (cosineSineCirclePoint (replaceAngle theta i t)) p)
      (MvPolynomial.eval (cosineSineCirclePoint theta)
        (circleRotationDeriv i p))
      (theta i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simpa [circleRotationDeriv] using
        (hasDerivAt_const (x := theta i) c)
  | add p q hp hq =>
      simpa [circleRotationDeriv_add] using! hp.add hq
  | mul_X p ib hp =>
      obtain ⟨j, b⟩ := ib
      have hcoordinate : HasDerivAt
          (fun t ↦ cosineSineCirclePoint (replaceAngle theta i t) (j, b))
          (MvPolynomial.eval (cosineSineCirclePoint theta)
            (circleRotationDeriv i (X (j, b))))
          (theta i) := by
        cases b <;> by_cases hji : j = i
        · subst j
          simpa [cosineSineCirclePoint, replaceAngle, circleRotationDeriv] using
            Real.hasDerivAt_cos (theta i)
        · simpa [cosineSineCirclePoint, replaceAngle, circleRotationDeriv, hji] using
            (hasDerivAt_const (x := theta i) (Real.cos (theta j)))
        · subst j
          simpa [cosineSineCirclePoint, replaceAngle, circleRotationDeriv] using
            Real.hasDerivAt_sin (theta i)
        · simpa [cosineSineCirclePoint, replaceAngle, circleRotationDeriv, hji] using
            (hasDerivAt_const (x := theta i) (Real.sin (theta j)))
      simpa [circleRotationDeriv_mul] using! hp.mul hcoordinate

/-- Restricting an ambient polynomial and differentiating in one angle gives
exactly its ambient block-rotation derivative at the scaled sphere point. -/
theorem hasDerivAt_eval_productCircleSubstitution_replaceAngle
    {n : ℕ} (p : MvPolynomial (Fin (2 * n + 1)) ℝ)
    (theta : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t ↦ MvPolynomial.eval
        (cosineSineCirclePoint (replaceAngle theta i t))
        (productCircleSubstitution n p))
      (MvPolynomial.eval
        (productCircleSpherePoint n (cosineSineCirclePoint theta))
        (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i) p))
      (theta i) := by
  have h := hasDerivAt_eval_cosineSineCirclePoint_replaceAngle
    (productCircleSubstitution n p) theta i
  convert h using 1
  rw [circleRotationDeriv_productCircleSubstitution,
    eval_productCircleSubstitution]

/-- The ordered mixed angular derivative is the restriction of the ordered
pair of ambient block rotations.  This is an identity, not a bound. -/
theorem deriv_eval_productCircleSubstitution_rotationDeriv_replaceAngle
    {n : ℕ} (p : MvPolynomial (Fin (2 * n + 1)) ℝ)
    (theta : Fin n → ℝ) (i j : Fin n) :
    deriv (fun t ↦ MvPolynomial.eval
      (cosineSineCirclePoint (replaceAngle theta i t))
      (productCircleSubstitution n
        (rotationDeriv (cubeSphereFirst n j) (cubeSphereSecond n j) p)))
      (theta i) =
        MvPolynomial.eval
          (productCircleSpherePoint n (cosineSineCirclePoint theta))
          (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i)
            (rotationDeriv (cubeSphereFirst n j) (cubeSphereSecond n j) p)) :=
  (hasDerivAt_eval_productCircleSubstitution_replaceAngle
    (rotationDeriv (cubeSphereFirst n j) (cubeSphereSecond n j) p) theta i).deriv

/-- For each controlled root, the angular derivative is the ambient sphere
block-rotation derivative of that very same Boolean-filter polynomial. -/
theorem FiniteControlledRootData.hasDerivAt_productCirclePolynomial_replaceAngle
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (nu : Fin data.atoms.N) (theta : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t ↦ MvPolynomial.eval
        (cosineSineCirclePoint (replaceAngle theta i t))
        (data.productCirclePolynomial nu))
      (MvPolynomial.eval
        (productCircleSpherePoint n (cosineSineCirclePoint theta))
        (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i)
          (data.filter.polynomial nu)))
      (theta i) := by
  simpa [FiniteControlledRootData.productCirclePolynomial] using
    hasDerivAt_eval_productCircleSubstitution_replaceAngle
      (data.filter.polynomial nu) theta i

/-- The mixed angular derivative identity for each controlled root.  No
cardinality-dependent or pointwise derivative bound is introduced here. -/
theorem FiniteControlledRootData.deriv_circleRotationDeriv_productCirclePolynomial
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (nu : Fin data.atoms.N) (theta : Fin n → ℝ) (i j : Fin n) :
    deriv (fun t ↦ MvPolynomial.eval
      (cosineSineCirclePoint (replaceAngle theta i t))
      (circleRotationDeriv j (data.productCirclePolynomial nu))) (theta i) =
        MvPolynomial.eval
          (productCircleSpherePoint n (cosineSineCirclePoint theta))
          (rotationDeriv (cubeSphereFirst n i) (cubeSphereSecond n i)
            (rotationDeriv (cubeSphereFirst n j) (cubeSphereSecond n j)
              (data.filter.polynomial nu))) := by
  rw [FiniteControlledRootData.productCirclePolynomial,
    circleRotationDeriv_productCircleSubstitution]
  exact (hasDerivAt_eval_productCircleSubstitution_replaceAngle
    (rotationDeriv (cubeSphereFirst n j) (cubeSphereSecond n j)
      (data.filter.polynomial nu)) theta i).deriv

/-- Algebraic value of the first angular derivative. -/
theorem deriv_eval_cosineSineCirclePoint_replaceAngle
    {n : ℕ} (p : MvPolynomial (CubeCircleVar n) ℝ)
    (theta : Fin n → ℝ) (i : Fin n) :
    deriv (fun t ↦ MvPolynomial.eval
      (cosineSineCirclePoint (replaceAngle theta i t)) p) (theta i) =
      MvPolynomial.eval (cosineSineCirclePoint theta) (circleRotationDeriv i p) :=
  (hasDerivAt_eval_cosineSineCirclePoint_replaceAngle p theta i).deriv

/-- Reapplying the exact chain rule gives the algebraic mixed angular
derivative, with no analytic estimate asserted. -/
theorem deriv_eval_circleRotationDeriv_replaceAngle
    {n : ℕ} (p : MvPolynomial (CubeCircleVar n) ℝ)
    (theta : Fin n → ℝ) (i j : Fin n) :
    deriv (fun t ↦ MvPolynomial.eval
      (cosineSineCirclePoint (replaceAngle theta i t))
      (circleRotationDeriv j p)) (theta i) =
      MvPolynomial.eval (cosineSineCirclePoint theta)
        (circleRotationDeriv i (circleRotationDeriv j p)) :=
  deriv_eval_cosineSineCirclePoint_replaceAngle (circleRotationDeriv j p) theta i

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PositiveKernelContraction
section
/-
  Root-count-free square-function bounds for the normalized zonal filter.

  The proof packages a finite family of scalar functions as one vector in a
  Euclidean space.  The triangle inequality for the Bochner integral then
  gives contraction by a positive normalized kernel without introducing the
  cardinality of the family.  Applying the estimate twice gives the factor
  nine for the Booleanized operator `2 K - K^2`.
-/


open MvPolynomial Finset Set MeasureTheory
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- A finite scalar family regarded as one Euclidean vector. -/
def finiteEuclideanVector {N : ℕ} {X : Type*}
    (b : Fin N → X → ℝ) (x : X) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ b i x)

@[simp] theorem finiteEuclideanVector_apply {N : ℕ} {X : Type*}
    (b : Fin N → X → ℝ) (x : X) (i : Fin N) :
    finiteEuclideanVector b x i = b i x := by
  simp [finiteEuclideanVector]

theorem finiteEuclideanVector_norm_sq {N : ℕ} {X : Type*}
    (b : Fin N → X → ℝ) (x : X) :
    ‖finiteEuclideanVector b x‖ ^ 2 = ∑ i, (b i x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [finiteEuclideanVector]

theorem continuous_finiteEuclideanVector {N : ℕ} {X : Type*}
    [TopologicalSpace X] (b : Fin N → X → ℝ)
    (hb : ∀ i, Continuous (b i)) :
    Continuous (finiteEuclideanVector b) := by
  apply (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
  exact continuous_pi hb

/-- The vector-valued normalized zonal transform. -/
def normalizedZonalKernelVectorValue {n N : ℕ}
    (p k : ℕ) (base x : sphereSet n)
    (b : Fin N → sphereSet n → ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∫ y : sphereSet n,
    normalizedZonalKernelSection p k base x y • finiteEuclideanVector b y
      ∂normalizedSphereMeasure n

theorem integrable_normalizedZonalKernel_smul_vector
    {n N : ℕ} (hn : 0 < n) (p k : ℕ) (base x : sphereSet n)
    (b : Fin N → sphereSet n → ℝ)
    (hb : ∀ i, Continuous (b i)) :
    Integrable (fun y : sphereSet n ↦
      normalizedZonalKernelSection p k base x y •
        finiteEuclideanVector b y)
      (normalizedSphereMeasure n) := by
  letI : CompactSpace (sphereSet n) :=
    isCompact_iff_compactSpace.mp sphereSet_compact
  letI : IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n hn
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_normalizedZonalKernelSection_right p k base x).smul
      (continuous_finiteEuclideanVector b hb)
  · exact (isCompact_univ : IsCompact (Set.univ : Set (sphereSet n))).of_isClosed_subset
      (isClosed_tsupport _) (Set.subset_univ _)

/-- Coordinatewise, the vector transform is the established scalar
normalized zonal transform. -/
theorem normalizedZonalKernelVectorValue_apply
    {n N : ℕ} (hn : 0 < n) (p k : ℕ) (base x : sphereSet n)
    (b : Fin N → sphereSet n → ℝ) (hb : ∀ i, Continuous (b i))
    (i : Fin N) :
    normalizedZonalKernelVectorValue p k base x b i =
      normalizedFunctionZonalKernelValue p k base (b i) x.1 := by
  rw [normalizedFunctionZonalKernelValue_eq_integral_section]
  unfold normalizedZonalKernelVectorValue
  let L := PiLp.proj (𝕜 := ℝ) (p := (2 : ENNReal)) (fun _ : Fin N ↦ ℝ) i
  have hint := integrable_normalizedZonalKernel_smul_vector hn p k base x b hb
  calc
    (∫ y : sphereSet n, normalizedZonalKernelSection p k base x y •
        finiteEuclideanVector b y ∂normalizedSphereMeasure n) i =
        L (∫ y : sphereSet n, normalizedZonalKernelSection p k base x y •
          finiteEuclideanVector b y ∂normalizedSphereMeasure n) := rfl
    _ = ∫ y : sphereSet n, L (normalizedZonalKernelSection p k base x y •
          finiteEuclideanVector b y) ∂normalizedSphereMeasure n :=
      (L.integral_comp_comm hint).symm
    _ = ∫ y : sphereSet n, normalizedZonalKernelSection p k base x y * b i y
          ∂normalizedSphereMeasure n := by
      apply integral_congr_ae
      filter_upwards with y
      simp [L, finiteEuclideanVector]

/-- A nonnegative normalized zonal row contracts the Euclidean norm of every
finite scalar family.  The constant is independent of `N`. -/
theorem normalizedZonalKernel_squareFunction_contraction
    {n N : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base x : sphereSet n)
    (b : Fin N → sphereSet n → ℝ) (hb : ∀ i, Continuous (b i))
    (H : ℝ) (hH : 0 ≤ H)
    (hbound : ∀ y, ∑ i, (b i y) ^ 2 ≤ H) :
    ∑ i, (normalizedFunctionZonalKernelValue p k base (b i) x.1) ^ 2 ≤ H := by
  let v : sphereSet n → EuclideanSpace ℝ (Fin N) := finiteEuclideanVector b
  let K : sphereSet n → ℝ := fun y ↦
    normalizedZonalKernelSection p k base x y
  have hvnorm (y : sphereSet n) : ‖v y‖ ≤ Real.sqrt H := by
    have hsq : ‖v y‖ ^ 2 ≤ H := by
      simpa [v, finiteEuclideanVector_norm_sq] using hbound y
    nlinarith [Real.sq_sqrt hH, norm_nonneg (v y), Real.sqrt_nonneg H]
  have hK (y : sphereSet n) : 0 ≤ K y :=
    normalizedZonalKernelSection_nonneg (by omega) p k base x y
  have hint : Integrable (fun y : sphereSet n ↦ K y • v y)
      (normalizedSphereMeasure n) := by
    exact integrable_normalizedZonalKernel_smul_vector (by omega)
      p k base x b hb
  have hnorm :
      ‖∫ y : sphereSet n, K y • v y ∂normalizedSphereMeasure n‖ ≤
        Real.sqrt H := by
    calc
      ‖∫ y : sphereSet n, K y • v y ∂normalizedSphereMeasure n‖ ≤
          ∫ y : sphereSet n, K y * Real.sqrt H
            ∂normalizedSphereMeasure n := by
        apply norm_integral_le_of_norm_le
        · exact (integrable_normalizedZonalKernelSection_right
            (by omega) p k base x).mul_const _
        · filter_upwards with y
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK y)]
          exact mul_le_mul_of_nonneg_left (hvnorm y) (hK y)
      _ = Real.sqrt H := by
        rw [integral_mul_const,
          integral_normalizedZonalKernelSection_eq_one hn]
        simp
  let w := normalizedZonalKernelVectorValue p k base x b
  have hw : ‖w‖ ^ 2 ≤ H := by
    have hwdef : w =
        ∫ y : sphereSet n, K y • v y ∂normalizedSphereMeasure n := rfl
    rw [hwdef]
    nlinarith [Real.sq_sqrt hH, norm_nonneg
      (∫ y : sphereSet n, K y • v y ∂normalizedSphereMeasure n)]
  calc
    ∑ i, (normalizedFunctionZonalKernelValue p k base (b i) x.1) ^ 2 =
        ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [normalizedZonalKernelVectorValue_apply (by omega) p k base x b hb i]
      simp
    _ ≤ H := hw

/-- The first normalized transform of a coefficient-integrable continuous
function is continuous, since it is the restriction of its kernel
polynomial. -/
theorem continuous_normalizedFunctionZonalKernelValue
    {n : ℕ} (p k : ℕ) (base : sphereSet n) (v : sphereSet n → ℝ)
    (hv : ZonalKernelCoeffIntegrable p k v) :
    Continuous (fun x : sphereSet n ↦
      normalizedFunctionZonalKernelValue p k base v x.1) := by
  have heval : (fun x : sphereSet n ↦
      normalizedFunctionZonalKernelValue p k base v x.1) =
      fun x : sphereSet n ↦ MvPolynomial.eval x.1
        (normalizedFunctionZonalKernelPolynomial p k base v) := by
    funext x
    exact (eval_normalizedFunctionZonalKernelPolynomial p k base v hv x.1).symm
  rw [heval]
  exact (MvPolynomial.continuous_eval _).comp continuous_subtype_val

/-- The Booleanized filter `2 K - K²` enlarges a finite square function by
at most the sharp triangle-inequality factor `9`, still independently of the
number of roots. -/
theorem booleanFilteredFunction_squareFunction_le_nine
    {n N : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (b : Fin N → sphereSet n → ℝ) (hb : ∀ i, Continuous (b i))
    (hcoeff : ∀ i, ZonalKernelCoeffIntegrable p k (b i))
    (H : ℝ) (hH : 0 ≤ H)
    (hbound : ∀ y, ∑ i, (b i y) ^ 2 ≤ H)
    (x : sphereSet n) :
    ∑ i, (booleanFilteredFunctionValue p k base (b i) x.1) ^ 2 ≤ 9 * H := by
  let Kb : Fin N → sphereSet n → ℝ := fun i y ↦
    normalizedFunctionZonalKernelValue p k base (b i) y.1
  have hKbcont : ∀ i, Continuous (Kb i) := fun i ↦
    continuous_normalizedFunctionZonalKernelValue p k base (b i) (hcoeff i)
  have hKb (y : sphereSet n) : ∑ i, (Kb i y) ^ 2 ≤ H :=
    normalizedZonalKernel_squareFunction_contraction hn p k base y
      b hb H hH hbound
  let u := finiteEuclideanVector Kb x
  let v : EuclideanSpace ℝ (Fin N) :=
    finiteEuclideanVector (fun i y ↦
      normalizedFunctionZonalKernelValue p k base (Kb i) y.1) x
  have hu : ‖u‖ ≤ Real.sqrt H := by
    have hu_sq : ‖u‖ ^ 2 ≤ H := by
      simpa [u, finiteEuclideanVector_norm_sq] using hKb x
    nlinarith [Real.sq_sqrt hH, norm_nonneg u, Real.sqrt_nonneg H]
  have hv : ‖v‖ ≤ Real.sqrt H := by
    have hv_sq : ‖v‖ ^ 2 ≤ H := by
      rw [finiteEuclideanVector_norm_sq]
      exact normalizedZonalKernel_squareFunction_contraction hn p k base x
        Kb hKbcont H hH hKb
    nlinarith [Real.sq_sqrt hH, norm_nonneg v, Real.sqrt_nonneg H]
  let s : EuclideanSpace ℝ (Fin N) := (2 : ℝ) • u - v
  have hs : ‖s‖ ≤ 3 * Real.sqrt H := by
    calc
      ‖s‖ = ‖(2 : ℝ) • u - v‖ := rfl
      _ ≤ ‖(2 : ℝ) • u‖ + ‖v‖ := norm_sub_le _ _
      _ = 2 * ‖u‖ + ‖v‖ := by
        rw [norm_smul]
        norm_num
      _ ≤ 2 * Real.sqrt H + Real.sqrt H := by gcongr
      _ = 3 * Real.sqrt H := by ring
  have hs_sq : ‖s‖ ^ 2 ≤ 9 * H := by
    nlinarith [Real.sq_sqrt hH, norm_nonneg s, Real.sqrt_nonneg H]
  calc
    ∑ i, (booleanFilteredFunctionValue p k base (b i) x.1) ^ 2 =
        ‖s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _hi
      simp only [s, u, v, PiLp.sub_apply, PiLp.smul_apply,
        finiteEuclideanVector_apply, smul_eq_mul]
      unfold booleanFilteredFunctionValue Kb
      rw [Real.norm_eq_abs, sq_abs]
      ring
    _ ≤ 9 * H := hs_sq

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.LiftCertificate
section
/-
  The existing quartic sphere certificate specialized to lifted cube
  polynomials.  Certificate descent to the box cones is kept as a separate
  algebraic layer.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


/-- The regularity size inherited from the already formalized sphere proof. -/
def cubeSphereC6Norm (n : ℕ) (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sphereC6Norm (cubeSphereLift n p)

theorem spherePolyMax_cubeSphereLift {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    spherePolyMax (cubeSphereLift n p) = polyMax p := by
  apply le_antisymm
  · obtain ⟨z, hz, hmax⟩ :=
      spherePolyMax_mem (by omega : 0 < 2 * n + 1) (cubeSphereLift n p)
    rw [← hmax, eval_cubeSphereLift_eq_map]
    unfold polyMax
    exact le_csSup (Hypercube_image_compact p).bddAbove
      ⟨cubeSphereMap n z, cubeSphereMap_mem_hypercube hn z hz, rfl⟩
  · obtain ⟨x, hx, hmax⟩ := polyMax_mem p
    rw [← hmax]
    calc
      MvPolynomial.eval x p =
          MvPolynomial.eval (cubeSphereSection n x) (cubeSphereLift n p) := by
        rw [eval_cubeSphereLift_eq_map, cubeSphereMap_section hn x hx]
      _ ≤ spherePolyMax (cubeSphereLift n p) :=
        eval_le_spherePolyMax _ _ (cubeSphereSection_mem_sphere hn x hx)

theorem spherePolyOscillation_cubeSphereLift {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    spherePolyOscillation (cubeSphereLift n p) = polyMax p - polyMin p := by
  simp [spherePolyOscillation, spherePolyMax_cubeSphereLift hn p,
    spherePolyMin_cubeSphereLift hn p]

/-- Direct specialization of the public nonnegative sphere theorem to the
polynomial lift of a cube polynomial. -/
theorem quarticCubeLiftCertificateOfNonneg {n : ℕ} (hn : 0 < n) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (p : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        p.totalDegree ≤ d → IsNonnegOn p (Hypercube n) →
        c * max ((2 * n + 1) * d) 1 ≤ r →
          SphereSOSMod
            (cubeSphereLift n p +
              MvPolynomial.C (A * cubeSphereC6Norm n p / (r : ℝ) ^ 4)) r := by
  obtain ⟨A, c, hA, hc, hcert⟩ :=
    quarticSphereCertificateOfNonneg (by omega : 3 ≤ 2 * n + 1)
  refine ⟨A, c, hA, hc, ?_⟩
  intro p d r hpdeg hpnonneg hr
  apply hcert (cubeSphereLift n p) ((2 * n + 1) * d) r
  · exact (cubeSphereLift_totalDegree_le n p).trans
      (Nat.mul_le_mul_left (2 * n + 1) hpdeg)
  · exact cubeSphereLift_nonnegative hn hpnonneg
  · exact hr

/-- Centered form of the lifted certificate, using the actual cube minimum. -/
theorem quarticCubeLiftCertificate {n : ℕ} (hn : 0 < n) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (p : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        p.totalDegree ≤ d → c * max ((2 * n + 1) * d) 1 ≤ r →
          SphereSOSMod
            (cubeSphereLift n (p - MvPolynomial.C (polyMin p)) +
              MvPolynomial.C
                (A * cubeSphereC6Norm n (p - MvPolynomial.C (polyMin p)) /
                  (r : ℝ) ^ 4)) r := by
  obtain ⟨A, c, hA, hc, hcert⟩ := quarticCubeLiftCertificateOfNonneg hn
  refine ⟨A, c, hA, hc, ?_⟩
  intro p d r hpdeg hr
  apply hcert (p - MvPolynomial.C (polyMin p)) d r
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hpdeg (by simp))
  · intro x hx
    simp only [map_sub, eval_C]
    exact sub_nonneg.mpr (polyMin_le_eval p x hx)
  · exact hr

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.LiftRegularity
section
/-
  Explicit degree propagation for the rotational C6 norm of the cube lift.

  The analytic core below derives a first-rotation Bernstein estimate on the
  sphere.  The recursive `sphereRotNorm` definition then gives the required
  degree-six comparison with an explicit dimension-only constant.
-/






open MvPolynomial Finset
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence
open SphereBallTransfers
open ScaledRobinson

/-- The odd-in-sine part of a great-circle restriction, after dividing by
the sine coordinate, is a genuine univariate polynomial of no larger degree.
This complements `exists_evenGreatCirclePolynomial_on_Icc`. -/
theorem exists_oddGreatCirclePolynomial_on_Icc
    {n D : ℕ} (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ D)
    (x u : Fin n → ℝ) :
    ∃ q : Polynomial ℝ,
      q.natDegree ≤ D ∧
      ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
        Real.sqrt (1 - t ^ 2) * q.eval t =
          MvPolynomial.eval
              (fun i ↦ t * x i + Real.sqrt (1 - t ^ 2) * u i) P -
            MvPolynomial.eval
              (fun i ↦ t * x i - Real.sqrt (1 - t ^ 2) * u i) P := by
  let G : MvPolynomial (Fin 3) ℝ := greatCircleTernaryRestriction P x u
  let A : MvPolynomial (Fin 3) ℝ := G - zReflect3 G
  have hAanti : zReflect3 A = -A := by
    dsimp only [A]
    rw [map_sub, zReflect3_involutive]
    ring
  obtain ⟨B, hB⟩ := exists_X_two_mul_zSquareSubst3_of_zReflect3_eq_neg hAanti
  have hGdeg : G.totalDegree ≤ D :=
    (greatCircleTernaryRestriction_totalDegree_le P x u).trans hPdeg
  have hAdeg : A.totalDegree ≤ D := by
    calc
      A.totalDegree ≤ max G.totalDegree (zReflect3 G).totalDegree := by
        dsimp only [A]
        exact MvPolynomial.totalDegree_sub _ _
      _ ≤ D := max_le hGdeg ((zReflect3_totalDegree_le G).trans hGdeg)
  have hBweighted : sourceWeightedDegree3 B ≤ D := by
    apply sourceWeightedDegree3_le_of_X_two_mul_zSquareSubst3_totalDegree_le
    rw [← hB]
    exact hAdeg.trans (by omega)
  let base : Fin 3 → ℝ := ![0, 0, 1]
  let direction : Fin 3 → ℝ := ![1, 0, 0]
  let q : Polynomial ℝ :=
    univariateRestriction (homBallSourceSubst 1 B) base direction
  have hqdeg : q.natDegree ≤ D := by
    calc
      q.natDegree ≤ (homBallSourceSubst 1 B).totalDegree := by
        exact univariateRestriction_natDegree_le
          (homBallSourceSubst 1 B) base direction
      _ ≤ sourceWeightedDegree3 B :=
        homBallSourceSubst_totalDegree_le_weighted 1 B
      _ ≤ D := hBweighted
  refine ⟨q, hqdeg, ?_⟩
  intro t htLower htUpper
  have htSq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  have hline : base + t • direction = ![t, 0, 1] := by
    ext i
    fin_cases i <;> simp [base, direction]
  calc
    Real.sqrt (1 - t ^ 2) * q.eval t =
        Real.sqrt (1 - t ^ 2) *
          MvPolynomial.eval ![t, 0, 1] (homBallSourceSubst 1 B) := by
      dsimp only [q]
      rw [univariateRestriction_eval, hline]
    _ = Real.sqrt (1 - t ^ 2) *
          MvPolynomial.eval ![t, 0, 1 - t ^ 2] B := by
      rw [homBallSourceSubst_one_eval]
    _ = MvPolynomial.eval ![t, 0, Real.sqrt (1 - t ^ 2)]
          ((X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 B) := by
      simp only [map_mul, eval_X]
      rw [zSquareSubst3_eval, htSq]
      simp
    _ = MvPolynomial.eval ![t, 0, Real.sqrt (1 - t ^ 2)] A := by
      rw [hB]
    _ = MvPolynomial.eval ![t, 0, Real.sqrt (1 - t ^ 2)] G -
          MvPolynomial.eval ![t, 0, Real.sqrt (1 - t ^ 2)] (zReflect3 G) := by
      simp only [A, MvPolynomial.eval_sub]
    _ =
        MvPolynomial.eval
            (fun i ↦ t * x i + Real.sqrt (1 - t ^ 2) * u i) P -
          MvPolynomial.eval
            (fun i ↦ t * x i - Real.sqrt (1 - t ^ 2) * u i) P := by
      dsimp only [G]
      rw [zReflect3_greatCircleTernaryRestriction]
      rw [greatCircleTernaryRestriction_eval,
        greatCircleTernaryRestriction_eval]
      simp only [Pi.neg_apply, mul_neg, sub_eq_add_neg]

/-- The coordinate-gradient differential agrees with the repository's
line-restriction definition of directional derivative. -/
theorem mvPolynomialEvalFDeriv_eq_directionalDeriv
    {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x u : Fin n → ℝ) :
    mvPolynomialEvalFDeriv P x u = directionalDeriv P x u := by
  have hline : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval (x + t • u) P)
      (directionalDeriv P x u) 0 := by
    simpa only [directionalDeriv, univariateRestriction_eval] using
      (univariateRestriction P x u).hasDerivAt 0
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    rw [hasDerivAt_pi]
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (x i)).add
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (u i)) using 1
    · funext t
      rfl
    · simp
  have hchain := (hasFDerivAt_mvPolynomial_eval P x).comp_hasDerivAt_of_eq
    0 hpath (by simp)
  have hchain' : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval (x + t • u) P)
      (mvPolynomialEvalFDeriv P x u) 0 := by
    simpa only [Function.comp_apply] using! hchain
  exact hchain'.unique hline

/-- The square-root coordinate of the standard circle chart has zero
derivative at the center. -/
theorem hasDerivAt_sqrt_one_sub_sq_zero :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) 0 0 := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) 0 0 := by
    convert! (hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).sub
      ((hasDerivAt_id (x := (0 : ℝ))).pow 2) using 1
    norm_num
  convert! hinner.sqrt (by norm_num) using 1 <;> norm_num

/-- The standard great-circle chart through `x` in direction `u` has
velocity `u` at its center. -/
theorem hasDerivAt_greatCirclePath_zero
    {n : ℕ} (x u : Fin n → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ fun i ↦ t * u i + Real.sqrt (1 - t ^ 2) * x i)
      u 0 := by
  rw [hasDerivAt_pi]
  intro i
  convert ((hasDerivAt_id (x := (0 : ℝ))).mul_const (u i)).add
    (hasDerivAt_sqrt_one_sub_sq_zero.mul_const (x i)) using 1
  · funext t
    rfl
  · simp

/-- Differentiating polynomial evaluation along the great-circle chart gives
the algebraic directional derivative. -/
theorem hasDerivAt_eval_greatCirclePath_zero
    {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x u : Fin n → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval
        (fun i ↦ t * u i + Real.sqrt (1 - t ^ 2) * x i) P)
      (directionalDeriv P x u) 0 := by
  have hchain := (hasFDerivAt_mvPolynomial_eval P x).comp_hasDerivAt_of_eq 0
    (hasDerivAt_greatCirclePath_zero x u) (by simp)
  have hchain' : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval
        (fun i ↦ t * u i + Real.sqrt (1 - t ^ 2) * x i) P)
      (mvPolynomialEvalFDeriv P x u) 0 := by
    simpa only [Function.comp_apply] using! hchain
  rw [mvPolynomialEvalFDeriv_eq_directionalDeriv] at hchain'
  exact hchain'

/-- Bernstein's inequality at the center, applied to the even and odd
great-circle parts, controls every unit tangential derivative. -/
theorem sphere_directionalDeriv_le_bernstein
    {n D : ℕ} (hn : 0 < n) (P : MvPolynomial (Fin n) ℝ)
    (hPdeg : P.totalDegree ≤ D) (x u : Fin n → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hu : ∑ i, u i ^ 2 = 1)
    (horth : ∑ i, x i * u i = 0) :
    |directionalDeriv P x u| ≤ 10 * (D : ℝ) * sphereSupNorm P := by
  let M := sphereSupNorm P
  have hM : 0 ≤ M := sphereSupNorm_nonneg hn P
  have horth' : ∑ i, u i * x i = 0 := by
    calc
      (∑ i, u i * x i) = ∑ i, x i * u i := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = 0 := horth
  obtain ⟨E, hEdeg, hEeval⟩ :=
    exists_evenGreatCirclePolynomial_on_Icc P hPdeg u x
  obtain ⟨O, hOdeg, hOeval⟩ :=
    exists_oddGreatCirclePolynomial_on_Icc P hPdeg u x
  have hEbound : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → |E.eval t| ≤ 2 * M := by
    intro t htLower htUpper
    let zplus : Fin n → ℝ :=
      fun i ↦ t * u i + Real.sqrt (1 - t ^ 2) * x i
    let zminus : Fin n → ℝ :=
      fun i ↦ t * u i - Real.sqrt (1 - t ^ 2) * x i
    have hzplus : zplus ∈ sphereSet n :=
      sphereGreatCirclePoint_mem u x hu hx horth' t htLower htUpper
    have hxneg : ∑ i, (-x i) ^ 2 = 1 := by simpa only [neg_sq] using hx
    have horthneg : ∑ i, u i * (-x i) = 0 := by
      calc
        (∑ i, u i * (-x i)) = -(∑ i, u i * x i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _hi
          ring
        _ = 0 := by rw [horth', neg_zero]
    have hzminus : zminus ∈ sphereSet n := by
      have hz := sphereGreatCirclePoint_mem u (-x) hu hxneg horthneg
        t htLower htUpper
      simpa only [zminus, Pi.neg_apply, mul_neg, sub_eq_add_neg] using hz
    rw [hEeval t htLower htUpper]
    change |MvPolynomial.eval zplus P + MvPolynomial.eval zminus P| ≤ 2 * M
    calc
      |MvPolynomial.eval zplus P + MvPolynomial.eval zminus P| ≤
          |MvPolynomial.eval zplus P| + |MvPolynomial.eval zminus P| := abs_add_le _ _
      _ ≤ M + M := add_le_add (sphereSupNorm_eval_le P zplus hzplus)
        (sphereSupNorm_eval_le P zminus hzminus)
      _ = 2 * M := by ring
  have hOboundHalf : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t → t ≤ 1 / 2 →
      |O.eval t| ≤ 4 * M := by
    intro t htLower htUpper
    have htIcc : -1 ≤ t ∧ t ≤ 1 := by constructor <;> linarith
    let zplus : Fin n → ℝ :=
      fun i ↦ t * u i + Real.sqrt (1 - t ^ 2) * x i
    let zminus : Fin n → ℝ :=
      fun i ↦ t * u i - Real.sqrt (1 - t ^ 2) * x i
    have hzplus : zplus ∈ sphereSet n :=
      sphereGreatCirclePoint_mem u x hu hx horth' t htIcc.1 htIcc.2
    have hxneg : ∑ i, (-x i) ^ 2 = 1 := by simpa only [neg_sq] using hx
    have horthneg : ∑ i, u i * (-x i) = 0 := by
      calc
        (∑ i, u i * (-x i)) = -(∑ i, u i * x i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _hi
          ring
        _ = 0 := by rw [horth', neg_zero]
    have hzminus : zminus ∈ sphereSet n := by
      have hz := sphereGreatCirclePoint_mem u (-x) hu hxneg horthneg
        t htIcc.1 htIcc.2
      simpa only [zminus, Pi.neg_apply, mul_neg, sub_eq_add_neg] using hz
    have htSq : t ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (t - 1 / 2), sq_nonneg (t + 1 / 2)]
    have hsnonneg : 0 ≤ 1 - t ^ 2 := by linarith
    have hsqrtSq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
      Real.sq_sqrt hsnonneg
    have hsqrtLower : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) := by
      nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
    have hdiff :
        |MvPolynomial.eval zplus P - MvPolynomial.eval zminus P| ≤ 2 * M := by
      calc
        |MvPolynomial.eval zplus P - MvPolynomial.eval zminus P| ≤
            |MvPolynomial.eval zplus P| + |MvPolynomial.eval zminus P| :=
          abs_sub _ _
        _ ≤ M + M := add_le_add (sphereSupNorm_eval_le P zplus hzplus)
          (sphereSupNorm_eval_le P zminus hzminus)
        _ = 2 * M := by ring
    have hprod : Real.sqrt (1 - t ^ 2) * |O.eval t| ≤ 2 * M := by
      rw [← abs_of_nonneg (Real.sqrt_nonneg (1 - t ^ 2)), ← abs_mul]
      rw [hOeval t htIcc.1 htIcc.2]
      exact hdiff
    nlinarith [abs_nonneg (O.eval t)]
  let Ohalf : Polynomial ℝ := O.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)
  have hOhalfdeg : Ohalf.natDegree ≤ D := by
    calc
      Ohalf.natDegree ≤ O.natDegree *
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree := by
        exact Polynomial.natDegree_comp_le
      _ ≤ D * 1 := Nat.mul_le_mul hOdeg (by simp)
      _ = D := Nat.mul_one D
  have hOhalfEval (t : ℝ) : Ohalf.eval t = O.eval (t / 2) := by
    dsimp only [Ohalf]
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring_nf
  have hOhalfbound : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      |Ohalf.eval t| ≤ 4 * M := by
    intro t htLower htUpper
    rw [hOhalfEval]
    exact hOboundHalf (t / 2) (by linarith) (by linarith)
  have hEderiv := univariate_bernstein_first_derivative_zero_bound
    E D hEdeg (2 * M) (by positivity) hEbound
  have hOhalfDeriv := univariate_bernstein_first_derivative_zero_bound
    Ohalf D hOhalfdeg (4 * M) (by positivity) hOhalfbound
  have hOhalfDerivEq : (Polynomial.derivative Ohalf).eval 0 =
      (1 / 2 : ℝ) * (Polynomial.derivative O).eval 0 := by
    dsimp only [Ohalf]
    rw [Polynomial.derivative_comp]
    simp [Polynomial.derivative_mul]
  have hOderiv : |(Polynomial.derivative O).eval 0| ≤ 16 * (D : ℝ) * M := by
    rw [hOhalfDerivEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      at hOhalfDeriv
    nlinarith [abs_nonneg ((Polynomial.derivative O).eval 0)]
  have hEderiv' : |(Polynomial.derivative E).eval 0| ≤ 4 * (D : ℝ) * M := by
    nlinarith
  let fplus : ℝ → ℝ := fun t ↦ MvPolynomial.eval
    (fun i ↦ t * u i + Real.sqrt (1 - t ^ 2) * x i) P
  have heq : fplus =ᶠ[𝓝 0]
      fun t ↦ (E.eval t + Real.sqrt (1 - t ^ 2) * O.eval t) / 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with t ht
    have hEven := hEeval t ht.1.le ht.2.le
    have hOdd := hOeval t ht.1.le ht.2.le
    dsimp only [fplus]
    linarith
  have hright : HasDerivAt
      (fun t ↦ (E.eval t + Real.sqrt (1 - t ^ 2) * O.eval t) / 2)
      (((Polynomial.derivative E).eval 0 + (Polynomial.derivative O).eval 0) / 2) 0 := by
    convert! ((E.hasDerivAt 0).add
      (hasDerivAt_sqrt_one_sub_sq_zero.mul (O.hasDerivAt 0))).div_const 2 using 1 <;>
        norm_num
  have hfromEq : HasDerivAt fplus
      (((Polynomial.derivative E).eval 0 + (Polynomial.derivative O).eval 0) / 2) 0 :=
    hright.congr_of_eventuallyEq heq
  have hcircle : HasDerivAt fplus (directionalDeriv P x u) 0 := by
    exact hasDerivAt_eval_greatCirclePath_zero P x u
  have hderivEq : directionalDeriv P x u =
      ((Polynomial.derivative E).eval 0 + (Polynomial.derivative O).eval 0) / 2 :=
    hcircle.unique hfromEq
  rw [hderivEq]
  calc
    |((Polynomial.derivative E).eval 0 + (Polynomial.derivative O).eval 0) / 2| ≤
        (|(Polynomial.derivative E).eval 0| + |(Polynomial.derivative O).eval 0|) / 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (4 * (D : ℝ) * M + 16 * (D : ℝ) * M) / 2 := by
      exact div_le_div_of_nonneg_right (add_le_add hEderiv' hOderiv) (by norm_num)
    _ = 10 * (D : ℝ) * M := by ring

/-- The same estimate for every tangent vector of Euclidean norm at most one. -/
theorem sphere_tangent_directionalDeriv_le_bernstein
    {n D : ℕ} (hn : 0 < n) (P : MvPolynomial (Fin n) ℝ)
    (hPdeg : P.totalDegree ≤ D) (x v : Fin n → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hv : ∑ i, v i ^ 2 ≤ 1)
    (horth : ∑ i, x i * v i = 0) :
    |directionalDeriv P x v| ≤ 10 * (D : ℝ) * sphereSupNorm P := by
  let s : ℝ := ∑ i, v i ^ 2
  have hsnonneg : 0 ≤ s := Finset.sum_nonneg fun i _hi ↦ sq_nonneg (v i)
  by_cases hs : s = 0
  · have hvzero : v = 0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _hj ↦ sq_nonneg (v j))).mp hs i (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      nlinarith
    rw [hvzero]
    have hz := directionalDeriv_smul P x (0 : Fin n → ℝ) 0
    simp only [zero_smul, zero_mul] at hz
    rw [hz, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (sphereSupNorm_nonneg hn P)
  · have hspos : 0 < s := lt_of_le_of_ne hsnonneg (Ne.symm hs)
    let r : ℝ := Real.sqrt s
    let u : Fin n → ℝ := fun i ↦ v i / r
    have hrpos : 0 < r := Real.sqrt_pos.2 hspos
    have hrsq : r ^ 2 = s := Real.sq_sqrt hsnonneg
    have hunorm : ∑ i, u i ^ 2 = 1 := by
      calc
        (∑ i, u i ^ 2) = (∑ i, v i ^ 2) / r ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _hi
          dsimp only [u]
          ring
        _ = s / s := by rw [show (∑ i, v i ^ 2) = s by rfl, hrsq]
        _ = 1 := div_self hs
    have huorth : ∑ i, x i * u i = 0 := by
      calc
        (∑ i, x i * u i) = (∑ i, x i * v i) / r := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _hi
          dsimp only [u]
          ring
        _ = 0 := by rw [horth, zero_div]
    have hvscale : v = r • u := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      dsimp only [u]
      field_simp
    have hrle : r ≤ 1 := by
      dsimp only [r]
      nlinarith [Real.sqrt_nonneg s, Real.sq_sqrt hsnonneg]
    have hunit := sphere_directionalDeriv_le_bernstein
      hn P hPdeg x u hx hunorm huorth
    rw [hvscale, directionalDeriv_smul, abs_mul, abs_of_nonneg hrpos.le]
    calc
      r * |directionalDeriv P x u| ≤
          r * (10 * (D : ℝ) * sphereSupNorm P) :=
        mul_le_mul_of_nonneg_left hunit hrpos.le
      _ ≤ 1 * (10 * (D : ℝ) * sphereSupNorm P) := by
        apply mul_le_mul_of_nonneg_right hrle
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
          (sphereSupNorm_nonneg hn P)
      _ = 10 * (D : ℝ) * sphereSupNorm P := one_mul _

/-- The coordinate rotation field is the corresponding algebraic directional
derivative. -/
theorem directionalDeriv_coordinateRotation
    {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    directionalDeriv P x (Pi.single j (x i) - Pi.single i (x j)) =
      MvPolynomial.eval x (rotationDeriv i j P) := by
  rw [← mvPolynomialEvalFDeriv_eq_directionalDeriv]
  rw [eval_rotationDeriv_eq]
  simp [mvPolynomialEvalFDeriv, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Explicit spherical Bernstein estimate for one coordinate rotation. -/
theorem sphereSupNorm_rotationDeriv_le_bernstein
    {n D : ℕ} (hn : 0 < n) (P : MvPolynomial (Fin n) ℝ)
    (hPdeg : P.totalDegree ≤ D) (i j : Fin n) :
    sphereSupNorm (rotationDeriv i j P) ≤
      10 * (D : ℝ) * sphereSupNorm P := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  let v : Fin n → ℝ := Pi.single j (x i) - Pi.single i (x j)
  have hxnorm : ∑ k, x k ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic] using hx
  have hvnorm : ∑ k, v k ^ 2 ≤ 1 := by
    by_cases hij : i = j
    · subst j
      simp [v]
    · have hsum : ∑ k, v k ^ 2 = x i ^ 2 + x j ^ 2 := by
        dsimp only [v, Pi.sub_apply, Pi.single_apply]
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [Pi.single_apply, hij]
      rw [hsum, ← hxnorm]
      have hpairsum : ∑ k ∈ ({i, j} : Finset (Fin n)), x k ^ 2 =
          x i ^ 2 + x j ^ 2 := by simp [hij]
      rw [← hpairsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (show {i, j} ⊆ (Finset.univ : Finset (Fin n)) by simp)
        (fun k _hk _hnot ↦ sq_nonneg (x k))
  have hvorth : ∑ k, x k * v k = 0 := by
    dsimp only [v, Pi.sub_apply, Pi.single_apply]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp [Pi.single_apply]
    ring
  have hbound := sphere_tangent_directionalDeriv_le_bernstein
    hn P hPdeg x v hxnorm hvnorm hvorth
  rw [show v = Pi.single j (x i) - Pi.single i (x j) by rfl,
    directionalDeriv_coordinateRotation] at hbound
  exact hbound


/-- A uniform first-rotation estimate for sphere polynomials of ambient degree
at most `D`.  This is the precise analytic input needed to unfold the
recursive rotational norm. -/
def SphereFirstRotationBound (n D : ℕ) (K : ℝ) : Prop :=
  ∀ (P : MvPolynomial (Fin n) ℝ), P.totalDegree ≤ D →
    ∀ i j : Fin n,
      sphereSupNorm (rotationDeriv i j P) ≤ K * sphereSupNorm P

/-- A convenient name for the explicit coarse constant obtained from the repository’s center
Bernstein inequality after splitting the great-circle restriction into its even and odd parts. -/
def SphereBernsteinRotationBound (n D : ℕ) : Prop :=
  SphereFirstRotationBound n D (10 * (D : ℝ))

/-- The even/odd great-circle argument proves the uniform first-rotation
bound required by the recursive C6 estimate. -/
theorem sphereBernsteinRotationBound {n D : ℕ} (hn : 0 < n) :
    SphereBernsteinRotationBound n D := by
  intro P hPdeg i j
  exact sphereSupNorm_rotationDeriv_le_bernstein hn P hPdeg i j


/-- A first-rotation estimate propagates through every level of the recursive
rotational norm.  The factor `n²` is exactly the number of ordered coordinate
rotation pairs occurring at each recursive step. -/
theorem sphereRotNorm_le_pow_of_firstRotationBound
    {n D : ℕ} (hn : 0 < n) {K : ℝ} (hK : 0 ≤ K)
    (hrotation : SphereFirstRotationBound n D K)
    (k : ℕ) (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ D) :
    sphereRotNorm k P ≤
      (1 + (n : ℝ) ^ 2 * K) ^ k * sphereSupNorm P := by
  have hfactor : 0 ≤ 1 + (n : ℝ) ^ 2 * K := by positivity
  induction k generalizing P with
  | zero =>
      simp [sphereRotNorm]
  | succ k ih =>
      rw [sphereRotNorm]
      calc
        sphereRotNorm k P +
              ∑ i : Fin n, ∑ j : Fin n, sphereRotNorm k (rotationDeriv i j P)
            ≤ (1 + (n : ℝ) ^ 2 * K) ^ k * sphereSupNorm P +
              ∑ i : Fin n, ∑ j : Fin n,
                (1 + (n : ℝ) ^ 2 * K) ^ k *
                  sphereSupNorm (rotationDeriv i j P) := by
            apply add_le_add (ih P hPdeg)
            apply Finset.sum_le_sum
            intro i _hi
            apply Finset.sum_le_sum
            intro j _hj
            exact ih (rotationDeriv i j P)
              ((rotationDeriv_totalDegree_le i j P).trans hPdeg)
        _ ≤ (1 + (n : ℝ) ^ 2 * K) ^ k * sphereSupNorm P +
              ∑ _i : Fin n, ∑ _j : Fin n,
                (1 + (n : ℝ) ^ 2 * K) ^ k *
                  (K * sphereSupNorm P) := by
            apply add_le_add (le_refl _)
            apply Finset.sum_le_sum
            intro i _hi
            apply Finset.sum_le_sum
            intro j _hj
            exact mul_le_mul_of_nonneg_left (hrotation P hPdeg i j)
              (pow_nonneg hfactor k)
        _ = (1 + (n : ℝ) ^ 2 * K) ^ (k + 1) * sphereSupNorm P := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            rw [pow_succ]
            ring

/-- Six recursive rotations cost the sixth power of the one-step factor. -/
theorem sphereC6Norm_le_of_firstRotationBound
    {n D : ℕ} (hn : 0 < n) {K : ℝ} (hK : 0 ≤ K)
    (hrotation : SphereFirstRotationBound n D K)
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ D) :
    sphereC6Norm P ≤
      (1 + (n : ℝ) ^ 2 * K) ^ 6 * sphereSupNorm P := by
  exact sphereRotNorm_le_pow_of_firstRotationBound hn hK hrotation 6 P hPdeg

/-- The proved first-rotation Bernstein factor `10D` yields an explicit
degree-six bound. -/
theorem sphereC6Norm_le_of_bernsteinRotationBound
    {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (hrotation : SphereBernsteinRotationBound n D)
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ D) :
    sphereC6Norm P ≤
      (1 + 10 * (n : ℝ) ^ 2) ^ 6 * (D : ℝ) ^ 6 * sphereSupNorm P := by
  have hraw := sphereC6Norm_le_of_firstRotationBound hn
    (K := 10 * (D : ℝ)) (by positivity) hrotation P hPdeg
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hbase : 1 + (n : ℝ) ^ 2 * (10 * (D : ℝ)) ≤
      (1 + 10 * (n : ℝ) ^ 2) * (D : ℝ) := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hpow :
      (1 + (n : ℝ) ^ 2 * (10 * (D : ℝ))) ^ 6 ≤
        ((1 + 10 * (n : ℝ) ^ 2) * (D : ℝ)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hbase 6
  calc
    sphereC6Norm P ≤
        (1 + (n : ℝ) ^ 2 * (10 * (D : ℝ))) ^ 6 * sphereSupNorm P := hraw
    _ ≤ ((1 + 10 * (n : ℝ) ^ 2) * (D : ℝ)) ^ 6 * sphereSupNorm P :=
      mul_le_mul_of_nonneg_right hpow (sphereSupNorm_nonneg hn P)
    _ = (1 + 10 * (n : ℝ) ^ 2) ^ 6 * (D : ℝ) ^ 6 * sphereSupNorm P := by
      rw [mul_pow]

/-- The explicit dimension-only constant obtained after substituting the
degree-`2n+1` polynomial cube map into six rotational derivatives. -/
def cubeSphereC6DimensionConstant (n : ℕ) : ℝ :=
  (1 + 10 * ((2 * n + 1 : ℕ) : ℝ) ^ 2) ^ 6 *
    ((2 * n + 1 : ℕ) : ℝ) ^ 6

theorem cubeSphereC6DimensionConstant_pos (n : ℕ) :
    0 < cubeSphereC6DimensionConstant n := by
  unfold cubeSphereC6DimensionConstant
  positivity

/-- Conditional explicit lift comparison.  All algebraic and degree
propagation is discharged here; the remaining input is exactly the spherical
first-rotation Bernstein inequality in ambient dimension `2n+1`. -/
theorem cubeSphereC6Norm_le_of_bernsteinRotationBound
    {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ)
    (hrotation : SphereBernsteinRotationBound (2 * n + 1)
      ((2 * n + 1) * max p.totalDegree 1)) :
    cubeSphereC6Norm n p ≤
      cubeSphereC6DimensionConstant n *
        ((max p.totalDegree 1 : ℕ) : ℝ) ^ 6 *
          sphereSupNorm (cubeSphereLift n p) := by
  let e : ℕ := max p.totalDegree 1
  let D : ℕ := (2 * n + 1) * e
  have he : 1 ≤ e := by exact le_max_right _ _
  have hD : 1 ≤ D := by
    calc
      1 = 1 * 1 := by omega
      _ ≤ (2 * n + 1) * e := Nat.mul_le_mul (by omega) he
      _ = D := by rfl
  have hdeg : (cubeSphereLift n p).totalDegree ≤ D := by
    exact (cubeSphereLift_totalDegree_le n p).trans
      (Nat.mul_le_mul_left (2 * n + 1) (le_max_left _ _))
  have hmain := sphereC6Norm_le_of_bernsteinRotationBound
    (n := 2 * n + 1) (D := D) (by omega) hD hrotation
    (cubeSphereLift n p) hdeg
  change sphereC6Norm (cubeSphereLift n p) ≤ _
  calc
    sphereC6Norm (cubeSphereLift n p) ≤
        (1 + 10 * ((2 * n + 1 : ℕ) : ℝ) ^ 2) ^ 6 *
          (D : ℝ) ^ 6 * sphereSupNorm (cubeSphereLift n p) := hmain
    _ = cubeSphereC6DimensionConstant n * (e : ℝ) ^ 6 *
          sphereSupNorm (cubeSphereLift n p) := by
      simp only [D, cubeSphereC6DimensionConstant, Nat.cast_mul]
      rw [mul_pow]
      ring
    _ = cubeSphereC6DimensionConstant n *
          ((max p.totalDegree 1 : ℕ) : ℝ) ^ 6 *
            sphereSupNorm (cubeSphereLift n p) := by rfl

/-- Centered, bounded-degree consequence of the conditional lift comparison.
It already has the exact public cube oscillation and degree-six interface
needed by the general hierarchy theorem. -/
theorem cubeSphereC6Norm_centered_le_of_bernsteinRotationBound
    {n d : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ)
    (hpdeg : p.totalDegree ≤ d)
    (hrotation : SphereBernsteinRotationBound (2 * n + 1)
      ((2 * n + 1) * max d 1)) :
    cubeSphereC6Norm n (p - MvPolynomial.C (polyMin p)) ≤
      cubeSphereC6DimensionConstant n *
        ((max d 1 : ℕ) : ℝ) ^ 6 * (polyMax p - polyMin p) := by
  let q := p - MvPolynomial.C (polyMin p)
  let D : ℕ := (2 * n + 1) * max d 1
  have hqdeg : q.totalDegree ≤ d := centerAtPolyMin_totalDegree_le_of_le hpdeg
  have hD : 1 ≤ D := by
    calc
      1 = 1 * 1 := by omega
      _ ≤ (2 * n + 1) * max d 1 :=
        Nat.mul_le_mul (by omega) (le_max_right _ _)
      _ = D := by rfl
  have hliftdeg : (cubeSphereLift n q).totalDegree ≤ D := by
    exact (cubeSphereLift_totalDegree_le n q).trans
      (Nat.mul_le_mul_left (2 * n + 1) (hqdeg.trans (le_max_left _ _)))
  have hmain := sphereC6Norm_le_of_bernsteinRotationBound
    (n := 2 * n + 1) (D := D) (by omega) hD hrotation
    (cubeSphereLift n q) hliftdeg
  change sphereC6Norm (cubeSphereLift n q) ≤ _
  calc
    sphereC6Norm (cubeSphereLift n q) ≤
        (1 + 10 * ((2 * n + 1 : ℕ) : ℝ) ^ 2) ^ 6 *
          (D : ℝ) ^ 6 * sphereSupNorm (cubeSphereLift n q) := hmain
    _ = cubeSphereC6DimensionConstant n * ((max d 1 : ℕ) : ℝ) ^ 6 *
          polySupNorm q := by
      rw [sphereSupNorm_cubeSphereLift hn q]
      simp only [D, cubeSphereC6DimensionConstant, Nat.cast_mul]
      rw [mul_pow]
      ring
    _ = cubeSphereC6DimensionConstant n * ((max d 1 : ℕ) : ℝ) ^ 6 *
          (polyMax p - polyMin p) := by
      rw [show q = p - MvPolynomial.C (polyMin p) by rfl,
        polySupNorm_centerAtPolyMin_eq]



/-- Explicit degree-six comparison between the rotational C6 norm and the
sphere restriction sup norm. -/
theorem sphereC6Norm_le_degree_six
    {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ D) :
    sphereC6Norm P ≤
      (1 + 10 * (n : ℝ) ^ 2) ^ 6 * (D : ℝ) ^ 6 * sphereSupNorm P := by
  exact sphereC6Norm_le_of_bernsteinRotationBound hn hD
    (sphereBernsteinRotationBound hn) P hPdeg

/-- Uniform explicit degree-six regularity estimate for every lifted cube
polynomial.  The constant depends only on the cube dimension. -/
theorem cubeSphereC6Norm_le
    {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    cubeSphereC6Norm n p ≤
      cubeSphereC6DimensionConstant n *
        ((max p.totalDegree 1 : ℕ) : ℝ) ^ 6 *
          sphereSupNorm (cubeSphereLift n p) := by
  exact cubeSphereC6Norm_le_of_bernsteinRotationBound hn p
    (sphereBernsteinRotationBound (by omega : 0 < 2 * n + 1))

/-- Centering at the cube minimum converts the explicit lift estimate into
the oscillation form used by the general Schmüdgen and Putinar rates. -/
theorem cubeSphereC6Norm_centered_le
    {n d : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ)
    (hpdeg : p.totalDegree ≤ d) :
    cubeSphereC6Norm n (p - MvPolynomial.C (polyMin p)) ≤
      cubeSphereC6DimensionConstant n *
        ((max d 1 : ℕ) : ℝ) ^ 6 * (polyMax p - polyMin p) := by
  exact cubeSphereC6Norm_centered_le_of_bernsteinRotationBound hn p hpdeg
    (sphereBernsteinRotationBound (by omega : 0 < 2 * n + 1))


end QuarticConvergence
end OptimalConvergenceRates

end
end
