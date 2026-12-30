-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G04
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OptimalConvergenceRates.BasicNotions.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Order.Interval.Set.Infinite

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Measure
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Kernel/Measure.lean

  Normalized Haar measure on the Euclidean unit sphere.
-/






open Set Metric MeasureTheory
open scoped Pointwise
open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The metric unit sphere in the Euclidean coordinate space of dimension n. -/
abbrev euclideanUnitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The canonical measurable structure used for Haar measure on Euclidean
coordinate space. Naming the instance locally keeps downstream declarations
stable while agreeing definitionally with mathlib's `WithLp` volume API. -/
noncomputable instance sphereEuclideanMeasurableSpace (n : ℕ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  WithLp.measurableSpace 2 (Fin n → ℝ)

instance sphereEuclideanBorelSpace (n : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin n)) :=
  PiLp.borelSpace 2

/-- Haar surface measure normalized to have total mass one. -/
noncomputable def normalizedEuclideanSphereMeasure (n : ℕ) :
    Measure (euclideanUnitSphere n) :=
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  (μ Set.univ)⁻¹ • μ

/-- The normalized surface mass of a measurable sphere set is the ambient
volume of its radial cone, times the explicit fixed normalization factor. -/
theorem normalizedEuclideanSphereMeasure_apply {n : ℕ}
    {s : Set (euclideanUnitSphere n)} (hs : MeasurableSet s) :
    normalizedEuclideanSphereMeasure n s =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ *
        ((n : ENNReal) *
          volume (Set.Ioo (0 : ℝ) 1 •
            ((↑) '' s : Set (EuclideanSpace ℝ (Fin n))))) := by
  rw [normalizedEuclideanSphereMeasure]
  rw [Measure.smul_apply]
  rw [Measure.toSphere_apply' _ hs]
  simp only [smul_eq_mul]
  congr 2
  norm_cast
  exact finrank_euclideanSpace_fin

/-- Real-valued form of the normalized radial-cone formula. -/
theorem normalizedEuclideanSphereMeasure_real_apply {n : ℕ}
    {s : Set (euclideanUnitSphere n)} (hs : MeasurableSet s) :
    (normalizedEuclideanSphereMeasure n).real s =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹.toReal *
        (n : ℝ) *
          volume.real (Set.Ioo (0 : ℝ) 1 •
            ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [MeasureTheory.measureReal_def]
  rw [normalizedEuclideanSphereMeasure_apply hs]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [ENNReal.toReal_natCast]
  rw [MeasureTheory.measureReal_def]
  ring

/-- A radial cone over a measurable subset of the Euclidean unit sphere is
measurable in the ambient Euclidean space. -/
theorem measurableSet_radialCone {n : ℕ}
    {s : Set (euclideanUnitSphere n)} (hs : MeasurableSet s) :
    MeasurableSet ((Set.Ioo (0 : ℝ) 1) • ((↑) '' s :
      Set (EuclideanSpace ℝ (Fin n)))) := by
  let r : Set.Ioi (0 : ℝ) := ⟨1, Set.mem_Ioi.mpr one_pos⟩
  have hsprod : MeasurableSet (s ×ˢ Set.Iio r) :=
    hs.prod measurableSet_Iio
  have hset :
      (((↑) : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
        EuclideanSpace ℝ (Fin n)) ''
          ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))) ⁻¹'
            (s ×ˢ Set.Iio r))) = Set.Ioo (0 : ℝ) 1 • ((↑) '' s) := by
    dsimp [r]
    rw [← image2_smul, image2_image_right, ← Homeomorph.image_symm,
      image_image, ← image_subtype_val_Ioi_Iio
        (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)), image2_image_left,
      image2_swap, ← image_prod]
    rfl
  rw [← hset]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).measurable hsprod)
/-- A Euclidean linear isometry restricts to the metric unit sphere. -/
noncomputable def euclideanUnitSphereMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    euclideanUnitSphere n → euclideanUnitSphere n :=
  fun y ↦ ⟨L y.1, by
    rw [Metric.mem_sphere, dist_zero_right, L.norm_map]
    simp⟩

/-- The restriction of a Euclidean linear isometry to the unit sphere is a
homeomorphism, with inverse induced by the inverse linear isometry. -/
noncomputable def euclideanUnitSphereMapHomeomorph {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    euclideanUnitSphere n ≃ₜ euclideanUnitSphere n where
  toEquiv :=
    { toFun := euclideanUnitSphereMap L
      invFun := euclideanUnitSphereMap L.symm
      left_inv := fun y ↦ by
        apply Subtype.ext
        exact L.symm_apply_apply y.1
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact L.apply_symm_apply y.1 }
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact L.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact L.symm.continuous.comp continuous_subtype_val

/-- `Measure.toSphere` is invariant under every Euclidean linear isometry. -/
theorem euclideanUnitSphereMap_measurePreserving_toSphere {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (euclideanUnitSphereMap L)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let T := euclideanUnitSphereMap L
  have hTmeas : Measurable T := (euclideanUnitSphereMapHomeomorph L).measurable
  refine ⟨hTmeas, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hTmeas hs,
    Measure.toSphere_apply' _ (hs.preimage hTmeas),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hcone : MeasurableSet
      (Set.Ioo (0 : ℝ) 1 • ((↑) '' s :
        Set (EuclideanSpace ℝ (Fin n)))) :=
    measurableSet_radialCone hs
  have hpre :
      Set.Ioo (0 : ℝ) 1 •
          ((↑) '' (T ⁻¹' s) : Set (EuclideanSpace ℝ (Fin n))) =
        L ⁻¹' (Set.Ioo (0 : ℝ) 1 •
          ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))) := by
    ext z
    constructor
    · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
      change L (a • y.1) ∈
        Set.Ioo (0 : ℝ) 1 •
          ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))
      rw [L.map_smul]
      exact ⟨a, ha, (T y).1, ⟨T y, hy, rfl⟩, rfl⟩
    · intro hz
      change L z ∈ Set.Ioo (0 : ℝ) 1 •
        ((↑) '' s : Set (EuclideanSpace ℝ (Fin n))) at hz
      rcases hz with ⟨a, ha, _, ⟨y, hy, rfl⟩, hay⟩
      refine ⟨a, ha, (euclideanUnitSphereMap L.symm y).1, ?_, ?_⟩
      · refine ⟨euclideanUnitSphereMap L.symm y, ?_, rfl⟩
        change euclideanUnitSphereMap L
          (euclideanUnitSphereMap L.symm y) ∈ s
        have hcancel : euclideanUnitSphereMap L
            (euclideanUnitSphereMap L.symm y) = y := by
          apply Subtype.ext
          exact L.apply_symm_apply y.1
        rw [hcancel]
        exact hy
      · change a • L.symm y.1 = z
        calc
          a • L.symm y.1 = L.symm (a • y.1) :=
            (L.symm.map_smul a y.1).symm
          _ = L.symm (L z) := congrArg L.symm hay
          _ = z := L.symm_apply_apply z
  rw [hpre]
  calc
    volume (L ⁻¹' (Set.Ioo (0 : ℝ) 1 •
        ((↑) '' s : Set (EuclideanSpace ℝ (Fin n))))) =
        Measure.map L volume (Set.Ioo (0 : ℝ) 1 •
          ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [Measure.map_apply L.continuous.measurable hcone]
    _ = volume (Set.Ioo (0 : ℝ) 1 •
        ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))) :=
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦
        μ (Set.Ioo (0 : ℝ) 1 •
          ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))))
        L.measurePreserving.map_eq

/-- Normalized Euclidean sphere measure is invariant under every Euclidean
linear isometry. -/
theorem euclideanUnitSphereMap_measurePreserving {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (euclideanUnitSphereMap L)
      (normalizedEuclideanSphereMeasure n)
      (normalizedEuclideanSphereMeasure n) := by
  have h := euclideanUnitSphereMap_measurePreserving_toSphere L
  refine ⟨h.measurable, ?_⟩
  rw [normalizedEuclideanSphereMeasure, Measure.map_smul,
    h.map_eq]

/-- Normalization preserves positivity on nonempty open subsets of the
Euclidean unit sphere. -/
theorem normalizedEuclideanSphereMeasure_isOpenPosMeasure (n : ℕ) :
    Measure.IsOpenPosMeasure (normalizedEuclideanSphereMeasure n) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  letI : Measure.IsOpenPosMeasure μ := inferInstance
  change Measure.IsOpenPosMeasure ((μ Set.univ)⁻¹ • μ)
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ)

/-- In positive dimension the normalized surface measure is a probability
measure. -/
theorem normalizedEuclideanSphereMeasure_isProbability
    (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (normalizedEuclideanSphereMeasure n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hμ : μ ≠ 0 := Measure.toSphere_ne_zero volume
  letI : NeZero μ := ⟨hμ⟩
  change IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ)
  infer_instance

@[simp] theorem normalizedEuclideanSphereMeasure_apply_univ
    (n : ℕ) (hn : 0 < n) :
    normalizedEuclideanSphereMeasure n Set.univ = 1 := by
  letI : IsProbabilityMeasure (normalizedEuclideanSphereMeasure n) :=
    normalizedEuclideanSphereMeasure_isProbability n hn
  exact measure_univ

/-- Forgetting the Euclidean wrapper gives the coordinate vector used by the
repository's polynomial definitions. -/
def euclideanSphereCoordinates {n : ℕ}
    (x : euclideanUnitSphere n) : Fin n → ℝ := fun i ↦ x.1 i

/-- Euclidean metric unit vectors satisfy the repository's algebraic sphere
equation. -/
theorem euclideanSphereCoordinates_mem_sphereSet {n : ℕ}
    (x : euclideanUnitSphere n) :
    euclideanSphereCoordinates x ∈ sphereSet n := by
  have hxnorm : ‖x.1‖ = 1 := by
    have hx := x.2
    simp only [Metric.mem_sphere, dist_zero_right] at hx
    exact hx
  have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) x.1
  rw [hxnorm] at hsq
  simp only [one_pow] at hsq
  simp only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
    Set.mem_setOf_eq, euclideanSphereCoordinates]
  simpa [Real.norm_eq_abs, sq_abs, euclideanSphereCoordinates] using hsq.symm

/-- An algebraic sphere point regarded as a Euclidean unit vector. -/
noncomputable def sphereSetEuclideanCoordinates {n : ℕ}
    (x : sphereSet n) : euclideanUnitSphere n := by
  let z : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm x.1
  have hsum : ∑ i, x.1 i ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic] using x.2
  have hzsq : ‖z‖ ^ 2 = 1 := by
    calc
      ‖z‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) z
      _ = ∑ i, x.1 i ^ 2 := by
        simp [z, Real.norm_eq_abs, sq_abs]
      _ = 1 := hsum
  refine ⟨z, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg z]

/-- The coordinate north pole as a point of mathlib's Euclidean unit sphere. -/
noncomputable def euclideanSphereNorthPole {n : ℕ} (hn : 0 < n) :
    euclideanUnitSphere n :=
  sphereSetEuclideanCoordinates (sphereNorthPolePoint hn)

/-- Coordinates of the Euclidean north pole. -/
@[simp] theorem euclideanSphereNorthPole_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (euclideanSphereNorthPole hn).1 i =
      if i = ⟨0, hn⟩ then 1 else 0 := by
  simp [euclideanSphereNorthPole, sphereSetEuclideanCoordinates,
    sphereNorthPolePoint, sphereNorthPole]

/-- The metric Euclidean sphere and the repository's algebraic sphere have the
same points in coordinates. -/
noncomputable def euclideanSphereEquivSphereSet (n : ℕ) :
    euclideanUnitSphere n ≃ sphereSet n where
  toFun x := ⟨euclideanSphereCoordinates x,
    euclideanSphereCoordinates_mem_sphereSet x⟩
  invFun := sphereSetEuclideanCoordinates
  left_inv x := by
    apply Subtype.ext
    ext i
    rfl
  right_inv x := by
    apply Subtype.ext
    ext i
    rfl

/-- The coordinate equivalence is a homeomorphism for the Euclidean and finite
product topologies. -/
noncomputable def euclideanSphereHomeomorphSphereSet (n : ℕ) :
    euclideanUnitSphere n ≃ₜ sphereSet n where
  toEquiv := euclideanSphereEquivSphereSet n
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun x : euclideanUnitSphere n ↦
      (EuclideanSpace.equiv (Fin n) ℝ) x.1)
    exact (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun x : sphereSet n ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm x.1)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp continuous_subtype_val

/-- The normalized Haar surface measure transported to the exact algebraic
sphere subtype used throughout the repository's SOS hierarchy. -/
noncomputable def normalizedSphereMeasure (n : ℕ) : Measure (sphereSet n) :=
  Measure.map (euclideanSphereHomeomorphSphereSet n)
    (normalizedEuclideanSphereMeasure n)

/-- Conjugating a Euclidean linear isometry by the coordinate homeomorphism
gives a homeomorphism of the repository's algebraic sphere. -/
noncomputable def sphereSetLinearIsometryHomeomorph {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    sphereSet n ≃ₜ sphereSet n :=
  (euclideanSphereHomeomorphSphereSet n).symm.trans
    ((euclideanUnitSphereMapHomeomorph L).trans
      (euclideanSphereHomeomorphSphereSet n))

/-- The normalized measure on the algebraic sphere is invariant under every
Euclidean linear isometry, after transport through coordinates. -/
theorem sphereSetLinearIsometry_measurePreserving {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (sphereSetLinearIsometryHomeomorph L)
      (normalizedSphereMeasure n) (normalizedSphereMeasure n) := by
  let H := euclideanSphereHomeomorphSphereSet n
  let T := euclideanUnitSphereMap L
  let R := sphereSetLinearIsometryHomeomorph L
  have hT := euclideanUnitSphereMap_measurePreserving L
  have hHmeas : Measurable H := (euclideanSphereHomeomorphSphereSet n).measurable
  have hRmeas : Measurable R := (sphereSetLinearIsometryHomeomorph L).measurable
  refine ⟨hRmeas, ?_⟩
  change Measure.map R (Measure.map H (normalizedEuclideanSphereMeasure n)) =
    Measure.map H (normalizedEuclideanSphereMeasure n)
  rw [Measure.map_map hRmeas hHmeas]
  have hcomp : R ∘ H = H ∘ T := by
    rfl
  rw [hcomp, ← Measure.map_map hHmeas hT.measurable, hT.map_eq]
/-- Transport through the coordinate homeomorphism preserves positivity on
nonempty open subsets of the algebraic sphere. -/
theorem normalizedSphereMeasure_isOpenPosMeasure (n : ℕ) :
    Measure.IsOpenPosMeasure (normalizedSphereMeasure n) := by
  letI : Measure.IsOpenPosMeasure (normalizedEuclideanSphereMeasure n) :=
    normalizedEuclideanSphereMeasure_isOpenPosMeasure n
  exact (euclideanSphereHomeomorphSphereSet n).continuous.isOpenPosMeasure_map
    (euclideanSphereHomeomorphSphereSet n).surjective

/-- In positive dimension, the transported algebraic-sphere measure is a
probability measure. -/
theorem normalizedSphereMeasure_isProbability (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (normalizedSphereMeasure n) := by
  letI : IsProbabilityMeasure (normalizedEuclideanSphereMeasure n) :=
    normalizedEuclideanSphereMeasure_isProbability n hn
  change IsProbabilityMeasure
    (Measure.map (euclideanSphereHomeomorphSphereSet n)
      (normalizedEuclideanSphereMeasure n))
  exact Measure.isProbabilityMeasure_map (euclideanSphereHomeomorphSphereSet n).measurable.aemeasurable

@[simp] theorem normalizedSphereMeasure_apply_univ (n : ℕ) (hn : 0 < n) :
    normalizedSphereMeasure n Set.univ = 1 := by
  letI : IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n hn
  exact measure_univ

/-- Polynomial evaluation is integrable against normalized surface measure.
This packages the compactness/continuity argument used by all moment maps. -/
theorem integrable_eval_normalizedSphereMeasure {n : ℕ} (hn : 0 < n)
    (q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : sphereSet n ↦ MvPolynomial.eval x.1 q)
      (normalizedSphereMeasure n) := by
  letI : CompactSpace (sphereSet n) :=
    isCompact_iff_compactSpace.mp sphereSet_compact
  letI : IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n hn
  apply Continuous.integrable_of_hasCompactSupport
  · exact (MvPolynomial.continuous_eval q).comp continuous_subtype_val
  · exact isCompact_univ.of_isClosed_subset
      (isClosed_tsupport
        (fun x : sphereSet n ↦ MvPolynomial.eval x.1 q))
      (subset_univ _)

theorem normalizedSphereMeasure_ne_zero (n : ℕ) (hn : 0 < n) :
    normalizedSphereMeasure n ≠ 0 := by
  letI : IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n hn
  exact IsProbabilityMeasure.ne_zero _

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.Chebyshev.Chebyshev
section
/-
  OptimalConvergenceRates/Chebyshev/Chebyshev.lean

  Univariate and multivariate Chebyshev polynomials, coefficients, orthogonality, and Parseval identities.
-/












open MvPolynomial Finset Polynomial MeasureTheory

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-! ## Univariate Chebyshev polynomials -/

/-- Chebyshev polynomial of the first kind, defined by recurrence:
    T_0(x) = 1, T_1(x) = x, T_{n+2}(x) = 2x·T_{n+1}(x) - T_n(x)
    (see https://en.wikipedia.org/wiki/Chebyshev_polynomials) -/
noncomputable def chebyshevT : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebyshevT (n + 1) - chebyshevT n

@[simp] theorem chebyshevT_zero : chebyshevT 0 = 1 := rfl
@[simp] theorem chebyshevT_one : chebyshevT 1 = Polynomial.X := rfl
theorem chebyshevT_succ_succ (n : ℕ) :
    chebyshevT (n + 2) = 2 * Polynomial.X * chebyshevT (n + 1) - chebyshevT n := rfl

/-- Trigonometric characterization: T_k(cos θ) = cos(kθ).
    Proof by strong induction using cos addition formulas. -/
theorem chebyshevT_cos (k : ℕ) (θ : ℝ) :
    (chebyshevT k).eval (Real.cos θ) = Real.cos (k * θ) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebyshevT_zero, Real.cos_zero]
    | 1 => simp [chebyshevT_one]
    | k + 2 =>
      rw [chebyshevT_succ_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hcast1 : (↑(k + 1) : ℝ) = ↑k + 1 := by push_cast; ring
      have hcast2 : (↑(k + 2) : ℝ) = ↑k + 2 := by push_cast; ring
      rw [hcast1, hcast2]
      have h1 := Real.cos_add θ ((↑k + 1) * θ)
      have h2 := Real.cos_sub θ ((↑k + 1) * θ)
      have heq1 : θ + (↑k + 1) * θ = (↑k + 2) * θ := by ring
      have heq2 : θ - (↑k + 1) * θ = -((↑k : ℝ) * θ) := by ring
      rw [heq1] at h1; rw [heq2, Real.cos_neg] at h2
      linarith

/-- T_k(1) = 1 for all k -/
theorem chebyshevT_eval_one (k : ℕ) : (chebyshevT k).eval 1 = 1 := by
  have h := chebyshevT_cos k 0
  simp only [Real.cos_zero, mul_zero] at h
  exact h

/-- |T_k(x)| ≤ 1 for x ∈ [-1, 1] -/
theorem chebyshevT_abs_le_one (k : ℕ) (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(chebyshevT k).eval x| ≤ 1 := by
  rw [(Real.cos_arccos hx1 hx2).symm]
  rw [chebyshevT_cos]
  exact Real.abs_cos_le_one _

/-! ## Degree and leading coefficient of Chebyshev polynomials -/

private theorem chebyshevT_ne_zero (k : ℕ) : chebyshevT k ≠ 0 := by
  intro h; have := chebyshevT_eval_one k
  rw [h, Polynomial.eval_zero] at this; linarith

private lemma two_poly_ne_zero : (2 : Polynomial ℝ) ≠ 0 := by
  intro h; have : (2 : Polynomial ℝ).eval 0 = (0 : Polynomial ℝ).eval 0 := by rw [h]
  simp at this

private lemma two_X_ne_zero : (2 * Polynomial.X : Polynomial ℝ) ≠ 0 :=
  mul_ne_zero two_poly_ne_zero X_ne_zero

private lemma natDegree_two_X :
    (2 * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
  rw [Polynomial.natDegree_mul two_poly_ne_zero X_ne_zero,
      @Polynomial.natDegree_ofNat _ _ 2 _, Polynomial.natDegree_X]

private lemma leadingCoeff_two_X :
    (2 * Polynomial.X : Polynomial ℝ).leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, mul_one,
      Polynomial.leadingCoeff, @Polynomial.natDegree_ofNat _ _ 2 _]; simp

theorem natDegree_chebyshevT (k : ℕ) : (chebyshevT k).natDegree = k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebyshevT_zero]
    | 1 => simp [chebyshevT_one]
    | k + 2 =>
      rw [chebyshevT_succ_succ]
      have hprod_deg :
          (2 * Polynomial.X * chebyshevT (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul two_X_ne_zero (chebyshevT_ne_zero _),
            natDegree_two_X, ih (k + 1) (by omega)]; omega
      have hlt : (chebyshevT k).natDegree <
          (2 * Polynomial.X * chebyshevT (k + 1)).natDegree := by
        rw [hprod_deg, ih k (by omega)]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hprod_deg]

theorem leadingCoeff_chebyshevT_pos (k : ℕ) :
    0 < (chebyshevT k).leadingCoeff := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebyshevT_zero, Polynomial.leadingCoeff]
    | 1 => simp [chebyshevT_one]
    | k + 2 =>
      rw [chebyshevT_succ_succ]
      have hnat_lt : (chebyshevT k).natDegree <
          (2 * Polynomial.X * chebyshevT (k + 1)).natDegree := by
        rw [Polynomial.natDegree_mul two_X_ne_zero (chebyshevT_ne_zero _),
            natDegree_two_X, natDegree_chebyshevT,
            natDegree_chebyshevT]; omega
      have hdeg_lt : (chebyshevT k).degree <
          (2 * Polynomial.X * chebyshevT (k + 1)).degree :=
        Polynomial.degree_lt_degree hnat_lt
      rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt,
          Polynomial.leadingCoeff_mul, leadingCoeff_two_X]
      exact mul_pos two_pos (ih (k + 1) (by omega))

theorem chebyshevT_mem_degreeLT (k : ℕ) (r : ℕ) (hk : k ≤ r) :
    chebyshevT k ∈ Polynomial.degreeLT ℝ (r + 1) := by
  rw [Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt (Polynomial.degree_le_natDegree)
    (by rw [natDegree_chebyshevT]; exact Nat.cast_lt.mpr (by omega))

/-! ## Chebyshev measure and inner product -/

/-- The univariate Chebyshev measure density: 1/(π√(1-x²)) -/
noncomputable def chebyshevDensity (x : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt (1 - x ^ 2))

/-- The Chebyshev inner product on univariate polynomials, via angular parameterization:
    ⟨f, g⟩ = (1/π) ∫₀^π f(cos θ) g(cos θ) dθ
    Equivalent to ∫_{-1}^{1} f(x)g(x) dx/(π√(1-x²)) by x = cos θ. -/
noncomputable def chebyInner (f g : Polynomial ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
    f.eval (Real.cos θ) * g.eval (Real.cos θ)

/-! ## Relating our chebyshevT to Mathlib's Polynomial.Chebyshev.T -/

/-- Our `chebyshevT k` equals Mathlib's `Polynomial.Chebyshev.T ℝ k`. -/
theorem chebyshevT_eq_T_nat (k : ℕ) :
    chebyshevT k = Polynomial.Chebyshev.T ℝ (k : ℤ) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebyshevT_zero, Polynomial.Chebyshev.T_zero]
    | 1 => simp [chebyshevT_one, Polynomial.Chebyshev.T_one]
    | k + 2 =>
      rw [chebyshevT_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
      have h1 : (↑(k + 2) : ℤ) = (↑k : ℤ) + 2 := by omega
      have h2 : (↑(k + 1) : ℤ) = (↑k : ℤ) + 1 := by omega
      rw [h1, h2, Polynomial.Chebyshev.T_add_two]

/-! ## Orthogonality relations -/

/-- Univariate Chebyshev orthogonality:
    ⟨T_a, T_b⟩ = 0 if a ≠ b, 1 if a=b=0, 1/2 if a=b≠0 -/
theorem chebyshevT_orthogonality (a b : ℕ) :
    chebyInner (chebyshevT a) (chebyshevT b) =
      if a ≠ b then 0
      else if a = 0 then 1
      else 1 / 2 := by
  -- Unfold chebyInner
  unfold chebyInner
  -- Rewrite using chebyshevT_cos to get cos(aθ)cos(bθ)
  simp_rw [chebyshevT_cos]
  -- Rewrite cos(aθ)cos(bθ) using product-to-sum formula via Mathlib's T
  -- Key: ∫₀^π cos(aθ)cos(bθ) dθ = (1/2)(∫₀^π cos((a-b)θ) dθ + ∫₀^π cos((a+b)θ) dθ)
  -- We use Mathlib's Chebyshev orthogonality results indirectly
  -- via: T_k(cos θ) = cos(kθ), and measureT integral = ∫₀^π f(cos θ) dθ
  -- Strategy: relate back to measureT integrals
  have key : ∀ (n m : ℕ),
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (↑n * θ) * Real.cos (↑m * θ) =
      ∫ x, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x *
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x
          ∂Polynomial.Chebyshev.measureT := by
    intro n m
    rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
    congr 1; ext θ
    simp [Polynomial.Chebyshev.T_real_cos]
  rw [key a b]
  -- Now case-split
  by_cases hab : a ≠ b
  · -- a ≠ b: integral = 0
    rw [if_pos hab]
    rw [Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hab,
        mul_zero]
  · push Not at hab; subst hab
    rw [if_neg (not_not.mpr rfl)]
    by_cases ha : a = 0
    · -- a = b = 0: integral = π
      subst ha
      rw [if_pos rfl]
      simp only [Nat.cast_zero] at *
      rw [Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      rw [div_mul_cancel₀ _ (ne_of_gt Real.pi_pos)]
    · -- a = b ≠ 0: integral = π/2
      rw [if_neg ha]
      rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero ha]
      field_simp

/-! ## Multivariate Chebyshev polynomials -/

/-- The multivariate Chebyshev polynomial T_κ(x) = ∏_i T_{κ_i}(x_i).
    Built from our custom univariate Chebyshev polynomials. -/
noncomputable def chebyshevMulti (κ : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, embedUnivariate i (chebyshevT (κ i))

theorem eval_embedUnivariate (i : Fin n) (p : Polynomial ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (embedUnivariate i p) = Polynomial.eval (x i) p := by
  change MvPolynomial.eval x (p.toMvPolynomial i) = Polynomial.eval (x i) p
  exact MvPolynomial.eval_toMvPolynomial x i p

/-- T_κ is bounded by 1 on the hypercube -/
theorem chebyshevMulti_bounded (κ : Fin n → ℕ) (x : Fin n → ℝ)
    (hx : x ∈ Hypercube n) :
    |MvPolynomial.eval x (chebyshevMulti κ)| ≤ 1 := by
  simp only [chebyshevMulti, map_prod]
  rw [abs_prod]
  apply Finset.prod_le_one (fun i _ => abs_nonneg _)
  intro i _
  rw [eval_embedUnivariate]
  have hi : x i ∈ Set.Icc (-1 : ℝ) 1 := hx i trivial
  exact chebyshevT_abs_le_one (κ i) (x i) hi.1 hi.2

/-- T_κ(1,...,1) = 1 for all κ -/
theorem chebyshevMulti_eval_one (κ : Fin n → ℕ) :
    MvPolynomial.eval (fun _ => (1 : ℝ)) (chebyshevMulti κ) = 1 := by
  simp only [chebyshevMulti, map_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [eval_embedUnivariate]
  exact chebyshevT_eval_one (κ i)

/-- Evaluating T_κ at (cos θ₁, ..., cos θ_n) gives ∏ cos(κ_i θ_i). -/
theorem eval_chebyshevMulti_cos {n : ℕ} (κ : Fin n → ℕ) (θ : Fin n → ℝ) :
    MvPolynomial.eval (fun i => Real.cos (θ i)) (chebyshevMulti κ) =
    ∏ i : Fin n, Real.cos (↑(κ i) * θ i) := by
  simp only [chebyshevMulti, map_prod, eval_embedUnivariate, chebyshevT_cos]

/-! ## Multivariate Chebyshev inner product -/

/-- The multivariate Chebyshev inner product as an integral:
    ⟨f, g⟩ = (1/π)^n ∫_{[0,π]^n} f(cos θ) g(cos θ) dθ -/
noncomputable def chebyInnerMulti {n : ℕ}
    (f g : MvPolynomial (Fin n) ℝ) : ℝ :=
  (1 / Real.pi) ^ n *
  ∫ θ : Fin n → ℝ,
    MvPolynomial.eval (fun i => Real.cos (θ i)) f *
    MvPolynomial.eval (fun i => Real.cos (θ i)) g
    ∂(Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc 0 Real.pi)))

/-! ## Hamming weight -/

/-- The Hamming weight w(κ) = |{i : κ_i ≠ 0}| -/
def hammingWeight (κ : Fin n → ℕ) : ℕ :=
  Finset.card (Finset.univ.filter (fun i => κ i ≠ 0))

theorem hammingWeight_le_n (κ : Fin n → ℕ) : hammingWeight κ ≤ n := by
  unfold hammingWeight
  calc Finset.card (Finset.univ.filter (fun i => κ i ≠ 0))
      ≤ Finset.card (Finset.univ : Finset (Fin n)) := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

theorem hammingWeight_zero : hammingWeight (fun (_ : Fin n) => 0) = 0 := by
  simp [hammingWeight]

/-! ## Multi-index set ℕ^n_d -/

/-- The total degree of a multi-index κ : |κ| = ∑ κ_i -/
def multiDegree (κ : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, κ i

/-- The set of multi-indices with total degree ≤ d:
    ℕ^n_d = {κ ∈ ℕ^n : |κ| ≤ d} -/
noncomputable def multiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ => Finset.range (d + 1))).filter
    (fun κ => multiDegree κ ≤ d)

theorem multiIndices_mem_iff {d : ℕ} {κ : Fin n → ℕ} :
    κ ∈ multiIndices n d ↔ multiDegree κ ≤ d ∧ ∀ i, κ i ≤ d := by
  unfold multiIndices
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro ⟨hrange, hdeg⟩
    exact ⟨hdeg, fun i => Nat.lt_succ_iff.mp (hrange i)⟩
  · intro ⟨hdeg, hle⟩
    exact ⟨fun i => Nat.lt_succ_iff.mpr (hle i), hdeg⟩

/-- Upper bound on the cardinality: |ℕ^n_d| ≤ (d+1)^n -/
theorem multiIndices_card_le_pow (n d : ℕ) :
    (multiIndices n d).card ≤ (d + 1) ^ n := by
  unfold multiIndices
  calc (Finset.filter _ _).card
      ≤ (Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1))).card :=
        Finset.card_filter_le _ _
    _ = (d + 1) ^ n := by simp [Fintype.card_piFinset, Finset.card_range]

/-- The key combinatorial inequality: C(n+d, d) ≤ (n+1)^d.
    Proof by double induction on n and d, using Pascal's rule. -/
private theorem choose_add_le_pow : ∀ n d : ℕ, Nat.choose (n + d) d ≤ (n + 1) ^ d := by
  intro n
  induction n with
  | zero => intro d; simp
  | succ n ihn =>
    intro d
    induction d with
    | zero => simp
    | succ d ihd =>
      have hm : n + 1 + (d + 1) = (n + d + 1) + 1 := by omega
      rw [hm, Nat.choose_succ_succ]
      have h2 : n + d + 1 = (n + 1) + d := by omega
      have h3 : n + d + 1 = n + (d + 1) := by omega
      have hfirst : Nat.choose (n + d + 1) d ≤ (n + 2) ^ d := h2 ▸ ihd
      have hsecond : Nat.choose (n + d + 1) (d + 1) ≤ (n + 1) ^ (d + 1) := h3 ▸ ihn (d + 1)
      calc Nat.choose (n + d + 1) d + Nat.choose (n + d + 1) (d + 1)
          ≤ (n + 2) ^ d + (n + 1) ^ (d + 1) :=
            Nat.add_le_add hfirst hsecond
        _ = (n + 2) ^ d + (n + 1) ^ d * (n + 1) := by rw [pow_succ]
        _ ≤ (n + 2) ^ d + (n + 2) ^ d * (n + 1) := by
            apply Nat.add_le_add_left
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
        _ = (n + 2) ^ d * (1 + (n + 1)) := by ring
        _ = (n + 2) ^ d * (n + 2) := by congr 1; omega
        _ = (n + 2) ^ (d + 1) := (pow_succ (n + 2) d).symm

/-- Alternate upper bound: |ℕ^n_d| ≤ (n+1)^d -/
theorem multiIndices_card_le_pow' (n d : ℕ) :
    (multiIndices n d).card ≤ (n + 1) ^ d := by
  let f : (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun κ => Fin.snoc κ (d - multiDegree κ)
  have h_inj : ∀ κ ∈ multiIndices n d,
      f κ ∈ Finset.Nat.antidiagonalTuple (n + 1) d := by
    intro κ hκ
    simp only [f, Finset.Nat.mem_antidiagonalTuple, Fin.sum_snoc]
    have hdeg := (multiIndices_mem_iff.mp hκ).1
    unfold multiDegree at hdeg ⊢
    omega
  have h_inj' : ∀ κ₁ ∈ multiIndices n d, ∀ κ₂ ∈ multiIndices n d,
      f κ₁ = f κ₂ → κ₁ = κ₂ := by
    intro κ₁ _ κ₂ _ h
    funext i
    have := congr_fun h (Fin.castSucc i)
    simp only [f, Fin.snoc_castSucc] at this
    exact this
  have h_card_le : (multiIndices n d).card ≤ (Finset.Nat.antidiagonalTuple (n + 1) d).card :=
    Finset.card_le_card_of_injOn f h_inj h_inj'
  have h_card_anti : (Finset.Nat.antidiagonalTuple (n + 1) d).card =
      Nat.choose (n + d) d := by
    rw [(Finset.piAntidiag_univ_fin_eq_antidiagonalTuple d (n + 1)).symm,
        ← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin (n + 1))) d,
        Finset.card_map]
    rw [Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1; omega
  calc (multiIndices n d).card
      ≤ (Finset.Nat.antidiagonalTuple (n + 1) d).card := h_card_le
    _ = Nat.choose (n + d) d := h_card_anti
    _ ≤ (n + 1) ^ d := choose_add_le_pow n d

/-- The max Hamming weight over ℕ^n_d is at most min(n, d) -/
theorem hammingWeight_le_of_mem {d : ℕ} {κ : Fin n → ℕ}
    (hκ : κ ∈ multiIndices n d) : hammingWeight κ ≤ min n d := by
  apply le_min (hammingWeight_le_n κ)
  have hdeg := (multiIndices_mem_iff.mp hκ).1
  unfold hammingWeight
  set S := Finset.univ.filter (fun i => κ i ≠ 0)
  calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, κ i := Finset.sum_le_sum
          (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i : Fin n, κ i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = multiDegree κ := rfl
      _ ≤ d := hdeg

/-! ## Total degree of chebyshevMulti -/

/-- The total degree of chebyshevMulti κ is at most multiDegree κ. -/
theorem chebyshevMulti_totalDegree_le {n : ℕ} (κ : Fin n → ℕ) :
    (chebyshevMulti κ).totalDegree ≤ multiDegree κ := by
  unfold chebyshevMulti multiDegree
  calc (∏ i, embedUnivariate i (chebyshevT (κ i))).totalDegree
      ≤ ∑ i, (embedUnivariate i (chebyshevT (κ i))).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i, (chebyshevT (κ i)).natDegree :=
        Finset.sum_le_sum (fun i _ => totalDegree_embedUnivariate i _)
    _ = ∑ i, κ i := by simp [natDegree_chebyshevT]

/-! ## Chebyshev expansion

The multivariate Chebyshev polynomials {T_κ : κ ∈ ℕ^n_r} form a basis for
polynomials of total degree ≤ r. The transition matrix from monomials to
Chebyshev polynomials is upper triangular with nonzero diagonal, hence
invertible. We define the Chebyshev coefficient extraction function via
back-substitution and prove its key properties. -/

/-- Back-substitution to extract Chebyshev coefficients from a univariate
    polynomial. `chebyCoeffUni_aux m p k` = coefficient of T_k in the
    Chebyshev expansion of p (peeling from degree m down to 0). -/
noncomputable def chebyCoeffUni_aux : ℕ → Polynomial ℝ → ℕ → ℝ
  | 0, p, 0 => p.coeff 0
  | 0, _, (_ + 1) => 0
  | (m + 1), p, k =>
    let c := p.coeff (m + 1) / (chebyshevT (m + 1)).leadingCoeff
    if k = m + 1 then c
    else chebyCoeffUni_aux m (p - Polynomial.C c * chebyshevT (m + 1)) k

/-- Additivity of the univariate back-substitution. -/
theorem chebyCoeffUni_aux_add (m : ℕ) (p q : Polynomial ℝ) (k : ℕ) :
    chebyCoeffUni_aux m (p + q) k =
    chebyCoeffUni_aux m p k + chebyCoeffUni_aux m q k := by
  induction m generalizing p q k with
  | zero =>
    match k with
    | 0 => simp [chebyCoeffUni_aux, Polynomial.coeff_add]
    | k + 1 => simp [chebyCoeffUni_aux]
  | succ m ih =>
    simp only [chebyCoeffUni_aux]
    split
    · simp [Polynomial.coeff_add, add_div]
    · have : p + q -
          Polynomial.C ((p + q).coeff (m + 1) /
            (chebyshevT (m + 1)).leadingCoeff) * chebyshevT (m + 1) =
        (p - Polynomial.C (p.coeff (m + 1) /
            (chebyshevT (m + 1)).leadingCoeff) * chebyshevT (m + 1)) +
        (q - Polynomial.C (q.coeff (m + 1) /
            (chebyshevT (m + 1)).leadingCoeff) * chebyshevT (m + 1)) := by
        simp [Polynomial.coeff_add, add_div, Polynomial.C_add, add_mul]; ring
      rw [this, ih]

/-- Scalar multiplication for univariate back-substitution. -/
theorem chebyCoeffUni_aux_smul (m : ℕ) (a : ℝ) (p : Polynomial ℝ)
    (k : ℕ) :
    chebyCoeffUni_aux m (Polynomial.C a * p) k =
    a * chebyCoeffUni_aux m p k := by
  induction m generalizing p k with
  | zero =>
    match k with
    | 0 => simp [chebyCoeffUni_aux]
    | k + 1 => simp [chebyCoeffUni_aux, mul_zero]
  | succ m ih =>
    simp only [chebyCoeffUni_aux]
    split
    · simp [Polynomial.coeff_C_mul, mul_div_assoc]
    · have : Polynomial.C a * p -
          Polynomial.C ((Polynomial.C a * p).coeff (m + 1) /
            (chebyshevT (m + 1)).leadingCoeff) * chebyshevT (m + 1) =
        Polynomial.C a * (p -
          Polynomial.C (p.coeff (m + 1) /
            (chebyshevT (m + 1)).leadingCoeff) * chebyshevT (m + 1)) := by
        simp [Polynomial.coeff_C_mul, mul_div_assoc, Polynomial.C_mul,
              mul_sub, mul_assoc]
      rw [this, ih]

/-- `chebyCoeffUni_aux m 0 k = 0` for all k. -/
private theorem chebyCoeffUni_aux_zero (m k : ℕ) :
    chebyCoeffUni_aux m (0 : Polynomial ℝ) k = 0 := by
  induction m generalizing k with
  | zero =>
    match k with
    | 0 => simp [chebyCoeffUni_aux]
    | _ + 1 => rfl
  | succ m ih =>
    simp only [chebyCoeffUni_aux]
    by_cases h : k = m + 1 <;> simp [h, ih k]

/-- Coefficient of T_j at degree m+1 is zero when j < m+1. -/
private theorem chebyshevT_coeff_of_lt (j m : ℕ) (h : j < m + 1) :
    (chebyshevT j).coeff (m + 1) = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_chebyshevT]; omega)

/-- Back-substitution correctly extracts Chebyshev coefficients from T_j. -/
theorem chebyCoeffUni_aux_chebyshevT (m j k : ℕ) (hj : j ≤ m) :
    chebyCoeffUni_aux m (chebyshevT j) k = if j = k then 1 else 0 := by
  revert j k
  induction m with
  | zero =>
    intro j k hj; simp only [Nat.le_zero] at hj; subst hj
    simp only [chebyshevT_zero]
    match k with | 0 => norm_num [chebyCoeffUni_aux] | _ + 1 => rfl
  | succ m ih =>
    intro j k hj
    by_cases hj_le : j ≤ m
    · -- j ≤ m: coeff(T_j, m+1) = 0, remainder = T_j, recurse
      have hcoeff : (chebyshevT j).coeff (m + 1) = 0 :=
        chebyshevT_coeff_of_lt j m (by omega)
      by_cases hk : k = m + 1
      · have : j ≠ m + 1 := by omega
        simp only [chebyCoeffUni_aux, hk, hcoeff]; simp [this]
      · simp only [chebyCoeffUni_aux, hk, hcoeff, zero_div,
            Polynomial.C_0, zero_mul, sub_zero]
        exact ih j k hj_le
    · -- j = m + 1: extract leading coefficient
      have hj_eq : j = m + 1 := by omega
      subst hj_eq
      have h_coeff : (chebyshevT (m + 1)).coeff (m + 1) =
          (chebyshevT (m + 1)).leadingCoeff := by
        simp [Polynomial.leadingCoeff, natDegree_chebyshevT]
      have h_ne : (chebyshevT (m + 1)).leadingCoeff ≠ 0 :=
        ne_of_gt (leadingCoeff_chebyshevT_pos _)
      by_cases hk : k = m + 1
      · subst hk
        simp only [chebyCoeffUni_aux, ite_true, h_coeff]
        exact div_self h_ne
      · have hc_eq : (chebyshevT (m + 1)).coeff (m + 1) /
            (chebyshevT (m + 1)).leadingCoeff = 1 :=
          div_self h_ne ▸ (by rw [h_coeff])
        simp only [chebyCoeffUni_aux, hk, ite_false, hc_eq,
          Polynomial.C_1, one_mul, sub_self]
        have : ¬(m + 1 = k) := fun c => hk c.symm
        simp [this, chebyCoeffUni_aux_zero]

/-- Chebyshev coefficient: extracts the coefficient of T_κ in the
    Chebyshev expansion of a polynomial p. Defined via back-substitution
    on the monomial decomposition of p. -/
noncomputable def chebyCoeff (n r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (κ : Fin n → ℕ) : ℝ :=
  (AddMonoidAlgebra.coeff p).sum fun α c =>
    c * ∏ i : Fin n, chebyCoeffUni_aux r
      (Polynomial.X ^ (α i) : Polynomial ℝ) (κ i)

/-- Additivity of Chebyshev coefficients. -/
theorem chebyCoeff_add {n : ℕ} (r : ℕ) (p q : MvPolynomial (Fin n) ℝ)
    (κ : Fin n → ℕ) :
    chebyCoeff n r (p + q) κ =
      chebyCoeff n r p κ + chebyCoeff n r q κ := by
  simp only [chebyCoeff]
  exact Finsupp.sum_add_index' (fun α => by simp) (fun α _ _ => by ring)

/-- Scalar multiplication: chebyCoeff(C(a) * p, κ) = a * chebyCoeff(p, κ). -/
theorem chebyCoeff_C_mul {n : ℕ} (r : ℕ) (a : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (κ : Fin n → ℕ) :
    chebyCoeff n r (MvPolynomial.C a * p) κ =
      a * chebyCoeff n r p κ := by
  simp only [chebyCoeff, MvPolynomial.C_mul', AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index (fun α => by simp)]
  simp only [Finsupp.sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro α _; ring

/-- `chebyCoeffUni_aux m p k = 0` when `k > m`. -/
theorem chebyCoeffUni_aux_gt (m : ℕ) (p : Polynomial ℝ) (k : ℕ)
    (hk : m < k) : chebyCoeffUni_aux m p k = 0 := by
  induction m generalizing p k with
  | zero =>
    match k, hk with | k + 1, _ => rfl
  | succ m ih =>
    simp only [chebyCoeffUni_aux]
    have hk_ne : k ≠ m + 1 := by omega
    rw [if_neg hk_ne]
    exact ih _ k (by omega)

/-- The remainder `p - C c * T_{m+1}` has `natDegree ≤ m` when `c` cancels the
    leading coefficient. -/
private theorem natDegree_sub_cancel_leading (m : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ m + 1) :
    (p - Polynomial.C (p.coeff (m + 1) / (chebyshevT (m + 1)).leadingCoeff) *
      chebyshevT (m + 1)).natDegree ≤ m := by
  set c := p.coeff (m + 1) / (chebyshevT (m + 1)).leadingCoeff with hc_def
  set q := p - Polynomial.C c * chebyshevT (m + 1) with hq_def
  have h_deg_T : (chebyshevT (m + 1)).natDegree = m + 1 := natDegree_chebyshevT _
  have h_lc_ne : (chebyshevT (m + 1)).leadingCoeff ≠ 0 :=
    ne_of_gt (leadingCoeff_chebyshevT_pos _)
  -- Show all coefficients of q at degree > m are zero
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [hq_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  by_cases hj_eq : j = m + 1
  · subst hj_eq
    -- At degree m+1: c * leadingCoeff(T_{m+1}) = p.coeff(m+1)
    have : (chebyshevT (m + 1)).coeff (m + 1) =
        (chebyshevT (m + 1)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, h_deg_T]
    rw [this, hc_def, div_mul_cancel₀ _ h_lc_ne, sub_self]
  · -- At degree j > m+1: both p and T_{m+1} have zero coefficients
    have hj_gt : j > m + 1 := by omega
    have hp_zero : p.coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hT_zero : (chebyshevT (m + 1)).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h_deg_T]; omega)
    rw [hp_zero, hT_zero, mul_zero, sub_zero]

/-- Univariate reconstruction: any polynomial of `natDegree ≤ m` equals its
    Chebyshev expansion up to degree `m`. -/
private theorem uni_cheby_reconstruction (m : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ m) :
    p = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (chebyCoeffUni_aux m p k) * chebyshevT k := by
  induction m generalizing p with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [chebyCoeffUni_aux, chebyshevT_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
  | succ m ih =>
    set c := p.coeff (m + 1) / (chebyshevT (m + 1)).leadingCoeff with hc_def
    set p' := p - Polynomial.C c * chebyshevT (m + 1) with hp'_def
    have hp'_deg : p'.natDegree ≤ m := natDegree_sub_cancel_leading m p hp
    have ih_p' := ih p' hp'_deg
    -- Key: chebyCoeffUni_aux (m+1) p (m+1) = c
    have h_last : chebyCoeffUni_aux (m + 1) p (m + 1) = c := by
      change (if (m + 1) = (m + 1) then _ else _) = c
      rw [if_pos rfl]
    -- Key: for k ≤ m, chebyCoeffUni_aux (m+1) p k = chebyCoeffUni_aux m p' k
    have h_rest : ∀ k, k ≤ m →
        chebyCoeffUni_aux (m + 1) p k = chebyCoeffUni_aux m p' k := by
      intro k hk
      simp only [chebyCoeffUni_aux]
      rw [if_neg (by omega : k ≠ m + 1)]
    -- Prove RHS = LHS
    -- RHS = ∑ k in range(m+2), C(chebyCoeffUni_aux (m+1) p k) * T_k
    --     = (∑ k in range(m+1), C(chebyCoeffUni_aux (m+1) p k) * T_k) + C(c)*T_{m+1}
    --     = (∑ k in range(m+1), C(chebyCoeffUni_aux m p' k) * T_k) + C(c)*T_{m+1}
    --     = p' + C(c)*T_{m+1} = p
    symm
    calc ∑ k ∈ Finset.range (m + 1 + 1),
          Polynomial.C (chebyCoeffUni_aux (m + 1) p k) * chebyshevT k
        = (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (chebyCoeffUni_aux (m + 1) p k) * chebyshevT k) +
          Polynomial.C (chebyCoeffUni_aux (m + 1) p (m + 1)) * chebyshevT (m + 1) :=
        Finset.sum_range_succ _ _
      _ = (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (chebyCoeffUni_aux m p' k) * chebyshevT k) +
          Polynomial.C c * chebyshevT (m + 1) := by
        congr 1
        · exact Finset.sum_congr rfl fun k hk => by
            rw [h_rest k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        · rw [h_last]
      _ = p' + Polynomial.C c * chebyshevT (m + 1) := by rw [← ih_p']
      _ = p := by simp [hp'_def]

/-- `embedUnivariate i (C a) = MvPolynomial.C a`. -/
private theorem embedUnivariate_C (i : Fin n) (a : ℝ) :
    embedUnivariate i (Polynomial.C a) = MvPolynomial.C a := by
  simp [embedUnivariate, Polynomial.aeval_C]

/-- `embedUnivariate i (X ^ k) = (MvPolynomial.X i) ^ k`. -/
private theorem embedUnivariate_X_pow (i : Fin n) (k : ℕ) :
    embedUnivariate i (Polynomial.X ^ k) = (MvPolynomial.X i) ^ k := by
  simp [embedUnivariate, map_pow, Polynomial.aeval_X]

/-- `natDegree (X ^ a) = a` for univariate polynomials over ℝ. -/
private theorem natDegree_X_pow_real (a : ℕ) :
    (Polynomial.X ^ a : Polynomial ℝ).natDegree = a := by
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]

/-- `chebyCoeffUni_aux m (X^a) k = 0` when `k > a` and `a ≤ m`. -/
theorem chebyCoeffUni_aux_X_pow_gt_deg (m a k : ℕ)
    (ha : a ≤ m) (hk : a < k) :
    chebyCoeffUni_aux m
      (Polynomial.X ^ a : Polynomial ℝ) k = 0 := by
  induction m with
  | zero =>
    interval_cases a
    match k with | k + 1 => rfl
  | succ m ihm =>
    simp only [chebyCoeffUni_aux]
    by_cases hk_eq : k = m + 1
    · -- k = m + 1, and a < k = m + 1, so a ≤ m, coeff(m+1, X^a) = 0
      subst hk_eq
      have : (Polynomial.X ^ a : Polynomial ℝ).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_X_pow_real]; omega)
      simp [this]
    · rw [if_neg hk_eq]
      by_cases ha_le : a ≤ m
      · have hcoeff :
            (Polynomial.X ^ a : Polynomial ℝ).coeff (m + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_X_pow_real]; omega)
        simp only [hcoeff, zero_div, map_zero, zero_mul, sub_zero]
        exact ihm ha_le
      · -- a = m + 1, k > m + 1, k ≠ m + 1, so k > m + 1
        -- The remainder has natDegree ≤ m, and k > m, so result is 0
        have ha_eq : a = m + 1 := by omega
        subst ha_eq
        have hk_gt : k > m := by omega
        exact chebyCoeffUni_aux_gt m _ k hk_gt

/-- If `∑ κ i > ∑ α i` (as functions `Fin n → ℕ`), then `∃ i, κ i > α i`. -/
theorem exists_gt_of_sum_gt {n : ℕ} (α : Fin n →₀ ℕ)
    (κ : Fin n → ℕ)
    (h : (α.sum fun _ e => e) < ∑ i, κ i) :
    ∃ i : Fin n, α i < κ i := by
  by_contra hall
  push Not at hall
  have hle : ∑ i, κ i ≤ ∑ i, (α i : ℕ) :=
    Finset.sum_le_sum (fun i _ => hall i)
  have heq : ∑ i ∈ Finset.univ, (α i : ℕ) = α.sum fun _ e => e := by
    rw [Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => by rwa [Finsupp.mem_support_iff, not_not] at hi)).symm
  omega

/-- chebyCoeff vanishes for multi-indices beyond the polynomial's degree. -/
theorem chebyCoeff_zero_of_degree_lt {n : ℕ} (r : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (κ : Fin n → ℕ)
    (hκ_deg : p.totalDegree < multiDegree κ) :
    chebyCoeff n r p κ = 0 := by
  simp only [chebyCoeff, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro α hα
  have hα_deg : (α.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
  have hsum : (α.sum fun _ e => e) < ∑ i, κ i := by unfold multiDegree at hκ_deg; omega
  have hsum_eq : α.sum (fun _ e => e) = ∑ i : Fin n, α i := by
    rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ α.support)]
    intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
  have ⟨i, hi⟩ : ∃ i : Fin n, α i < κ i := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin n, κ i ≤ ∑ i : Fin n, (α i : ℕ) :=
      Finset.sum_le_sum (fun i _ => hall i)
    omega
  have hzero : chebyCoeffUni_aux r
      (Polynomial.X ^ (α i) : Polynomial ℝ) (κ i) = 0 := by
    by_cases hα_i_le : α i ≤ r
    · exact chebyCoeffUni_aux_X_pow_gt_deg r (α i) (κ i) hα_i_le hi
    · push Not at hα_i_le
      exact chebyCoeffUni_aux_gt r _ (κ i) (by omega)
  have : ∏ j : Fin n, chebyCoeffUni_aux r
      (Polynomial.X ^ (α j) : Polynomial ℝ) (κ j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  simp [this]

/-- Univariate reconstruction applied via embedUnivariate: `X_i^a` can be written
    as a sum of embedded Chebyshev polynomials. -/
private theorem embed_X_pow_cheby_expansion (i : Fin n) (a r : ℕ)
    (ha : a ≤ r) :
    (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ a =
    ∑ k ∈ Finset.range (r + 1),
      MvPolynomial.C (chebyCoeffUni_aux r
        (Polynomial.X ^ a : Polynomial ℝ) k) *
      embedUnivariate i (chebyshevT k) := by
  have hrec := uni_cheby_reconstruction r
    (Polynomial.X ^ a : Polynomial ℝ) (by rw [natDegree_X_pow_real]; exact ha)
  -- Apply embedUnivariate i to both sides
  have := congr_arg (embedUnivariate i) hrec
  rw [embedUnivariate_X_pow, map_sum] at this
  convert this using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, embedUnivariate_C]

/-- Chebyshev expansion: any polynomial of degree ≤ r can be reconstructed
    from its Chebyshev coefficients. -/
theorem chebyshev_expansion {n : ℕ} (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) :
    p = ∑ κ ∈ multiIndices n r,
      MvPolynomial.C (chebyCoeff n r p κ) * chebyshevMulti κ := by
  -- Abbreviation
  set h := fun (a k : ℕ) =>
    chebyCoeffUni_aux r (Polynomial.X ^ a : Polynomial ℝ) k
  -- For α ∈ p.support: each α i ≤ r, and Finsupp.sum ≤ r
  have hα_le_r : ∀ α ∈ p.support, ∀ i : Fin n, α i ≤ r := by
    intro α hα i
    by_cases hαi : (α i : ℕ) = 0
    · omega
    · exact le_trans
        (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hαi))
          (MvPolynomial.le_totalDegree hα)) hp
  have hα_sum_le_r : ∀ α ∈ p.support,
      (α.sum fun _ e => e) ≤ r :=
    fun α hα => le_trans (MvPolynomial.le_totalDegree hα) hp
  -- Key lemma: for each α ∈ p.support,
  -- monomial α (coeff α p) =
  --   ∑ κ ∈ MI, C(coeff α p * ∏ i h(α i)(κ i)) * chebyshevMulti κ
  have monomial_expand :
      ∀ α ∈ p.support,
      MvPolynomial.monomial α (MvPolynomial.coeff α p) =
      ∑ κ ∈ multiIndices n r,
        MvPolynomial.C (MvPolynomial.coeff α p *
          ∏ i, h (α i) (κ i)) *
        chebyshevMulti κ := by
    intro α hα
    -- monomial α c = C c * ∏ i, X_i^(α i)
    have hmon : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
        MvPolynomial.C (MvPolynomial.coeff α p) *
          ∏ i : Fin n,
            (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (α i) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      congr 1
      exact Finset.prod_subset (Finset.subset_univ _)
        (fun i _ hi => by
          rw [Finsupp.mem_support_iff, not_not] at hi; simp [hi])
    rw [hmon]
    -- = C(coeff) * ∏ i, X_i^(α i)
    -- Expand each X_i^(α i) via Chebyshev
    have hfactor : ∀ i : Fin n,
        (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (α i) =
        ∑ k ∈ Finset.range (r + 1),
          MvPolynomial.C (h (α i) k) *
            embedUnivariate i (chebyshevT k) :=
      fun i => embed_X_pow_cheby_expansion i (α i) r (hα_le_r α hα i)
    conv_lhs => arg 2; arg 2; ext i; rw [hfactor i]
    rw [Finset.prod_univ_sum]
    -- = C(coeff) * ∑ κ ∈ piFinset, ∏ i, C(h(α i, κ i)) * embed(T_{κ i})
    -- Factor each summand
    have hsummand : ∀ κ,
        (∏ i, MvPolynomial.C (h (α i) (κ i)) *
          embedUnivariate i (chebyshevT (κ i))) =
        MvPolynomial.C (∏ i, h (α i) (κ i)) * chebyshevMulti κ := by
      intro κ; rw [Finset.prod_mul_distrib, map_prod]; rfl
    simp_rw [hsummand]
    -- = C(coeff) * ∑ κ ∈ piFinset, C(∏ h) * T_κ
    -- Restrict to multiIndices
    have hrestrict :
        ∑ κ ∈ Fintype.piFinset
          (fun _ : Fin n => Finset.range (r + 1)),
          MvPolynomial.C (∏ i, h (α i) (κ i)) * chebyshevMulti κ =
        ∑ κ ∈ multiIndices n r,
          MvPolynomial.C (∏ i, h (α i) (κ i)) * chebyshevMulti κ := by
      symm
      apply Finset.sum_subset
      · -- multiIndices ⊆ piFinset
        intro κ hκ
        rw [Fintype.mem_piFinset]
        intro i; rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((multiIndices_mem_iff.mp hκ).2 i)
      · -- terms in piFinset \ multiIndices are zero
        intro κ hκ_pi hκ_not_mi
        have hκ_le : ∀ i, κ i ≤ r := fun i =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Fintype.mem_piFinset.mp hκ_pi i))
        have hdeg : r < multiDegree κ := by
          by_contra hnd; push Not at hnd
          exact hκ_not_mi (multiIndices_mem_iff.mpr ⟨hnd, hκ_le⟩)
        have hsum_lt : (α.sum fun _ e => e) < ∑ i, κ i := by
          have := hα_sum_le_r α hα
          unfold multiDegree at hdeg
          exact lt_of_le_of_lt this hdeg
        obtain ⟨i, hi⟩ := exists_gt_of_sum_gt α κ hsum_lt
        have hαi_le : α i ≤ r := hα_le_r α hα i
        have hzero : h (α i) (κ i) = 0 :=
          chebyCoeffUni_aux_X_pow_gt_deg r (α i) (κ i) hαi_le hi
        have hprod_zero : ∏ j : Fin n, h (α j) (κ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzero
        simp [hprod_zero]
    rw [hrestrict]
    -- = C(coeff) * ∑ κ ∈ MI, C(∏ h) * T_κ
    -- Distribute C(coeff) * into the sum
    rw [Finset.mul_sum]
    congr 1; ext κ
    rw [← mul_assoc, ← map_mul]
  -- Main proof: sum of monomial_expand
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_congr rfl monomial_expand]
  -- LHS = ∑ α, ∑ κ ∈ MI, C(coeff α p * ∏ h) * T_κ
  rw [Finset.sum_comm]
  -- = ∑ κ ∈ MI, ∑ α, C(coeff α p * ∏ h) * T_κ
  congr 1; ext κ
  -- Need: ∑ α, C(coeff α p * ∏ h) * T_κ = C(chebyCoeff n r p κ) * T_κ
  rw [← Finset.sum_mul, ← map_sum]
  have hcoeff :
      ∑ α ∈ p.support, MvPolynomial.coeff α p * ∏ i, h (α i) (κ i) =
        chebyCoeff n r p κ := by
    simp [chebyCoeff, Finsupp.sum, h, MvPolynomial.finsupp_support_eq_support,MvPolynomial.coeff]
  rw [hcoeff]

/-- `chebyCoeff` of a monomial reduces to a product of univariate extractions. -/
private theorem chebyCoeff_monomial {n : ℕ} (r : ℕ) (α : Fin n →₀ ℕ) (c : ℝ)
    (κ : Fin n → ℕ) :
    chebyCoeff n r (MvPolynomial.monomial α c) κ =
    c * ∏ i : Fin n, chebyCoeffUni_aux r (Polynomial.X ^ (α i)) (κ i) := by
  simp only [chebyCoeff]
  rw [← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index]
  · simp

/-- `chebyCoeff` distributes over Finset sums. -/
theorem chebyCoeff_finset_sum {n : ℕ} (r : ℕ) {ι : Type*}
    (S : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (κ : Fin n → ℕ) :
    chebyCoeff n r (∑ x ∈ S, f x) κ =
    ∑ x ∈ S, chebyCoeff n r (f x) κ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have : chebyCoeff n r 0 κ = 0 := by
      have h := chebyCoeff_add r (0 : MvPolynomial (Fin n) ℝ) 0 κ
      simp at h; linarith
    exact this
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, chebyCoeff_add, ih, Finset.sum_insert ha]

/-- Orthogonality: the Chebyshev coefficients of T_μ are delta functions. -/
theorem chebyCoeff_chebyshev {n : ℕ} (r : ℕ) (κ μ : Fin n → ℕ)
    (hκ : κ ∈ multiIndices n r) (hμ : μ ∈ multiIndices n r) :
    chebyCoeff n r (chebyshevMulti μ) κ = if μ = κ then 1 else 0 := by
  -- Step 1: Reduce to product of univariate coefficients
  suffices hprod : chebyCoeff n r (chebyshevMulti μ) κ =
      ∏ i : Fin n, chebyCoeffUni_aux r (chebyshevT (μ i)) (κ i) by
    rw [hprod]
    -- Step 2: Apply chebyCoeffUni_aux_chebyshevT
    have hμ_le : ∀ i, μ i ≤ r := (multiIndices_mem_iff.mp hμ).2
    conv_lhs =>
      arg 2; ext i
      rw [chebyCoeffUni_aux_chebyshevT r (μ i) (κ i) (hμ_le i)]
    -- Step 3: Product of ite
    by_cases h : μ = κ
    · subst h; simp
    · rw [if_neg h]
      have : ∃ i, μ i ≠ κ i := by
        by_contra hall; push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  -- Step 4: Prove hprod
  -- Abbreviations for polynomial coefficients
  set c : Fin n → ℕ → ℝ := fun i k => (chebyshevT (μ i)).coeff k with hc_def
  set S : Fin n → Finset ℕ := fun i => (chebyshevT (μ i)).support with hS_def
  -- Each embedUnivariate i (chebyshevT (μ i)) expands as a sum of C(c_k) * X_i^k
  have embed_expand : ∀ i : Fin n,
      embedUnivariate i (chebyshevT (μ i)) =
      ∑ k ∈ S i, MvPolynomial.C (c i k) *
        (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k := by
    intro i
    conv_lhs => rw [(chebyshevT (μ i)).as_sum_support]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, embedUnivariate_C,
        embedUnivariate_X_pow]
  -- Expand chebyshevMulti as product of sums
  have multi_expand : chebyshevMulti μ =
      ∑ f ∈ Fintype.piFinset S,
        MvPolynomial.C (∏ i, c i (f i)) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (f i) := by
    simp only [chebyshevMulti]
    conv_lhs => arg 2; ext i; rw [embed_expand i]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.prod_mul_distrib, map_prod]
  -- Apply chebyCoeff to multi_expand
  rw [multi_expand, chebyCoeff_finset_sum]
  -- Each term: chebyCoeff of C(coeff_prod) * monomial
  -- Key lemma: ∏ i, X_i^(f i) = monomial (equivFunOnFinite.symm f) 1
  have prod_eq_monomial : ∀ f : Fin n → ℕ,
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (f i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
    intro f
    rw [← MvPolynomial.prod_X_pow_eq_monomial]
    symm
    rw [Finset.prod_subset (Finset.subset_univ _)]
    · apply Finset.prod_congr rfl
      intro i _
      change MvPolynomial.X i ^ f i = MvPolynomial.X i ^ f i
      rfl
    · intro i _ hi
      rw [Finsupp.mem_support_iff, not_not] at hi
      change f i = 0 at hi
      simp [hi]
  have term_eval : ∀ f ∈ Fintype.piFinset S,
      chebyCoeff n r (MvPolynomial.C (∏ i, c i (f i)) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (f i)) κ =
      (∏ i, c i (f i)) *
        ∏ i, chebyCoeffUni_aux r (Polynomial.X ^ (f i)) (κ i) := by
    intro f _
    rw [prod_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        chebyCoeff_monomial]
    congr 2 with i
  rw [Finset.sum_congr rfl term_eval]
  -- Now LHS = ∑ f ∈ piFinset S, (∏ i, c i (f i)) * ∏ i, chebyCoeffUni_aux ...
  -- Define the combined function for prod_univ_sum
  set g : Fin n → ℕ → ℝ := fun i k =>
    c i k * chebyCoeffUni_aux r (Polynomial.X ^ k) (κ i) with hg_def
  -- Factor: (∏ i, a_i) * (∏ i, b_i) = ∏ i, (a_i * b_i)
  have hfactor : ∀ f : Fin n → ℕ,
      (∏ i, c i (f i)) * ∏ i, chebyCoeffUni_aux r (Polynomial.X ^ (f i)) (κ i) =
      ∏ i, g i (f i) := by
    intro f; rw [← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  -- LHS = ∑ f ∈ piFinset S, ∏ i, g i (f i)
  -- By prod_univ_sum (reversed):
  rw [← Finset.prod_univ_sum]
  -- Now need: ∀ i, ∑ k ∈ S i, g i k = chebyCoeffUni_aux r (chebyshevT (μ i)) (κ i)
  apply Finset.prod_congr rfl
  intro i _
  simp only [hg_def]
  -- Need: ∑ k ∈ S i, c i k * chebyCoeffUni_aux r (X^k) (κ i) =
  --           chebyCoeffUni_aux r (chebyshevT (μ i)) (κ i)
  -- Use linearity of chebyCoeffUni_aux
  -- chebyshevT (μ i) = ∑ k ∈ S i, C(c i k) * X^k (by as_sum_support)
  have hpoly : chebyshevT (μ i) = ∑ k ∈ S i,
      Polynomial.C (c i k) * Polynomial.X ^ k := by
    conv_lhs => rw [(chebyshevT (μ i)).as_sum_support]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
  symm; rw [hpoly]
  -- Need: chebyCoeffUni_aux r (∑ k ∈ S i, C(c i k) * X^k) (κ i) =
  --       ∑ k ∈ S i, c i k * chebyCoeffUni_aux r (X^k) (κ i)
  -- Distribute chebyCoeffUni_aux over the sum using add + smul
  -- General: chebyCoeffUni_aux distributes over Finset sums by linearity
  suffices hlin : ∀ (T : Finset ℕ) (f : ℕ → Polynomial ℝ),
      chebyCoeffUni_aux r (∑ k ∈ T, f k) (κ i) =
      ∑ k ∈ T, chebyCoeffUni_aux r (f k) (κ i) by
    rw [hlin]
    apply Finset.sum_congr rfl
    intro k _
    rw [chebyCoeffUni_aux_smul]
  intro T
  induction T using Finset.induction with
  | empty => intro _; simp [chebyCoeffUni_aux_zero]
  | @insert a U ha ih =>
    intro f
    rw [Finset.sum_insert ha, chebyCoeffUni_aux_add, ih, Finset.sum_insert ha]

/-- Helper: integral over Icc equals interval integral (for Lebesgue measure on ℝ). -/
private theorem integral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ θ, f θ ∂(volume.restrict (Set.Icc 0 Real.pi)) =
    ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  rw [intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
  congr 1
  exact Measure.restrict_congr_set (α := ℝ) (Ioc_ae_eq_Icc' (μ := volume)
    (by simp)).symm

/-- Each factor after Fubini equals the univariate Chebyshev inner product
    (up to the 1/π factor). -/
private theorem factor_eq_chebyInner (a b : ℕ) :
    (1 / Real.pi) * ∫ θ, Real.cos (↑a * θ) * Real.cos (↑b * θ)
      ∂(volume.restrict (Set.Icc 0 Real.pi)) =
    chebyInner (chebyshevT a) (chebyshevT b) := by
  unfold chebyInner
  congr 1
  rw [integral_Icc_eq_intervalIntegral]
  congr 1; ext θ
  rw [chebyshevT_cos, chebyshevT_cos]

/-- Multivariate Chebyshev orthogonality:
    `⟨T_α, T_β⟩ = 2^{-w(α)} · δ_{αβ}`. -/
theorem chebyshevMulti_orthogonality {n : ℕ} (α β : Fin n → ℕ) :
    chebyInnerMulti (chebyshevMulti α) (chebyshevMulti β) =
      if α = β then (2 : ℝ) ^ (-(hammingWeight α : ℤ))
      else 0 := by
  -- Step 1: Unfold and rewrite evals
  unfold chebyInnerMulti
  simp_rw [eval_chebyshevMulti_cos]
  -- Step 2: Combine products ∏ cos(α_i θ_i) * ∏ cos(β_i θ_i) = ∏ (cos(α_i θ_i) * cos(β_i θ_i))
  simp_rw [← Finset.prod_mul_distrib]
  -- Step 3: Apply Fubini
  -- We need to match the integrand to the form ∏ i, f i (θ i)
  have fubini : ∫ θ : Fin n → ℝ,
      ∏ i : Fin n, (Real.cos (↑(α i) * θ i) * Real.cos (↑(β i) * θ i))
      ∂(Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc 0 Real.pi))) =
      ∏ i : Fin n, ∫ θ_i : ℝ,
        (Real.cos (↑(α i) * θ_i) * Real.cos (↑(β i) * θ_i))
        ∂(volume.restrict (Set.Icc 0 Real.pi)) := by
    exact integral_fin_nat_prod_eq_prod
      (fun i θ_i => Real.cos (↑(α i) * θ_i) * Real.cos (↑(β i) * θ_i))
  rw [fubini]
  -- Step 4: Pull (1/π)^n into the product
  have : (1 / Real.pi) ^ n = ∏ _i : Fin n, (1 / Real.pi) := by
    simp only [Finset.prod_const, Finset.card_fin]
  rw [this]
  rw [← Finset.prod_mul_distrib]
  -- Step 5: Apply factor_eq_chebyInner and chebyshevT_orthogonality
  have hfactor : ∀ i : Fin n,
      (1 / Real.pi) * ∫ θ_i : ℝ,
        (Real.cos (↑(α i) * θ_i) * Real.cos (↑(β i) * θ_i))
        ∂(volume.restrict (Set.Icc 0 Real.pi)) =
      chebyInner (chebyshevT (α i)) (chebyshevT (β i)) :=
    fun i => factor_eq_chebyInner (α i) (β i)
  simp_rw [hfactor, chebyshevT_orthogonality]
  -- Step 6: Now we have ∏ i, (if α i ≠ β i then 0 else if α i = 0 then 1 else 1/2)
  -- Case split on α = β
  by_cases hab : α = β
  · -- α = β: product of (if α_i = 0 then 1 else 1/2)
    subst hab
    rw [if_pos rfl]
    simp only [ne_eq, not_true_eq_false, ite_false]
    -- Now: ∏ i, (if α i = 0 then 1 else 1/2) = 2^{-w(α)}
    -- Rewrite the product of ite into a product over the nonzero set
    have hprod : ∏ i : Fin n, (if α i = 0 then (1 : ℝ) else 1 / 2) =
        (1 / 2 : ℝ) ^ hammingWeight α := by
      rw [show ∏ i : Fin n, (if α i = 0 then (1 : ℝ) else 1 / 2) =
          ∏ i : Fin n, (if α i ≠ 0 then (1 / 2 : ℝ) else 1) from by
          congr 1; ext i; split_ifs with h1 h2 <;> simp_all]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const]
      congr 1
    rw [hprod, zpow_neg, zpow_natCast, one_div, inv_pow]
  · -- α ≠ β: some index i has α i ≠ β i, so that factor = 0
    rw [if_neg hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hi])

/-! ## Helper lemmas for chebyCoeff_inner -/

/-- The product measure `Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc 0 π))`
    is a finite measure, so bounded measurable functions are integrable. -/
private theorem chebyInnerMulti_integrand_integrable {n : ℕ}
    (f g : MvPolynomial (Fin n) ℝ) :
    Integrable
      (fun θ : Fin n → ℝ =>
        MvPolynomial.eval (fun i => Real.cos (θ i)) f *
        MvPolynomial.eval (fun i => Real.cos (θ i)) g)
      (Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc 0 Real.pi))) := by
  rw [← Measure.restrict_pi_pi (μ := fun _ => volume) (s := fun _ => Set.Icc 0 Real.pi)]
  have hcont : Continuous (fun θ : Fin n → ℝ =>
      MvPolynomial.eval (fun i => Real.cos (θ i)) f *
      MvPolynomial.eval (fun i => Real.cos (θ i)) g) := by
    apply Continuous.mul <;>
    · change Continuous ((fun x => MvPolynomial.eval x _) ∘
        (fun θ : Fin n → ℝ => fun i => Real.cos (θ i)))
      exact (MvPolynomial.continuous_eval _).comp
        (continuous_pi fun i => Real.continuous_cos.comp (continuous_apply i))
  exact hcont.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- Left-linearity: chebyInnerMulti distributes over linear combinations in
    the first argument. -/
private theorem chebyInnerMulti_linearComb_left {n : ℕ} {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (p : ι → MvPolynomial (Fin n) ℝ)
    (g : MvPolynomial (Fin n) ℝ) :
    chebyInnerMulti (∑ i ∈ S, MvPolynomial.C (c i) * p i) g =
    ∑ i ∈ S, c i * chebyInnerMulti (p i) g := by
  simp only [chebyInnerMulti]
  -- eval distributes over sum and scalar (eval is an AlgHom)
  simp_rw [map_sum, map_mul, MvPolynomial.eval_C]
  -- (∑ c_i * eval(p_i θ)) * eval(g θ) = ∑ c_i * (eval(p_i θ) * eval(g θ))
  simp_rw [Finset.sum_mul, mul_assoc]
  -- Pull finite sum through integral
  rw [integral_finsetSum S (fun i _ =>
    (chebyInnerMulti_integrand_integrable (p i) g).const_mul (c i))]
  -- Pull constant c_i through each integral, distribute (1/π)^n
  simp_rw [integral_const_mul, mul_sum]
  congr 1; ext i; ring

/-- Right-linearity: chebyInnerMulti distributes over linear combinations in
    the second argument. -/
private theorem chebyInnerMulti_linearComb_right {n : ℕ} {ι : Type*}
    (S : Finset ι) (d : ι → ℝ) (q : ι → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    chebyInnerMulti f (∑ j ∈ S, MvPolynomial.C (d j) * q j) =
    ∑ j ∈ S, d j * chebyInnerMulti f (q j) := by
  simp only [chebyInnerMulti]
  simp_rw [map_sum, map_mul, MvPolynomial.eval_C]
  -- eval(f θ) * (∑ d_j * eval(q_j θ)) = ∑ d_j * (eval(f θ) * eval(q_j θ))
  simp_rw [Finset.mul_sum, mul_left_comm]
  rw [integral_finsetSum S (fun j _ =>
    (chebyInnerMulti_integrand_integrable f (q j)).const_mul (d j))]
  simp_rw [integral_const_mul, mul_sum]
  congr 1; ext j; ring

/-- Parseval's identity for the multivariate Chebyshev inner product:
    ⟨f, g⟩ = ∑_κ 2^{-w(κ)} · c_κ(f) · c_κ(g)
    Connects the integral definition to the algebraic expansion. -/
theorem chebyInnerMulti_eq_parseval {n : ℕ} (r : ℕ)
    (f g : MvPolynomial (Fin n) ℝ)
    (hf : f.totalDegree ≤ r) (hg : g.totalDegree ≤ r) :
    chebyInnerMulti f g = ∑ κ ∈ multiIndices n r,
      (2 : ℝ) ^ (-(hammingWeight κ : ℤ)) *
      chebyCoeff n r f κ * chebyCoeff n r g κ := by
  -- Step 1: Expand f using Chebyshev basis
  conv_lhs => rw [chebyshev_expansion r f hf]
  -- Step 2: Distribute chebyInnerMulti over the linear combination in f
  rw [chebyInnerMulti_linearComb_left (multiIndices n r)
    (fun κ => chebyCoeff n r f κ) (fun κ => chebyshevMulti κ) g]
  -- Step 3: For each κ ∈ multiIndices n r, expand g and simplify
  apply Finset.sum_congr rfl
  intro κ hκ
  -- Now need: chebyCoeff n r f κ * chebyInnerMulti (chebyshevMulti κ) g
  --         = 2^{-w(κ)} * chebyCoeff n r f κ * chebyCoeff n r g κ
  -- Expand g
  conv_lhs => rw [chebyshev_expansion r g hg]
  -- Distribute chebyInnerMulti over the linear combination in g
  rw [chebyInnerMulti_linearComb_right (multiIndices n r)
    (fun μ => chebyCoeff n r g μ) (fun μ => chebyshevMulti μ) (chebyshevMulti κ)]
  -- Apply orthogonality: chebyInnerMulti T_κ T_μ = δ_{κ,μ} 2^{-w(κ)}
  simp_rw [chebyshevMulti_orthogonality]
  -- Collapse the sum using the Kronecker delta
  rw [Finset.sum_eq_single κ]
  · -- The κ-term
    rw [if_pos rfl]; ring
  · -- Off-diagonal: μ ≠ κ → term vanishes
    intro μ _ hμκ
    rw [if_neg (Ne.symm hμκ), mul_zero]
  · -- κ ∉ multiIndices n r is contradicted by hκ
    intro habs; exact absurd hκ habs

/-- Connection to the inner product: `chebyCoeff = 2^{w(κ)} · ⟨T_κ, p⟩`. -/
theorem chebyCoeff_inner {n : ℕ} (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r)
    (κ : Fin n → ℕ) (hκ : κ ∈ multiIndices n r) :
    chebyCoeff n r p κ = (2 : ℝ) ^ (hammingWeight κ : ℤ) *
      chebyInnerMulti (chebyshevMulti κ) p := by
  -- totalDegree(chebyshevMulti κ) ≤ multiDegree κ ≤ r
  have hκ_le : multiDegree κ ≤ r := (multiIndices_mem_iff.mp hκ).1
  have hT_deg : (chebyshevMulti κ).totalDegree ≤ r :=
    le_trans (chebyshevMulti_totalDegree_le κ) hκ_le
  -- Apply Parseval
  rw [chebyInnerMulti_eq_parseval r (chebyshevMulti κ) p hT_deg hp]
  -- chebyCoeff(r, T_κ, μ) = δ_{κ,μ}, so sum collapses
  have h_sum : ∑ μ ∈ multiIndices n r,
      (2 : ℝ) ^ (-(hammingWeight μ : ℤ)) *
      chebyCoeff n r (chebyshevMulti κ) μ * chebyCoeff n r p μ =
    (2 : ℝ) ^ (-(hammingWeight κ : ℤ)) * chebyCoeff n r p κ := by
    rw [Finset.sum_eq_single κ]
    · rw [chebyCoeff_chebyshev r κ κ hκ hκ, if_pos rfl, mul_one]
    · intro μ hμ hμκ
      rw [chebyCoeff_chebyshev r μ κ hμ hκ, if_neg (Ne.symm hμκ), mul_zero, zero_mul]
    · intro h; exact absurd hκ h
  rw [h_sum]
  -- 2^{w(κ)} * 2^{-w(κ)} * c = c
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [← mul_assoc, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, one_mul]

/-- Subtraction for Chebyshev coefficients (derived from add + smul). -/
theorem chebyCoeff_sub {n : ℕ} (r : ℕ) (p q : MvPolynomial (Fin n) ℝ)
    (κ : Fin n → ℕ) :
    chebyCoeff n r (p - q) κ =
      chebyCoeff n r p κ - chebyCoeff n r q κ := by
  have h : p - q = p + MvPolynomial.C (-1) * q := by
    simp [neg_mul, sub_eq_add_neg]
  rw [h, chebyCoeff_add, chebyCoeff_C_mul]; ring

/-! ## Chebyshev coefficient helpers -/

theorem chebyCoeff_zero (r : ℕ) (μ : Fin n → ℕ) :
    chebyCoeff n r 0 μ = 0 := by
  have h := chebyCoeff_add r (0 : MvPolynomial (Fin n) ℝ) 0 μ
  simp at h; linarith

/-- chebyCoeff of a Chebyshev expansion gives back the coefficients -/
theorem chebyCoeff_expansion_coeff (r : ℕ) (c : (Fin n → ℕ) → ℝ) (μ : Fin n → ℕ)
    (hμ : μ ∈ multiIndices n r) :
    chebyCoeff n r (∑ κ ∈ multiIndices n r,
      MvPolynomial.C (c κ) * chebyshevMulti κ) μ = c μ := by
  rw [chebyCoeff_finset_sum]
  simp only [chebyCoeff_C_mul]
  rw [Finset.sum_eq_single μ
    (fun κ hκ hκμ => by
      rw [chebyCoeff_chebyshev r μ κ hμ hκ]
      rw [if_neg hκμ]; ring)
    (fun h => absurd hμ h)]
  rw [chebyCoeff_chebyshev r μ μ hμ hμ, if_pos rfl]; ring

/-- multiDegree κ ≤ d implies κ ∈ multiIndices n d -/
theorem multiDegree_le_mem {d : ℕ} {κ : Fin n → ℕ} (h : multiDegree κ ≤ d) :
    κ ∈ multiIndices n d := by
  rw [multiIndices_mem_iff]
  exact ⟨h, fun i => le_trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h⟩

/-- T_κ has totalDegree ≤ multiDegree κ -/
theorem chebyshevMulti_totalDegree (κ : Fin n → ℕ) :
    (chebyshevMulti κ).totalDegree ≤ multiDegree κ :=
  chebyshevMulti_totalDegree_le κ

end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Dirichlet
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Kernel/Dirichlet.lean

  The scalar Chebyshev--Dirichlet polynomial used to construct positive zonal kernels.
-/


open Polynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- The polynomial (D_k(t)=1+2sum_{j=1}^k T_j(t)). -/
noncomputable def sphereDirichletPolynomial (k : ℕ) : Polynomial ℝ :=
  1 + 2 * ∑ j ∈ Finset.range k, chebyshevT (j + 1)

/-- Evaluation commutes with the defining finite Chebyshev sum. -/
theorem sphereDirichletPolynomial_eval (k : ℕ) (t : ℝ) :
    (sphereDirichletPolynomial k).eval t =
      1 + 2 * ∑ j ∈ Finset.range k, (chebyshevT (j + 1)).eval t := by
  simp [sphereDirichletPolynomial, Polynomial.eval_finsetSum]

/-- Trigonometric form of the Dirichlet polynomial on the cosine coordinate. -/
theorem sphereDirichletPolynomial_eval_cos (k : ℕ) (theta : ℝ) :
    (sphereDirichletPolynomial k).eval (Real.cos theta) =
      1 + 2 * ∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta) := by
  rw [sphereDirichletPolynomial_eval]
  apply congrArg (1 + 2 * ·)
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Nat.cast_add, Nat.cast_one] using
    chebyshevT_cos (j + 1) theta

/-- The finite cosine sum telescopes after multiplication by the half-angle sine. -/
theorem two_mul_sin_half_mul_sum_cos (k : ℕ) (theta : ℝ) :
    2 * Real.sin (theta / 2) *
        (∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta)) =
      Real.sin (((k : ℝ) + 1 / 2) * theta) -
        Real.sin (theta / 2) := by
  induction k with
  | zero =>
      norm_num only [Finset.sum_range_zero, sum_empty, mul_zero,
        Nat.cast_zero, zero_add]
      rw [show (1 / 2 : ℝ) * theta = theta / 2 by ring]
      ring
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        Real.two_mul_sin_mul_cos]
      have hminus :
          theta / 2 - ((k : ℝ) + 1) * theta =
            -(((k : ℝ) + 1 / 2) * theta) := by
        ring
      have hplus :
          theta / 2 + ((k : ℝ) + 1) * theta =
            ((k : ℝ) + 3 / 2) * theta := by
        ring
      have hsucc :
          (((k + 1 : ℕ) : ℝ) + 1 / 2) * theta =
            ((k : ℝ) + 3 / 2) * theta := by
        push_cast
        ring
      rw [hminus, Real.sin_neg, hplus, hsucc]
      ring

/-- Exact product form of the scalar Dirichlet kernel, valid also at zero. -/
theorem sin_half_mul_sphereDirichletPolynomial_eval_cos
    (k : ℕ) (theta : ℝ) :
    Real.sin (theta / 2) *
        (sphereDirichletPolynomial k).eval (Real.cos theta) =
      Real.sin (((k : ℝ) + 1 / 2) * theta) := by
  rw [sphereDirichletPolynomial_eval_cos]
  calc
    Real.sin (theta / 2) *
        (1 + 2 * ∑ j ∈ Finset.range k,
          Real.cos ((j + 1) * theta)) =
      Real.sin (theta / 2) +
        2 * Real.sin (theta / 2) *
          (∑ j ∈ Finset.range k,
            Real.cos ((j + 1) * theta)) := by ring
    _ = Real.sin (((k : ℝ) + 1 / 2) * theta) := by
      rw [two_mul_sin_half_mul_sum_cos]
      ring

/-- Away from the peak, the scalar Dirichlet kernel has reciprocal-angle decay. -/
theorem abs_sphereDirichletPolynomial_eval_cos_le_pi_div
    (k : ℕ) {theta : ℝ} (htheta : 0 < theta)
    (hthetaPi : theta ≤ Real.pi) :
    |(sphereDirichletPolynomial k).eval (Real.cos theta)| ≤
      Real.pi / theta := by
  have hhalf :
      theta / Real.pi ≤ Real.sin (theta / 2) := by
    have hJordan := Real.mul_le_sin
      (x := theta / 2) (by positivity) (by linarith)
    have hrearrange :
        2 / Real.pi * (theta / 2) = theta / Real.pi := by
      ring
    exact hrearrange ▸ hJordan
  have hhalfNonneg : 0 ≤ Real.sin (theta / 2) :=
    (div_nonneg htheta.le Real.pi_pos.le).trans hhalf
  have hproduct :
      Real.sin (theta / 2) *
          |(sphereDirichletPolynomial k).eval (Real.cos theta)| ≤
        1 := by
    calc
      Real.sin (theta / 2) *
          |(sphereDirichletPolynomial k).eval (Real.cos theta)| =
          |Real.sin (theta / 2) *
            (sphereDirichletPolynomial k).eval (Real.cos theta)| := by
        rw [abs_mul, abs_of_nonneg hhalfNonneg]
      _ = |Real.sin (((k : ℝ) + 1 / 2) * theta)| := by
        rw [sin_half_mul_sphereDirichletPolynomial_eval_cos]
      _ ≤ 1 := Real.abs_sin_le_one _
  have hscaled :
      (theta / Real.pi) *
          |(sphereDirichletPolynomial k).eval (Real.cos theta)| ≤
        1 :=
    (mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)).trans hproduct
  have hquot :
      theta *
          |(sphereDirichletPolynomial k).eval (Real.cos theta)| /
          Real.pi ≤ 1 := by
    calc
      theta *
          |(sphereDirichletPolynomial k).eval (Real.cos theta)| /
          Real.pi =
          (theta / Real.pi) *
            |(sphereDirichletPolynomial k).eval (Real.cos theta)| := by ring
      _ ≤ 1 := hscaled
  have hmul :
      theta *
          |(sphereDirichletPolynomial k).eval (Real.cos theta)| ≤
        Real.pi := by
    simpa using (div_le_iff₀ Real.pi_pos).1 hquot
  apply (le_div_iff₀ htheta).2
  simpa [mul_comm] using hmul

/-- The Dirichlet polynomial never exceeds its value at the peak on cosine
coordinates. This coarse bound is the near-cap input for the moment estimates. -/
theorem abs_sphereDirichletPolynomial_eval_cos_le (k : ℕ) (theta : ℝ) :
    |(sphereDirichletPolynomial k).eval (Real.cos theta)| ≤
      2 * (k : ℝ) + 1 := by
  rw [sphereDirichletPolynomial_eval_cos]
  have hsum :
      |∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta)| ≤ (k : ℝ) := by
    calc
      |∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta)| ≤
          ∑ j ∈ Finset.range k, |Real.cos ((j + 1) * theta)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.abs_cos_le_one _
      _ = (k : ℝ) := by simp
  calc
    |1 + 2 * ∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta)| ≤
        |(1 : ℝ)| + |2 * ∑ j ∈ Finset.range k,
          Real.cos ((j + 1) * theta)| := abs_add_le _ _
    _ = 1 + 2 * |∑ j ∈ Finset.range k,
        Real.cos ((j + 1) * theta)| := by
      rw [abs_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 1 + 2 * (k : ℝ) := by gcongr
    _ = 2 * (k : ℝ) + 1 := by ring

/-- The scalar estimate in `min(peak, reciprocal angle)` form. -/
theorem abs_sphereDirichletPolynomial_eval_cos_le_min
    (k : ℕ) {theta : ℝ} (htheta : 0 < theta)
    (hthetaPi : theta ≤ Real.pi) :
    |(sphereDirichletPolynomial k).eval (Real.cos theta)| ≤
      min (2 * (k : ℝ) + 1) (Real.pi / theta) := by
  exact le_min
    (abs_sphereDirichletPolynomial_eval_cos_le k theta)
    (abs_sphereDirichletPolynomial_eval_cos_le_pi_div
      k htheta hthetaPi)

/-- Algebraic interval form of the global Dirichlet bound. -/
theorem abs_sphereDirichletPolynomial_eval_le (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(sphereDirichletPolynomial k).eval t| ≤ 2 * (k : ℝ) + 1 := by
  rw [← Real.cos_arccos ht.1 ht.2]
  exact abs_sphereDirichletPolynomial_eval_cos_le k (Real.arccos t)

/-- On the natural `1/k` scale, every cosine term stays above one half, so
the Dirichlet polynomial is bounded below by its bandwidth. -/
theorem natCast_le_sphereDirichletPolynomial_eval_cos
    (k : ℕ) (hk : 1 ≤ k) {theta : ℝ}
    (htheta : |theta| ≤ 1 / (k : ℝ)) :
    (k : ℝ) ≤ (sphereDirichletPolynomial k).eval (Real.cos theta) := by
  rw [sphereDirichletPolynomial_eval_cos]
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j ∈ Finset.range k,
      (1 / 2 : ℝ) ≤ Real.cos ((j + 1) * theta) := by
    intro j hj
    have hjleNat : j + 1 ≤ k := Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
    have hjle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjleNat
    have hjnonneg : 0 ≤ ((j + 1 : ℕ) : ℝ) := by positivity
    have harg : |((j + 1 : ℕ) * theta)| ≤ (1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hjnonneg]
      calc
        ((j + 1 : ℕ) : ℝ) * |theta| ≤ (k : ℝ) * (1 / (k : ℝ)) :=
          mul_le_mul hjle htheta (abs_nonneg theta) (Nat.cast_nonneg k)
        _ = 1 := by field_simp
    have hargsq : (((j + 1 : ℕ) : ℝ) * theta) ^ 2 ≤ 1 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) harg 2
      simpa [sq_abs] using hpow
    have hcos := Real.one_sub_sq_div_two_le_cos
      (x := ((j + 1 : ℕ) : ℝ) * theta)
    norm_num only [Nat.cast_add, Nat.cast_one] at hargsq hcos
    nlinarith
  have hsum : (k : ℝ) / 2 ≤
      ∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta) := by
    calc
      (k : ℝ) / 2 = ∑ _j ∈ Finset.range k, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j ∈ Finset.range k, Real.cos ((j + 1) * theta) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j hj
  nlinarith

/-- The peak value is (D_k(1)=2k+1). -/
theorem sphereDirichletPolynomial_eval_one (k : ℕ) :
    (sphereDirichletPolynomial k).eval 1 = 2 * k + 1 := by
  rw [sphereDirichletPolynomial_eval]
  simp [chebyshevT_eval_one]
  ring

/-- The scalar kernel polynomial has degree at most its bandwidth. -/
theorem sphereDirichletPolynomial_natDegree_le (k : ℕ) :
    (sphereDirichletPolynomial k).natDegree ≤ k := by
  have hsum :
      (∑ j ∈ Finset.range k, chebyshevT (j + 1)).natDegree ≤ k := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_chebyshevT]
    simp only [Finset.mem_range] at hj
    omega
  unfold sphereDirichletPolynomial
  calc
    (1 + 2 * ∑ j ∈ Finset.range k, chebyshevT (j + 1) : Polynomial ℝ).natDegree ≤
        max (1 : Polynomial ℝ).natDegree
          (2 * ∑ j ∈ Finset.range k, chebyshevT (j + 1) : Polynomial ℝ).natDegree :=
      Polynomial.natDegree_add_le _ _
    _ ≤ k := by
      apply max_le
      · simp
      · have hmul :
            (2 * ∑ j ∈ Finset.range k, chebyshevT (j + 1) : Polynomial ℝ).natDegree ≤
              (2 : Polynomial ℝ).natDegree +
                (∑ j ∈ Finset.range k, chebyshevT (j + 1)).natDegree :=
            Polynomial.natDegree_mul_le
        exact hmul.trans (by simpa using hsum)

/-- The even power used in the positive zonal kernel is pointwise nonnegative. -/
theorem sphereDirichletPolynomial_evenPow_nonneg (p k : ℕ) (t : ℝ) :
    0 ≤ ((sphereDirichletPolynomial k).eval t) ^ (2 * p) := by
  rw [show 2 * p = p * 2 by omega, pow_mul]
  exact sq_nonneg _

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.PolynomialRange
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Kernel/PolynomialRange.lean

  Polynomial sections of the positive Chebyshev--Dirichlet zonal kernel.
-/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers
/-- Substituting a multivariate polynomial of degree d into a univariate
polynomial of degree m has total degree at most m*d. -/
theorem totalDegree_polynomial_eval₂_le {n : ℕ}
    (P : Polynomial ℝ) (q : MvPolynomial (Fin n) ℝ) :
    (Polynomial.eval₂ MvPolynomial.C q P).totalDegree ≤
      P.natDegree * q.totalDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  simp only [Finset.mem_range] at hi
  calc
    (MvPolynomial.C (P.coeff i) * q ^ i).totalDegree ≤
        (MvPolynomial.C (P.coeff i)).totalDegree + (q ^ i).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + i * q.totalDegree := by
      rw [MvPolynomial.totalDegree_C]
      exact Nat.add_le_add_left (MvPolynomial.totalDegree_pow q i) 0
    _ ≤ P.natDegree * q.totalDegree := by
      simp only [zero_add]
      exact Nat.mul_le_mul_right q.totalDegree (by omega)

/-- The polynomial function x ↦ sum_i y_i*x_i. -/
def sphereDotPolynomial {n : ℕ} (y : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (y i) * MvPolynomial.X i

@[simp] theorem eval_sphereDotPolynomial {n : ℕ}
    (x y : Fin n → ℝ) :
    MvPolynomial.eval x (sphereDotPolynomial y) = ∑ i, y i * x i := by
  simp [sphereDotPolynomial]

theorem sphereDotPolynomial_totalDegree_le_one {n : ℕ} (y : Fin n → ℝ) :
    (sphereDotPolynomial y).totalDegree ≤ 1 := by
  unfold sphereDotPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  calc
    (MvPolynomial.C (y i) * MvPolynomial.X i).totalDegree ≤
        (MvPolynomial.C (y i)).totalDegree + (MvPolynomial.X i).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = 1 := by simp

/-- The degree-p*k polynomial square root whose square is the unnormalized
positive kernel section based at y. -/
noncomputable def sphereDirichletZonalRoot {n : ℕ}
    (p k : ℕ) (y : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  (Polynomial.eval₂ MvPolynomial.C (sphereDotPolynomial y)
    (sphereDirichletPolynomial k)) ^ p

theorem eval_sphereDirichletZonalRoot {n : ℕ}
    (p k : ℕ) (x y : Fin n → ℝ) :
    MvPolynomial.eval x (sphereDirichletZonalRoot p k y) =
      ((sphereDirichletPolynomial k).eval (∑ i, y i * x i)) ^ p := by
  unfold sphereDirichletZonalRoot
  rw [map_pow, Polynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
    ext c
    simp
  rw [hcomp]
  simp [Polynomial.eval₂_eq_eval_map]

theorem sphereDirichletZonalRoot_totalDegree_le {n : ℕ}
    (p k : ℕ) (y : Fin n → ℝ) :
    (sphereDirichletZonalRoot p k y).totalDegree ≤ p * k := by
  unfold sphereDirichletZonalRoot
  calc
    (Polynomial.eval₂ MvPolynomial.C (sphereDotPolynomial y)
      (sphereDirichletPolynomial k) ^ p).totalDegree ≤
        p * (Polynomial.eval₂ MvPolynomial.C (sphereDotPolynomial y)
          (sphereDirichletPolynomial k)).totalDegree :=
      MvPolynomial.totalDegree_pow _ p
    _ ≤ p * ((sphereDirichletPolynomial k).natDegree *
        (sphereDotPolynomial y).totalDegree) :=
      Nat.mul_le_mul_left p
        (totalDegree_polynomial_eval₂_le (sphereDirichletPolynomial k)
          (sphereDotPolynomial y))
    _ ≤ p * (k * 1) := by
      gcongr
      · exact sphereDirichletPolynomial_natDegree_le k
      · exact sphereDotPolynomial_totalDegree_le_one y
    _ = p * k := by simp

/-- An unnormalized positive zonal kernel section, displayed as one polynomial
square to expose its root-degree bound. -/
noncomputable def sphereDirichletZonalKernel {n : ℕ}
    (p k : ℕ) (y : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  (sphereDirichletZonalRoot p k y) ^ 2

theorem eval_sphereDirichletZonalKernel {n : ℕ}
    (p k : ℕ) (x y : Fin n → ℝ) :
    MvPolynomial.eval x (sphereDirichletZonalKernel p k y) =
      ((sphereDirichletPolynomial k).eval (∑ i, y i * x i)) ^ (2 * p) := by
  rw [sphereDirichletZonalKernel, map_pow, eval_sphereDirichletZonalRoot]
  rw [show 2 * p = p * 2 by omega, pow_mul]

/-- A zonal-kernel section attains the Dirichlet peak at its center. -/
theorem eval_sphereDirichletZonalKernel_self {n : ℕ}
    (p k : ℕ) {x : Fin n → ℝ} (hx : x ∈ sphereSet n) :
    MvPolynomial.eval x (sphereDirichletZonalKernel p k x) =
      (2 * (k : ℝ) + 1) ^ (2 * p) := by
  rw [eval_sphereDirichletZonalKernel]
  have hdot : ∑ i, x i * x i = 1 := by
    simpa [sphereSet, sphereQuadratic, pow_two] using hx
  rw [hdot, sphereDirichletPolynomial_eval_one]

theorem eval_sphereDirichletZonalKernel_nonneg {n : ℕ}
    (p k : ℕ) (x y : Fin n → ℝ) :
    0 ≤ MvPolynomial.eval x (sphereDirichletZonalKernel p k y) := by
  rw [sphereDirichletZonalKernel, map_pow]
  exact sq_nonneg _

/-- The zonal kernel is symmetric in its two sphere arguments. -/
theorem eval_sphereDirichletZonalKernel_comm {n : ℕ}
    (p k : ℕ) (x y : Fin n → ℝ) :
    MvPolynomial.eval x (sphereDirichletZonalKernel p k y) =
      MvPolynomial.eval y (sphereDirichletZonalKernel p k x) := by
  rw [eval_sphereDirichletZonalKernel, eval_sphereDirichletZonalKernel]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each kernel section is already an ordinary SOS with root degree p*k;
the remaining Gram argument integrates these rank-one sections. -/
def sphereDirichletZonalKernel_degreeBoundedSOS {n : ℕ}
    (p k : ℕ) (y : Fin n → ℝ) :
    DegreeBoundedSOS (sphereDirichletZonalKernel p k y) (p * k) where
  N := 1
  P := fun _ ↦ sphereDirichletZonalRoot p k y
  decomp := by simp [sphereDirichletZonalKernel]
  degree := fun _ ↦ sphereDirichletZonalRoot_totalDegree_le p k y

/-- Consequently, the kernel section itself has degree at most twice
its square-root degree. -/
theorem sphereDirichletZonalKernel_totalDegree_le {n : ℕ}
    (p k : ℕ) (y : Fin n → ℝ) :
    (sphereDirichletZonalKernel p k y).totalDegree ≤ 2 * (p * k) :=
  (sphereDirichletZonalKernel_degreeBoundedSOS p k y).totalDegree_le_two_mul

/-- A finite positive quadrature of zonal kernel sections. -/
noncomputable def finiteZonalKernelSum {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (w i) * sphereDirichletZonalKernel p k (y i)

theorem eval_finiteZonalKernelSum {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (finiteZonalKernelSum p k w y) =
      ∑ i, w i *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) := by
  simp [finiteZonalKernelSum, eval_sphereDirichletZonalKernel]

/-- A finite positive quadrature has an explicit SOS witness with the same
root-degree bound as each individual kernel section. -/
noncomputable def finiteZonalKernelSum_degreeBoundedSOS {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    DegreeBoundedSOS (finiteZonalKernelSum p k w y) (p * k) where
  N := N
  P := fun i ↦
    MvPolynomial.C (Real.sqrt (w i)) * sphereDirichletZonalRoot p k (y i)
  decomp := by
    unfold finiteZonalKernelSum sphereDirichletZonalKernel
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, ← MvPolynomial.C_pow, Real.sq_sqrt (hw i)]
  degree := by
    intro i
    calc
      (MvPolynomial.C (Real.sqrt (w i)) *
        sphereDirichletZonalRoot p k (y i)).totalDegree ≤
          (MvPolynomial.C (Real.sqrt (w i))).totalDegree +
            (sphereDirichletZonalRoot p k (y i)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ p * k := by
        simpa using sphereDirichletZonalRoot_totalDegree_le p k (y i)

/-- Applying the finite zonal kernel to sampled values amounts to absorbing the
sampled values into the quadrature weights. -/
noncomputable def finiteZonalKernelImage {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  finiteZonalKernelSum p k (fun i ↦ w i * v (y i)) y

theorem eval_finiteZonalKernelImage {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (finiteZonalKernelImage p k w y v) =
      ∑ i, (w i * v (y i)) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) := by
  simp [finiteZonalKernelImage, eval_finiteZonalKernelSum]

/-- Nonnegative quadrature weights and nonnegative sampled data become an
ordinary SOS without increasing the kernel's square-root degree. -/
noncomputable def finiteZonalKernelImage_degreeBoundedSOS {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v (y i)) :
    DegreeBoundedSOS (finiteZonalKernelImage p k w y v) (p * k) :=
  finiteZonalKernelSum_degreeBoundedSOS p k (fun i ↦ w i * v (y i)) y
    (fun i ↦ mul_nonneg (hw i) (hv i))

/-- This is stated with the repository's shared spherical SOS predicate, also
used by the Choi--Lam results, so the hierarchy levels compare directly. -/
theorem finiteZonalKernelImage_sphereSOSMod {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v (y i)) :
    SphereSOSMod (finiteZonalKernelImage p k w y v) (p * k) :=
  SphereBallTransfers.DegreeBoundedSOS.toSphereSOSMod
    (finiteZonalKernelImage_degreeBoundedSOS p k w y v hw hv)

/-- In particular, the finite positive kernel image is nonnegative on the
repository's algebraic unit sphere. -/
theorem finiteZonalKernelImage_sphereNonnegative {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v (y i)) :
    SphereNonnegative (finiteZonalKernelImage p k w y v) := by
  intro x hx
  exact (finiteZonalKernelImage_sphereSOSMod p k w y v hw hv).nonnegOnSphere hx
end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.FiniteOperator
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Kernel/FiniteOperator.lean

  Finite positive quadrature operators built from zonal Dirichlet kernel sections.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The finite zonal-kernel transform as a linear map from sampled values to
ambient polynomials. -/
noncomputable def finiteZonalKernelOperator {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun a := finiteZonalKernelSum p k (fun i ↦ w i * a i) y
  map_add' := by
    intro a b
    unfold finiteZonalKernelSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, mul_add, map_add]
    ring
  map_smul' := by
    intro c a
    unfold finiteZonalKernelSum
    rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show w i * (c * a i) = c * (w i * a i) by ring, map_mul]
    ring

@[simp] theorem finiteZonalKernelOperator_apply {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (a : Fin N → ℝ) :
    finiteZonalKernelOperator p k w y a =
      finiteZonalKernelSum p k (fun i ↦ w i * a i) y := rfl

theorem eval_finiteZonalKernelOperator {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (a : Fin N → ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (finiteZonalKernelOperator p k w y a) =
      ∑ i, (w i * a i) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) := by
  exact eval_finiteZonalKernelSum p k (fun i ↦ w i * a i) y x
/-- The ambient degree bound does not require positivity of either the weights
or the sampled values. -/
theorem finiteZonalKernelOperator_totalDegree_le' {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (a : Fin N → ℝ) :
    (finiteZonalKernelOperator p k w y a).totalDegree ≤ 2 * (p * k) := by
  change (finiteZonalKernelSum p k (fun i ↦ w i * a i) y).totalDegree ≤ _
  unfold finiteZonalKernelSum
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  calc
    (MvPolynomial.C (w i * a i) *
        sphereDirichletZonalKernel p k (y i)).totalDegree ≤
      (MvPolynomial.C (w i * a i)).totalDegree +
        (sphereDirichletZonalKernel p k (y i)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 2 * (p * k) := by
      simpa only [MvPolynomial.totalDegree_C, zero_add] using
        sphereDirichletZonalKernel_totalDegree_le p k (y i)
    _ = 2 * (p * k) := by simp

/-- The finite operator sends the nonnegative orthant to ordinary SOS
polynomials of root degree at most `p*k`. -/
noncomputable def finiteZonalKernelOperator_degreeBoundedSOS {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (a : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) :
    DegreeBoundedSOS (finiteZonalKernelOperator p k w y a) (p * k) :=
  finiteZonalKernelSum_degreeBoundedSOS p k (fun i ↦ w i * a i) y
    (fun i ↦ mul_nonneg (hw i) (ha i))

/-- The comparison-facing form of positivity uses the same `SphereSOSMod`
hierarchy predicate as the Choi--Lam development. -/
theorem finiteZonalKernelOperator_sphereSOSMod {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (a : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) :
    SphereSOSMod (finiteZonalKernelOperator p k w y a) (p * k) :=
  SphereBallTransfers.DegreeBoundedSOS.toSphereSOSMod
    (finiteZonalKernelOperator_degreeBoundedSOS p k w y a hw ha)

/-- Every output produced from nonnegative weights and data has ambient degree
at most twice the kernel root degree. -/
theorem finiteZonalKernelOperator_totalDegree_le {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (a : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) :
    (finiteZonalKernelOperator p k w y a).totalDegree ≤ 2 * (p * k) :=
  (finiteZonalKernelOperator_degreeBoundedSOS p k w y a hw ha).totalDegree_le_two_mul

/-- A sampled function is transformed by applying the linear operator to its
vector of values at the quadrature nodes. -/
theorem finiteZonalKernelImage_eq_operator {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) :
    finiteZonalKernelImage p k w y v =
      finiteZonalKernelOperator p k w y (fun i ↦ v (y i)) := rfl

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.FiniteDegree
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/FiniteDegree.lean

  Finite-dimensional polynomial functions on the sphere.  The codomain stores
  restrictions as functions, so the sphere sup norm is no longer confused with
  a norm on an arbitrary ambient representative.
-/







open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- Every seminorm on a finite-dimensional real normed space is bounded by the
ambient norm.  This elementary basis estimate is useful when the seminorm is
defined algebraically and continuity has not been packaged separately. -/
theorem seminorm_bound_of_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (q : Seminorm ℝ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : V, q x ≤ C * ‖x‖ := by
  classical
  let b := Module.Free.chooseBasis ℝ V
  letI := FiniteDimensional.fintypeBasisIndex b
  let e : V →ₗ[ℝ] (Module.Free.ChooseBasisIndex ℝ V → ℝ) := b.equivFun
  let eCLM : V →L[ℝ] (Module.Free.ChooseBasisIndex ℝ V → ℝ) :=
    ⟨e, e.continuous_of_finiteDimensional⟩
  let S : ℝ := ∑ i, q (b i)
  let C : ℝ := max 1 (S * ‖eCLM‖)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x
  have hsum (s : Finset (Module.Free.ChooseBasisIndex ℝ V))
      (f : Module.Free.ChooseBasisIndex ℝ V → V) :
      q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [ha, not_false_eq_true, Finset.sum_insert]
        exact (map_add_le_add q _ _).trans (add_le_add_right ih _)
  calc
    q x = q (∑ i, (b.repr x i) • b i) := by rw [b.sum_repr]
    _ ≤ ∑ i, q ((b.repr x i) • b i) := by
      simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using
        hsum Finset.univ (fun i ↦ (b.repr x i) • b i)
    _ = ∑ i, |b.repr x i| * q (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖eCLM x‖ * q (b i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right
      · change |(eCLM x) i| ≤ ‖eCLM x‖
        exact norm_le_pi_norm (eCLM x) i
      · exact apply_nonneg q _
    _ = ‖eCLM x‖ * S := by rw [Finset.mul_sum]
    _ ≤ (‖eCLM‖ * ‖x‖) * S := by
      apply mul_le_mul_of_nonneg_right (eCLM.le_opNorm x)
      dsimp only [S]
      positivity
    _ = (S * ‖eCLM‖) * ‖x‖ := by ring
    _ ≤ C * ‖x‖ := by
      dsimp only [C]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

/-- The algebraic sphere carries the compact-space instance used for continuous-function norms. -/
noncomputable instance sphereSetCompactSpace (n : ℕ) : CompactSpace (sphereSet n) :=
  isCompact_iff_compactSpace.mp sphereSet_compact


/-- Restriction/evaluation of ambient polynomials as continuous functions on the sphere. -/
def sphereRestrictionLinear (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] C(sphereSet n, ℝ) where
  toFun p :=
    ⟨fun x ↦ MvPolynomial.eval x.1 p,
      (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
  map_add' p q := by
    ext x
    simp
  map_smul' c p := by
    ext x
    simp

@[simp] theorem sphereRestrictionLinear_apply (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (x : sphereSet n) :
    sphereRestrictionLinear n p x = MvPolynomial.eval x.1 p := rfl

/-- The ambient sphere sup norm is exactly the genuine norm of the restricted continuous
function. -/
theorem norm_sphereRestrictionLinear_eq (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    ‖sphereRestrictionLinear n p‖ = sphereSupNorm p := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (sphereSupNorm_nonneg hn p)]
    intro x
    simpa [Real.norm_eq_abs] using sphereSupNorm_eval_le p x.1 x.2
  · apply sphereSupNorm_le_of_bound hn
    intro x hx
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (sphereRestrictionLinear n p) ⟨x, hx⟩

/-- Vanishing of the sphere seminorm is exactly pointwise vanishing on the sphere. -/
theorem sphereSupNorm_eq_zero_iff (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm p = 0 ↔ ∀ x ∈ sphereSet n, MvPolynomial.eval x p = 0 := by
  constructor
  · intro hp x hx
    have h := sphereSupNorm_eval_le p x hx
    rw [hp] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · intro hp
    apply le_antisymm
    · apply sphereSupNorm_le_of_bound hn
      intro x hx
      simp [hp x hx]
    · exact sphereSupNorm_nonneg hn p


/-- Two ambient polynomials define the same sphere function exactly when their evaluations
agree at every point of the sphere. -/
theorem sphereRestrictionLinear_eq_iff {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    sphereRestrictionLinear n p = sphereRestrictionLinear n q ↔
      ∀ x ∈ sphereSet n, MvPolynomial.eval x p = MvPolynomial.eval x q := by
  constructor
  · intro h x hx
    exact DFunLike.congr_fun h ⟨x, hx⟩
  · intro h
    ext x
    exact h x.1 x.2

/-- Equality of sphere functions is detected by the sup seminorm of the ambient difference. -/
theorem sphereRestrictionLinear_eq_iff_supNorm_sub_eq_zero {n : ℕ} (hn : 0 < n)
    (p q : MvPolynomial (Fin n) ℝ) :
    sphereRestrictionLinear n p = sphereRestrictionLinear n q ↔
      sphereSupNorm (p - q) = 0 := by
  rw [sphereRestrictionLinear_eq_iff, sphereSupNorm_eq_zero_iff hn]
  constructor
  · intro h x hx
    simp [h x hx]
  · intro h x hx
    have hzero := h x hx
    simp only [map_sub] at hzero
    linarith


/-- Multiples of the sphere equation restrict to the zero function. -/
@[simp] theorem sphereRestrictionLinear_relation_mul {n : ℕ}
    (a : MvPolynomial (Fin n) ℝ) :
    sphereRestrictionLinear n (sphereRelation n * a) = 0 := by
  ext x
  simp [eval_sphereRelation_of_mem x.2]

/-- Restriction is unchanged after adding a multiple of the sphere equation. -/
@[simp] theorem sphereRestrictionLinear_add_relation_mul {n : ℕ}
    (p a : MvPolynomial (Fin n) ℝ) :
    sphereRestrictionLinear n (p + sphereRelation n * a) = sphereRestrictionLinear n p := by
  simp

/-- Rotation derivations act internally on ambient polynomials of total degree at most
`D`.  This is the finite-dimensional operator used by the C6 norm and kernel arguments. -/
def restrictedRotationDeriv (D : ℕ) (i j : Fin n) :
    Module.End ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ D) where
  toFun p :=
    ⟨rotationDeriv i j p.1,
      (MvPolynomial.mem_restrictTotalDegree (Fin n) D _).mpr
        ((rotationDeriv_totalDegree_le i j p.1).trans
          ((MvPolynomial.mem_restrictTotalDegree (Fin n) D p.1).mp p.2))⟩
  map_add' p q := by
    apply Subtype.ext
    exact rotationDeriv_add i j p.1 q.1
  map_smul' c p := by
    apply Subtype.ext
    exact rotationDeriv_smul i j c p.1

@[simp] theorem restrictedRotationDeriv_apply (D : ℕ) (i j : Fin n)
    (p : MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :
    (restrictedRotationDeriv D i j p).1 = rotationDeriv i j p.1 := rfl

/-- The sphere sup seminorm restricted to ambient degree at most `D`. -/
def restrictedSphereSupSeminorm (hn : 0 < n) (D : ℕ) :
    Seminorm ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :=
  (sphereSupSeminorm hn).comp
    (MvPolynomial.restrictTotalDegree (Fin n) ℝ D).subtype

@[simp] theorem restrictedSphereSupSeminorm_apply (hn : 0 < n) (D : ℕ)
    (p : MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :
    restrictedSphereSupSeminorm hn D p = sphereSupNorm p.1 := rfl

/-- The rotational C6 seminorm restricted to ambient degree at most `D`. -/
def restrictedSphereC6Seminorm (hn : 0 < n) (D : ℕ) :
    Seminorm ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :=
  (sphereC6Seminorm hn).comp
    (MvPolynomial.restrictTotalDegree (Fin n) ℝ D).subtype

@[simp] theorem restrictedSphereC6Seminorm_apply (hn : 0 < n) (D : ℕ)
    (p : MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :
    restrictedSphereC6Seminorm hn D p = sphereC6Norm p.1 := rfl

/-- The space of sphere restrictions of ambient polynomials of total degree at most `D`. -/
def spherePolynomialSpace (n D : ℕ) : Submodule ℝ C(sphereSet n, ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin n) ℝ D).map (sphereRestrictionLinear n)

/-- Restriction from bounded-degree ambient representatives onto the actual space of
bounded-degree polynomial functions on the sphere. -/
def boundedSphereRestriction (n D : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin n) ℝ D →ₗ[ℝ]
      spherePolynomialSpace n D where
  toFun p :=
    ⟨sphereRestrictionLinear n p.1, by
      exact ⟨p.1, p.2, rfl⟩⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (sphereRestrictionLinear n) p.1 q.1
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (sphereRestrictionLinear n) c p.1

@[simp] theorem boundedSphereRestriction_apply (n D : ℕ)
    (p : MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :
    (boundedSphereRestriction n D p).1 = sphereRestrictionLinear n p.1 := rfl

/-- Every bounded-degree polynomial function has a bounded-degree ambient
representative. -/
theorem boundedSphereRestriction_surjective (n D : ℕ) :
    Function.Surjective (boundedSphereRestriction n D) := by
  intro F
  rcases F.2 with ⟨p, hp, hrestr⟩
  refine ⟨⟨p, hp⟩, ?_⟩
  apply Subtype.ext
  exact hrestr

/-- A noncomputably chosen linear bounded-degree representative of each sphere
polynomial function. This is a right inverse to bounded restriction. -/
noncomputable def boundedSphereRepresentative (n D : ℕ) :
    spherePolynomialSpace n D →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin n) ℝ D :=
  Classical.choose <|
    (boundedSphereRestriction n D).exists_rightInverse_of_surjective <|
      LinearMap.range_eq_top.mpr (boundedSphereRestriction_surjective n D)

@[simp] theorem boundedSphereRestriction_boundedSphereRepresentative
    (n D : ℕ) (v : spherePolynomialSpace n D) :
    boundedSphereRestriction n D (boundedSphereRepresentative n D v) = v := by
  have h :=
    Classical.choose_spec <|
      (boundedSphereRestriction n D).exists_rightInverse_of_surjective <|
        LinearMap.range_eq_top.mpr (boundedSphereRestriction_surjective n D)
  exact LinearMap.congr_fun h v

/-- Membership in the bounded-degree sphere polynomial space is represented by an ambient
polynomial with the same degree bound. -/
theorem mem_spherePolynomialSpace_iff {n D : ℕ} (F : C(sphereSet n, ℝ)) :
    F ∈ spherePolynomialSpace n D ↔
      ∃ p : MvPolynomial (Fin n) ℝ,
        p.totalDegree ≤ D ∧ sphereRestrictionLinear n p = F := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) D p).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) D p).mpr hp, rfl⟩

/-- Constant functions belong to every bounded-degree sphere polynomial space. -/
def spherePolynomialConst (n D : ℕ) (c : ℝ) : spherePolynomialSpace n D :=
  ⟨ContinuousMap.const (sphereSet n) c, by
    rw [mem_spherePolynomialSpace_iff]
    refine ⟨MvPolynomial.C c, by simp, ?_⟩
    ext x
    simp⟩

@[simp] theorem spherePolynomialConst_apply (n D : ℕ) (c : ℝ)
    (x : sphereSet n) :
    (spherePolynomialConst n D c).1 x = c := rfl

@[simp] theorem spherePolynomialConst_zero (n D : ℕ) :
    spherePolynomialConst n D 0 = 0 := by
  apply Subtype.ext
  ext x
  simp [spherePolynomialConst]

@[simp] theorem spherePolynomialConst_add (n D : ℕ) (a b : ℝ) :
    spherePolynomialConst n D (a + b) =
      spherePolynomialConst n D a + spherePolynomialConst n D b := by
  apply Subtype.ext
  ext x
  simp [spherePolynomialConst]

@[simp] theorem spherePolynomialConst_smul (n D : ℕ) (a b : ℝ) :
    spherePolynomialConst n D (a * b) =
      a • spherePolynomialConst n D b := by
  apply Subtype.ext
  ext x
  simp [spherePolynomialConst]

/-- The bounded-degree sphere polynomial space is finite-dimensional. -/
instance spherePolynomialSpace_finiteDimensional (n D : ℕ) :
    FiniteDimensional ℝ (spherePolynomialSpace n D) :=
  Module.Finite.map (MvPolynomial.restrictTotalDegree (Fin n) ℝ D)
    (sphereRestrictionLinear n)

/-- An injective operator on the bounded-degree sphere polynomial space is surjective. -/
theorem spherePolynomialEnd_surjective {n D : ℕ}
    (T : Module.End ℝ (spherePolynomialSpace n D))
    (hT : Function.Injective T) : Function.Surjective T :=
  LinearMap.surjective_of_injective hT

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.SphereIdeal
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/SphereIdeal.lean

  Algebraic infrastructure for the optional ambient-representative compatibility
  theorem.  The main analytic construction works with polynomial functions on the
  sphere; this file supplies the polynomial identity principle needed to compare
  those functions with certificates modulo the defining sphere equation.
-/





open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A real multivariate polynomial which vanishes on an open coordinate cube is
identically zero.  This is a direct specialization of mathlib's infinite-box
polynomial identity theorem. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_openCube
    {sigma : Type*} [Finite sigma]
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (p : MvPolynomial sigma ℝ)
    (hp : ∀ x : sigma → ℝ,
      (∀ i, |x i| < epsilon) → MvPolynomial.eval x p = 0) :
    p = 0 := by
  apply MvPolynomial.funext_set (fun _ ↦ Set.Ioo (-epsilon) epsilon)
    (fun _ ↦ Set.Ioo_infinite (by linarith))
  intro x hx
  apply hp x
  intro i
  exact abs_lt.mpr (hx i (Set.mem_univ i))

/-- The cube of radius `1 / (m + 1)` lies strictly inside the Euclidean unit
ball in `ℝ^m`. -/
theorem sum_sq_lt_one_of_mem_openCube (m : ℕ) (x : Fin m → ℝ)
    (hx : ∀ i, |x i| < 1 / (m + 1 : ℝ)) :
    ∑ i, x i ^ 2 < 1 := by
  have hden : 0 < (m + 1 : ℝ) := by positivity
  have hterm (i : Fin m) : x i ^ 2 ≤ (1 / (m + 1 : ℝ)) ^ 2 := by
    have hi := hx i
    have habsnonneg : 0 ≤ |x i| := abs_nonneg _
    have hright : 0 ≤ 1 / (m + 1 : ℝ) := (div_pos zero_lt_one hden).le
    nlinarith [sq_abs (x i)]
  calc
    ∑ i, x i ^ 2 ≤ ∑ _i : Fin m, (1 / (m + 1 : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (m : ℝ) * (1 / (m + 1 : ℝ)) ^ 2 := by simp
    _ < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      apply (div_lt_iff₀ (sq_pos_of_pos hden)).2
      have hm : (m : ℝ) < m + 1 := by norm_num
      nlinarith [sq_nonneg (m : ℝ)]

/-- The defining sphere equation in `m + 1` variables, viewed as a monic
quadratic in the zeroth variable. -/
def sphereRelationUPolynomial (m : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℝ) :=
  Polynomial.X ^ 2 +
    Polynomial.C ((∑ i : Fin m, (MvPolynomial.X i) ^ 2) - 1)

theorem sphereRelationUPolynomial_monic (m : ℕ) :
    (sphereRelationUPolynomial m).Monic :=
  Polynomial.monic_X_pow_add_C _ (by norm_num)

/-- The standard sphere relation becomes the expected monic quadratic under
mathlib's `Fin (m + 1)` univariate-polynomial equivalence. -/
theorem finSuccEquiv_sphereRelation (m : ℕ) :
    MvPolynomial.finSuccEquiv ℝ m
        (SphereBallTransfers.sphereRelation (m + 1)) =
      sphereRelationUPolynomial m := by
  unfold SphereBallTransfers.sphereRelation SphereBallTransfers.sphereQuadratic
    sphereRelationUPolynomial
  rw [map_sub, map_sum]
  simp [Fin.sum_univ_succ, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ, map_pow]
  ring

/-- A real polynomial in a positive number of variables which vanishes on the
unit sphere is divisible by its defining quadratic. The proof divides in the zeroth
variable, evaluates the linear remainder at the two square-root branches over an open
cube, and uses polynomial identity. -/
theorem sphere_vanishing_dvd_relation (m : ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℝ)
    (hp : ∀ x ∈ SphereBallTransfers.sphereSet (m + 1),
      MvPolynomial.eval x p = 0) :
    ∃ a, p = SphereBallTransfers.sphereRelation (m + 1) * a := by
  let rel := sphereRelationUPolynomial m
  let P := MvPolynomial.finSuccEquiv ℝ m p
  let rem := P %ₘ rel
  have hmonic : rel.Monic := sphereRelationUPolynomial_monic m
  have hreldegr : rel.degree = (2 : WithBot ℕ) :=
    Polynomial.degree_X_pow_add_C (by norm_num) _
  have hremdeg : rem.degree ≤ (1 : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt P hmonic
    rw [hreldegr] at hlt
    by_cases hzero : rem = 0
    · simp [hzero]
    · rw [Polynomial.degree_eq_natDegree hzero]
      rw [Polynomial.degree_eq_natDegree hzero] at hlt
      norm_cast at hlt ⊢
      omega
  have hremform : rem =
      Polynomial.C (rem.coeff 1) * Polynomial.X +
        Polynomial.C (rem.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hremdeg
  have hcoeffeval (y : Fin m → ℝ)
      (hy : ∀ i, |y i| < 1 / (m + 1 : ℝ)) :
      MvPolynomial.eval y (rem.coeff 1) = 0 ∧
        MvPolynomial.eval y (rem.coeff 0) = 0 := by
    have hsumlt := sum_sq_lt_one_of_mem_openCube m y hy
    let t : ℝ := Real.sqrt (1 - ∑ i, y i ^ 2)
    have htpos : 0 < t := Real.sqrt_pos.2 (sub_pos.mpr hsumlt)
    have htsq : t ^ 2 = 1 - ∑ i, y i ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr hsumlt.le)
    have hsphere_pos :
        Fin.cons t y ∈ SphereBallTransfers.sphereSet (m + 1) := by
      simp only [SphereBallTransfers.sphereSet,
        SphereBallTransfers.sphereQuadratic, Set.mem_setOf_eq, map_sum,
        map_pow, eval_X]
      rw [Fin.sum_univ_succ]
      change t ^ 2 + ∑ i, y i ^ 2 = 1
      linarith
    have hsphere_neg :
        Fin.cons (-t) y ∈ SphereBallTransfers.sphereSet (m + 1) := by
      simp only [SphereBallTransfers.sphereSet,
        SphereBallTransfers.sphereQuadratic, Set.mem_setOf_eq, map_sum,
        map_pow, eval_X]
      rw [Fin.sum_univ_succ]
      change (-t) ^ 2 + ∑ i, y i ^ 2 = 1
      nlinarith
    have hPpos :
        Polynomial.eval t (Polynomial.map (MvPolynomial.eval y) P) = 0 := by
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      exact hp _ hsphere_pos
    have hPneg :
        Polynomial.eval (-t) (Polynomial.map (MvPolynomial.eval y) P) = 0 := by
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      exact hp _ hsphere_neg
    have hrelpos :
        Polynomial.eval t (Polynomial.map (MvPolynomial.eval y) rel) = 0 := by
      change Polynomial.eval t
        (Polynomial.map (MvPolynomial.eval y)
          (sphereRelationUPolynomial m)) = 0
      rw [← finSuccEquiv_sphereRelation,
        ← MvPolynomial.eval_eq_eval_mv_eval']
      exact SphereBallTransfers.eval_sphereRelation_of_mem hsphere_pos
    have hrelneg :
        Polynomial.eval (-t) (Polynomial.map (MvPolynomial.eval y) rel) = 0 := by
      change Polynomial.eval (-t)
        (Polynomial.map (MvPolynomial.eval y)
          (sphereRelationUPolynomial m)) = 0
      rw [← finSuccEquiv_sphereRelation,
        ← MvPolynomial.eval_eq_eval_mv_eval']
      exact SphereBallTransfers.eval_sphereRelation_of_mem hsphere_neg
    have hdivision := Polynomial.modByMonic_add_div P rel
    have hrempos :
        Polynomial.eval t (Polynomial.map (MvPolynomial.eval y) rem) = 0 := by
      have h := congrArg
        (fun Q ↦ Polynomial.eval t
          (Polynomial.map (MvPolynomial.eval y) Q)) hdivision
      simp only [Polynomial.map_add, Polynomial.map_mul,
        Polynomial.eval_add, Polynomial.eval_mul, hrelpos, zero_mul,
        add_zero, hPpos] at h
      exact h
    have hremneg :
        Polynomial.eval (-t) (Polynomial.map (MvPolynomial.eval y) rem) = 0 := by
      have h := congrArg
        (fun Q ↦ Polynomial.eval (-t)
          (Polynomial.map (MvPolynomial.eval y) Q)) hdivision
      simp only [Polynomial.map_add, Polynomial.map_mul,
        Polynomial.eval_add, Polynomial.eval_mul, hrelneg, zero_mul,
        add_zero, hPneg] at h
      exact h
    rw [hremform] at hrempos hremneg
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hrempos hremneg
    constructor <;> nlinarith
  have hcoeff1 : rem.coeff 1 = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_openCube
      (1 / (m + 1 : ℝ)) (by positivity)
    intro y hy
    exact (hcoeffeval y hy).1
  have hcoeff0 : rem.coeff 0 = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_openCube
      (1 / (m + 1 : ℝ)) (by positivity)
    intro y hy
    exact (hcoeffeval y hy).2
  have hremzero : rem = 0 := by
    rw [hremform, hcoeff1, hcoeff0]
    simp
  have hquot : rel * (P /ₘ rel) = P := by
    calc
      rel * (P /ₘ rel) = 0 + rel * (P /ₘ rel) := by rw [zero_add]
      _ = rem + rel * (P /ₘ rel) := by rw [hremzero]
      _ = P := Polynomial.modByMonic_add_div P rel
  let a := (MvPolynomial.finSuccEquiv ℝ m).symm (P /ₘ rel)
  refine ⟨a, ?_⟩
  apply (MvPolynomial.finSuccEquiv ℝ m).injective
  rw [map_mul, finSuccEquiv_sphereRelation]
  change P = rel * (MvPolynomial.finSuccEquiv ℝ m) a
  rw [show (MvPolynomial.finSuccEquiv ℝ m) a = P /ₘ rel by simp [a]]
  exact hquot.symm

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.FiniteNormalization
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Kernel/FiniteNormalization.lean

  Normalization and approximation identities for finite positive zonal kernels.
-/




open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- A finite quadrature kernel is normalized when its weighted mass is one at
every point of the algebraic unit sphere. -/
def FiniteZonalKernelNormalized {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ) : Prop :=
  ∀ x ∈ sphereSet n,
    ∑ i, w i *
      ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) = 1

/-- A normalized finite kernel reproduces the constant function one on the
sphere. -/
theorem eval_finiteZonalKernelOperator_one {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (h : FiniteZonalKernelNormalized p k w y)
    (x : Fin n → ℝ) (hx : x ∈ sphereSet n) :
    MvPolynomial.eval x
      (finiteZonalKernelOperator p k w y (1 : Fin N → ℝ)) = 1 := by
  rw [eval_finiteZonalKernelOperator]
  simpa using h x hx

/-- Normalization is equivalently the statement that the finite kernel sends one
to the constant-one polynomial function on the sphere. -/
theorem finiteZonalKernelNormalized_iff_restriction {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ) :
    FiniteZonalKernelNormalized p k w y ↔
      sphereRestrictionLinear n
          (finiteZonalKernelOperator p k w y (1 : Fin N → ℝ)) =
        sphereRestrictionLinear n (1 : MvPolynomial (Fin n) ℝ) := by
  rw [sphereRestrictionLinear_eq_iff]
  constructor
  · intro h x hx
    rw [eval_finiteZonalKernelOperator]
    simpa using h x hx
  · intro h x hx
    have hx' := h x hx
    rw [eval_finiteZonalKernelOperator] at hx'
    simpa using hx'

/-- Literal polynomial reproduction of one is sufficient for finite-kernel
normalization. -/
theorem finiteZonalKernelNormalized_of_polynomial_eq {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (hpoly : finiteZonalKernelOperator p k w y (1 : Fin N → ℝ) =
      (1 : MvPolynomial (Fin n) ℝ)) :
    FiniteZonalKernelNormalized p k w y := by
  apply (finiteZonalKernelNormalized_iff_restriction p k w y).2
  rw [hpoly]

/-- It is enough to reproduce one modulo the defining equation of the sphere,
which is the form naturally produced by moment computations. -/
theorem finiteZonalKernelNormalized_of_relation {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (hpoly : ∃ a : MvPolynomial (Fin n) ℝ,
      finiteZonalKernelOperator p k w y (1 : Fin N → ℝ) =
        1 + sphereRelation n * a) :
    FiniteZonalKernelNormalized p k w y := by
  obtain ⟨a, ha⟩ := hpoly
  apply (finiteZonalKernelNormalized_iff_restriction p k w y).2
  rw [ha]
  simp

/-- In positive dimension, normalization is exactly reproduction of one modulo
the principal ideal generated by the sphere equation. -/
theorem finiteZonalKernelNormalized_iff_exists_relation {n N : ℕ}
    (hn : 0 < n) (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ) :
    FiniteZonalKernelNormalized p k w y ↔
      ∃ a : MvPolynomial (Fin n) ℝ,
        finiteZonalKernelOperator p k w y (1 : Fin N → ℝ) =
          1 + sphereRelation n * a := by
  constructor
  · intro h
    cases n with
    | zero => omega
    | succ m =>
        let P :=
          finiteZonalKernelOperator p k w y (1 : Fin N → ℝ) -
            (1 : MvPolynomial (Fin (m + 1)) ℝ)
        have hP : ∀ x ∈ sphereSet (m + 1), MvPolynomial.eval x P = 0 := by
          intro x hx
          dsimp only [P]
          rw [map_sub, eval_finiteZonalKernelOperator_one p k w y h x hx]
          simp
        obtain ⟨a, ha⟩ := sphere_vanishing_dvd_relation m P hP
        refine ⟨a, ?_⟩
        dsimp only [P] at ha
        calc
          finiteZonalKernelOperator p k w y (1 : Fin N → ℝ) =
              (finiteZonalKernelOperator p k w y (1 : Fin N → ℝ) - 1) + 1 := by
                ring
          _ = sphereRelation (m + 1) * a + 1 := by rw [ha]
          _ = 1 + sphereRelation (m + 1) * a := by ring
  · rintro ⟨a, ha⟩
    exact finiteZonalKernelNormalized_of_relation p k w y ⟨a, ha⟩

/-- The approximation error of a normalized finite kernel is the weighted
average of increments from the base point to the quadrature nodes. -/
theorem eval_finiteZonalKernelImage_sub {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ)
    (h : FiniteZonalKernelNormalized p k w y)
    (x : Fin n → ℝ) (hx : x ∈ sphereSet n) :
    MvPolynomial.eval x (finiteZonalKernelImage p k w y v) - v x =
      ∑ i, w i * (v (y i) - v x) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) := by
  rw [eval_finiteZonalKernelImage]
  have hn := h x hx
  calc
    (∑ i, (w i * v (y i)) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p)) - v x =
      (∑ i, (w i * v (y i)) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p)) -
        v x * (∑ i, w i *
          ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p)) := by
            rw [hn]
            ring
    _ = ∑ i, w i * (v (y i) - v x) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- If all sampled increments are bounded by epsilon, a normalized positive
kernel has pointwise approximation error at most epsilon. -/
theorem abs_eval_finiteZonalKernelImage_sub_le {n N : ℕ}
    (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h : FiniteZonalKernelNormalized p k w y)
    (x : Fin n → ℝ) (hx : x ∈ sphereSet n)
    (hv : ∀ i, |v (y i) - v x| ≤ ε) :
    |MvPolynomial.eval x (finiteZonalKernelImage p k w y v) - v x| ≤ ε := by
  rw [eval_finiteZonalKernelImage_sub p k w y v h x hx]
  calc
    |∑ i, w i * (v (y i) - v x) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p)| ≤
      ∑ i, |w i * (v (y i) - v x) *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * ε *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p) := by
      apply Finset.sum_le_sum
      intro i _
      have hk :
          0 ≤ ((sphereDirichletPolynomial k).eval
            (∑ j, y i j * x j)) ^ (2 * p) := by
        rw [show 2 * p = p * 2 by omega, pow_mul]
        exact sq_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg (hw i), abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hv i) (hw i)) hk
    _ = ε * (∑ i, w i *
        ((sphereDirichletPolynomial k).eval (∑ j, y i j * x j)) ^ (2 * p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ε := by rw [h x hx, mul_one]

/-- The pointwise increment estimate upgrades to the repository's sphere
restriction seminorm. -/
theorem sphereSupNorm_finiteZonalKernelImage_sub_le {n N : ℕ}
    (hn : 0 < n) (p k : ℕ) (w : Fin N → ℝ) (y : Fin N → Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h : FiniteZonalKernelNormalized p k w y)
    (hinc : ∀ x ∈ sphereSet n, ∀ i,
      |MvPolynomial.eval (y i) f - MvPolynomial.eval x f| ≤ ε) :
    sphereSupNorm
      (finiteZonalKernelImage p k w y (fun z ↦ MvPolynomial.eval z f) - f) ≤ ε := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  rw [map_sub]
  exact abs_eval_finiteZonalKernelImage_sub_le p k w y
    (fun z ↦ MvPolynomial.eval z f) ε hw h x hx (hinc x hx)

end QuarticConvergence
end OptimalConvergenceRates

end
end
