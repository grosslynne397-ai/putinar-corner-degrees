-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G07
import BGHPort.G06
import Mathlib.Analysis.Calculus.ContDiff.Bounds

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.CurvatureParentPatch
section
open Set
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.QuarticConvergence

/-!
# The positive-curvature parent patch

The curvature dichotomy gives a positive Hessian diagonal at the centre of an intrinsically
rescaled parent patch. The estimates in `ParentPatch` are local to the intrinsic unit ball.
This file records quantitative persistence and packages it on a genuinely bounded cylinder.

The tangential bound is essential: `NormalizedLocalSplitInput.cylinder_eq` describes an entire
slab, hence contains arbitrarily distant tangential points in positive tangential dimension.
-/

/-- A local third-derivative bound gives a Lipschitz estimate for the Hessian along a segment. -/
theorem norm_hessian_sub_le_of_third_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 3 f) {x y : E} {M : ℝ}
    (hthird : ∀ z ∈ segment ℝ x y, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ M * dist x y := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ 2 f) :=
    hf.differentiable_iteratedFDeriv (by norm_num)
  have hbound (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) z‖ ≤ M := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hthird z hz
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (s := segment ℝ x y) (x := x) (y := y) (C := M)
    (fun z _ ↦ hdiff z) hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [dist_eq_norm, norm_sub_rev] using hmv

/-- Unit diagonal evaluation loses at most the operator-norm distance of two Hessians. -/
theorem diagonal_hessian_lower_of_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H K : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    {v : E} (hv : ‖v‖ ≤ 1) {a ε : ℝ}
    (ha : a ≤ H ![v, v]) (hdiff : ‖K - H‖ ≤ ε) :
    a - ε ≤ K ![v, v] := by
  have heval :
      ‖(K - H) ![v, v]‖ ≤ ‖K - H‖ * ∏ _ : Fin 2, ‖v‖ :=
    (K - H).le_opNorm _
  have hprod : (∏ _ : Fin 2, ‖v‖) ≤ 1 := by
    simpa using (pow_le_one₀ (norm_nonneg v) hv : ‖v‖ ^ 2 ≤ 1)
  have hsmall : |K ![v, v] - H ![v, v]| ≤ ε := by
    calc
      |K ![v, v] - H ![v, v]| = ‖(K - H) ![v, v]‖ := by
        simp [Real.norm_eq_abs]
      _ ≤ ‖K - H‖ * ∏ _ : Fin 2, ‖v‖ := heval
      _ ≤ ‖K - H‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ ε := by simpa using hdiff
  linarith [neg_le_of_abs_le hsmall]

/-- Ambient radius on which centre curvature `1 / 4` persists as `1 / 8`. -/
def positiveCurvaturePersistenceRadius (C : ℝ) : ℝ :=
  1 / (32 * (C + 1))

theorem positiveCurvaturePersistenceRadius_pos {C : ℝ} (hC : 0 ≤ C) :
    0 < positiveCurvaturePersistenceRadius C := by
  dsimp [positiveCurvaturePersistenceRadius]
  positivity

theorem positiveCurvaturePersistenceRadius_le_one {C : ℝ} (hC : 0 ≤ C) :
    positiveCurvaturePersistenceRadius C ≤ 1 := by
  rw [positiveCurvaturePersistenceRadius,
    div_le_one (by positivity : (0 : ℝ) < 32 * (C + 1))]
  linarith

theorem four_mul_curvatureRadius {C : ℝ} (hC : 0 ≤ C) :
    4 * (C + 1) * positiveCurvaturePersistenceRadius C = 1 / 8 := by
  dsimp [positiveCurvaturePersistenceRadius]
  field_simp
  ring

/-- On the fixed positive-curvature ball the intrinsic parent Hessian varies by at most
`1 / 8`. -/
theorem intrinsicRescaledPatch_hessian_variation_on_curvatureBall
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    {z : Fin n → ℝ} (hz : ‖z‖ ≤ positiveCurvaturePersistenceRadius C) :
    ‖iteratedFDeriv ℝ 2
          (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) z -
        iteratedFDeriv ℝ 2
          (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0‖ ≤
      1 / 8 := by
  let Φ := intrinsicRescaledPatch u c (nonnegativeJetScale u c)
  have hC : 0 ≤ C := hcontrol.constant_nonneg
  have hrOne : positiveCurvaturePersistenceRadius C ≤ 1 :=
    positiveCurvaturePersistenceRadius_le_one hC
  have hsmooth : ContDiff ℝ 3 Φ :=
    (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)).of_le
      (by norm_num)
  have hthird (w : Fin n → ℝ) (hw : w ∈ segment ℝ (0 : Fin n → ℝ) z) :
      ‖iteratedFDeriv ℝ 3 Φ w‖ ≤ 4 * (C + 1) := by
    apply intrinsicRescaledPatch_uniform_deriv_on_unitBall hu hcontrol c hR w
    · have hwz : ‖w - 0‖ ≤ ‖z - 0‖ := norm_sub_le_of_mem_segment hw
      have hwz' : ‖w‖ ≤ ‖z‖ := by simpa only [sub_zero] using hwz
      exact hwz'.trans (hz.trans hrOne)
    · norm_num
  have hvariation := norm_hessian_sub_le_of_third_bound hsmooth hthird
  have hdist : dist (0 : Fin n → ℝ) z = ‖z‖ := by simp [dist_eq_norm]
  rw [hdist] at hvariation
  calc
    ‖iteratedFDeriv ℝ 2 Φ z - iteratedFDeriv ℝ 2 Φ 0‖
        ≤ 4 * (C + 1) * ‖z‖ := hvariation
    _ ≤ 4 * (C + 1) * positiveCurvaturePersistenceRadius C := by gcongr
    _ = 1 / 8 := four_mul_curvatureRadius hC

/-- A positive Hessian diagonal returned by the dichotomy persists on the parent-patch ball. -/
theorem intrinsicRescaledPatch_positive_curvature_on_ball
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    {v : Fin n → ℝ} (hv : ‖v‖ = 1)
    (hcurvature :
      1 / 4 ≤ iteratedFDeriv ℝ 2
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0 ![v, v])
    {z : Fin n → ℝ} (hz : ‖z‖ ≤ positiveCurvaturePersistenceRadius C) :
    1 / 8 ≤ iteratedFDeriv ℝ 2
      (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) z ![v, v] := by
  have h := diagonal_hessian_lower_of_norm_sub_le
    (iteratedFDeriv ℝ 2
      (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0)
    (iteratedFDeriv ℝ 2
      (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) z)
    hv.le hcurvature
    (intrinsicRescaledPatch_hessian_variation_on_curvatureBall
      hu hcontrol c hR hz)
  norm_num at h ⊢
  exact h

/-- A genuinely bounded replacement for the slab in `NormalizedLocalSplitInput`. -/
def boundedSplitCylinder {n : ℕ} (normalRadius tangentialRadius : ℝ) :
    Set (ℝ × (Fin n → ℝ)) :=
  {z | |z.1| ≤ normalRadius ∧ ‖z.2‖ ≤ tangentialRadius}

/-- Positive-curvature data on a bounded cylinder. Endpoint conditions require additional
small-value/recentring information, so they are not smuggled into this interface. -/
structure BoundedCurvatureCylinderData (n : ℕ) where
  function : (ℝ × (Fin n → ℝ)) → ℝ
  normalRadius : ℝ
  tangentialRadius : ℝ
  normalRadius_pos : 0 < normalRadius
  tangentialRadius_pos : 0 < tangentialRadius
  nonnegative : ∀ z, 0 ≤ function z
  contDiff : ContDiff ℝ 6 function
  normal_curvature : ∀ z ∈ boundedSplitCylinder normalRadius tangentialRadius,
    (1 / 4 : ℝ) ≤
      fderiv ℝ (fun w ↦ fderiv ℝ function w (splitNormalDirection n)) z
        (splitNormalDirection n)

/-- Half the ambient persistence radius leaves room for the norm-two coordinate frame. -/
def positiveCurvatureCoordinateRadius (C : ℝ) : ℝ :=
  positiveCurvaturePersistenceRadius C / 2

theorem positiveCurvatureCoordinateRadius_pos {C : ℝ} (hC : 0 ≤ C) :
    0 < positiveCurvatureCoordinateRadius C := by
  exact div_pos (positiveCurvaturePersistenceRadius_pos hC) (by norm_num)

theorem norm_le_of_mem_boundedSplitCylinder_same
    {n : ℕ} {r : ℝ} {z : ℝ × (Fin n → ℝ)}
    (hz : z ∈ boundedSplitCylinder r r) :
    ‖z‖ ≤ r := by
  rw [Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs] using hz.1) hz.2

/-- Doubling restores the `1 / 4` normalization after the `1 / 8` persistence loss. -/
def doubledCurvaturePullback {n : ℕ}
    (Φ : (Fin (n + 1) → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  fun z ↦ 2 * Φ (unitDirectionCoordinateFrame v hv z)

theorem doubledCurvaturePullback_contDiff {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} (hΦ : ContDiff ℝ 6 Φ)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    ContDiff ℝ 6 (doubledCurvaturePullback Φ v hv) := by
  exact contDiff_const.mul (hΦ.comp (unitDirectionCoordinateFrame v hv).contDiff)

theorem doubledCurvaturePullback_normal_curvature {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} (hΦ : ContDiff ℝ 6 Φ)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ
        (fun w ↦ fderiv ℝ (doubledCurvaturePullback Φ v hv) w
          (splitNormalDirection n)) z (splitNormalDirection n) =
      2 * iteratedFDeriv ℝ 2 Φ
        (unitDirectionCoordinateFrame v hv z) ![v, v] := by
  rw [fderiv_directionalFDeriv_eq_iteratedFDeriv_two
    ((doubledCurvaturePullback_contDiff hΦ v hv).of_le (by norm_num))
    z (splitNormalDirection n)]
  let T := unitDirectionCoordinateFrame v hv
  rw [show doubledCurvaturePullback Φ v hv = (2 : ℝ) • (Φ ∘ T) by
      funext x
      simp [doubledCurvaturePullback, T, smul_eq_mul]]
  have hpull : ContDiff ℝ 2 (Φ ∘ T) :=
    (hΦ.of_le (by norm_num)).comp T.contDiff
  rw [iteratedFDeriv_const_smul_apply hpull.contDiffAt]
  rw [smul_apply, smul_eq_mul]
  have hcomp :
      iteratedFDeriv ℝ 2 (Φ ∘ T) z =
        (iteratedFDeriv ℝ 2 Φ (T z)).compContinuousLinearMap
          (fun _ ↦ T.toContinuousLinearMap) := by
    exact T.toContinuousLinearMap.iteratedFDeriv_comp_right
      hΦ z (by norm_num)
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  funext i
  fin_cases i <;> simp [T]

/-- The curvature branch supplies all analytic data on a fixed bounded cylinder. -/
noncomputable def boundedCurvatureCylinderData_of_intrinsic
    {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hcurvature :
      1 / 4 ≤ iteratedFDeriv ℝ 2
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0 ![v, v]) :
    BoundedCurvatureCylinderData n where
  function := doubledCurvaturePullback
    (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) v hv
  normalRadius := positiveCurvatureCoordinateRadius C
  tangentialRadius := positiveCurvatureCoordinateRadius C
  normalRadius_pos := positiveCurvatureCoordinateRadius_pos hcontrol.constant_nonneg
  tangentialRadius_pos := positiveCurvatureCoordinateRadius_pos hcontrol.constant_nonneg
  nonnegative z := by
    exact mul_nonneg (by norm_num)
      (intrinsicRescaledPatch_nonnegative hu.nonnegative c hR
        (unitDirectionCoordinateFrame v hv z))
  contDiff := doubledCurvaturePullback_contDiff
    (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)) v hv
  normal_curvature z hz := by
    rw [doubledCurvaturePullback_normal_curvature
      (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)) v hv z]
    have hzcoord : ‖z‖ ≤ positiveCurvatureCoordinateRadius C :=
      norm_le_of_mem_boundedSplitCylinder_same hz
    have hzambient :
        ‖unitDirectionCoordinateFrame v hv z‖ ≤ positiveCurvaturePersistenceRadius C := by
      calc
        ‖unitDirectionCoordinateFrame v hv z‖ ≤ 2 * ‖z‖ :=
          norm_unitDirectionCoordinateFrame_apply_le_two_mul v hv z
        _ ≤ 2 * positiveCurvatureCoordinateRadius C := by gcongr
        _ = positiveCurvaturePersistenceRadius C := by
          rw [positiveCurvatureCoordinateRadius]
          ring
    have hpersist := intrinsicRescaledPatch_positive_curvature_on_ball
      hu hcontrol c hR hv hcurvature hzambient
    linarith

/-- The tangential radius used for endpoint control is smaller than the normal radius. -/
def positiveCurvatureTangentialRadius (C : ℝ) : ℝ :=
  positiveCurvatureCoordinateRadius C / (128 * (C + 1))

theorem positiveCurvatureTangentialRadius_pos {C : ℝ} (hC : 0 ≤ C) :
    0 < positiveCurvatureTangentialRadius C := by
  rw [positiveCurvatureTangentialRadius]
  exact div_pos (positiveCurvatureCoordinateRadius_pos hC) (by positivity)

theorem positiveCurvatureTangentialRadius_le_coordinateRadius
    {C : ℝ} (hC : 0 ≤ C) :
    positiveCurvatureTangentialRadius C ≤ positiveCurvatureCoordinateRadius C := by
  have ha0 : 0 ≤ positiveCurvatureCoordinateRadius C :=
    (positiveCurvatureCoordinateRadius_pos hC).le
  rw [positiveCurvatureTangentialRadius]
  apply div_le_self ha0
  linarith

/-- A smaller positive-value threshold reserves enough room both for curvature persistence and
for the endpoint derivative signs. -/
def curvaturePreprocessValueThreshold (C : ℝ) : ℝ :=
  (positiveCurvatureCoordinateRadius C / (16 * (C + 1))) ^ 2

theorem curvaturePreprocessValueThreshold_pos {C : ℝ} (hC : 0 ≤ C) :
    0 < curvaturePreprocessValueThreshold C := by
  rw [curvaturePreprocessValueThreshold]
  exact sq_pos_of_pos
    (div_pos (positiveCurvatureCoordinateRadius_pos hC) (by positivity))

theorem curvaturePreprocessValueThreshold_le_curvatureValueThreshold
    {C : ℝ} (hC : 0 ≤ C) :
    curvaturePreprocessValueThreshold C ≤ curvatureValueThreshold C := by
  have ha0 : 0 ≤ positiveCurvatureCoordinateRadius C :=
    (positiveCurvatureCoordinateRadius_pos hC).le
  have ha1 : positiveCurvatureCoordinateRadius C ≤ 1 := by
    calc
      positiveCurvatureCoordinateRadius C
          ≤ positiveCurvaturePersistenceRadius C := by
            rw [positiveCurvatureCoordinateRadius]
            linarith [positiveCurvaturePersistenceRadius_pos hC]
      _ ≤ 1 := positiveCurvaturePersistenceRadius_le_one hC
  have hden : 0 < 16 * (C + 1) := by positivity
  have hquot :
      positiveCurvatureCoordinateRadius C / (16 * (C + 1)) ≤
        1 / (16 * (C + 1)) :=
    div_le_div_of_nonneg_right ha1 hden.le
  exact pow_le_pow_left₀ (div_nonneg ha0 hden.le) hquot 2

/-- A refinement of the existing dichotomy which retains the small-value fact in the curvature
branch. The smaller threshold is harmless because an intermediate value is assigned to the
positive-value branch. -/
theorem intrinsicRescaledPatch_value_or_small_positive_curvature
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) :
    curvaturePreprocessValueThreshold C ≤
        intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 ∨
      intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 <
          curvaturePreprocessValueThreshold C ∧
        ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
          1 / 4 ≤ iteratedFDeriv ℝ 2
            (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0 ![v, v] := by
  let Φ := intrinsicRescaledPatch u c (nonnegativeJetScale u c)
  by_cases hvalue : curvaturePreprocessValueThreshold C ≤ Φ 0
  · exact Or.inl hvalue
  · right
    refine ⟨lt_of_not_ge hvalue, ?_⟩
    rcases intrinsicRescaledPatch_value_or_positive_curvature hu hcontrol c hR with
      hold | hcurv
    · exfalso
      apply hvalue
      exact (curvaturePreprocessValueThreshold_le_curvatureValueThreshold
        hcontrol.constant_nonneg).trans hold
    · exact hcurv

/-- At the centre, intrinsic fourth-order rescaling preserves the scale-free first-derivative
estimate from `NonnegativeJetControl`. -/
theorem norm_fderiv_intrinsicRescaledPatch_zero_le
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) :
    ‖fderiv ℝ (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0‖ ≤
      C * Real.sqrt
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0) := by
  let R := nonnegativeJetScale u c
  have hscale := intrinsicRescaledPatch_iteratedFDeriv_le
    hu.contDiff c hR (j := 1) (by norm_num) (0 : Fin n → ℝ)
  have hfirst := hcontrol.first c
  rw [← norm_iteratedFDeriv_one]
  calc
    ‖iteratedFDeriv ℝ 1 (intrinsicRescaledPatch u c R) 0‖
        ≤ (R ^ 4)⁻¹ * ‖iteratedFDeriv ℝ 1 u (c + R • (0 : Fin n → ℝ))‖ *
            R ^ 1 := hscale
    _ = (R ^ 4)⁻¹ * ‖iteratedFDeriv ℝ 1 u c‖ * R := by simp
    _ ≤ (R ^ 4)⁻¹ * (C * R * Real.sqrt (u c)) * R := by
      gcongr
    _ = C * (R ^ 2)⁻¹ * Real.sqrt (u c) := by
      field_simp [hR.ne']
    _ = C * Real.sqrt (intrinsicRescaledPatch u c R 0) := by
      rw [sqrt_intrinsicRescaledPatch_zero c hR]
      simp only [R]
      ring

/-- A local Hessian bound makes the first iterated derivative Lipschitz along a segment. -/
theorem norm_iteratedFDeriv_one_sub_le_of_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x y : E} {M : ℝ}
    (hsecond : ∀ z ∈ segment ℝ x y, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x‖ ≤ M * dist x y := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ 1 f) :=
    hf.differentiable_iteratedFDeriv (by norm_num)
  have hbound (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ (iteratedFDeriv ℝ 1 f) z‖ ≤ M := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hsecond z hz
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (s := segment ℝ x y) (x := x) (y := y) (C := M)
    (fun z _ ↦ hdiff z) hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [dist_eq_norm, norm_sub_rev] using hmv

/-- Exact normal first derivative of the doubled canonical-frame pullback. -/
theorem doubledCurvaturePullback_normal_fderiv {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} (hΦ : ContDiff ℝ 6 Φ)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (doubledCurvaturePullback Φ v hv) z (splitNormalDirection n) =
      2 * fderiv ℝ Φ (unitDirectionCoordinateFrame v hv z) v := by
  let T := unitDirectionCoordinateFrame v hv
  rw [← iteratedFDeriv_one_apply
    (f := doubledCurvaturePullback Φ v hv) (x := z)
    (m := fun _ ↦ splitNormalDirection n)]
  rw [← iteratedFDeriv_one_apply
    (f := Φ) (x := T z) (m := fun _ ↦ v)]
  rw [show doubledCurvaturePullback Φ v hv = (2 : ℝ) • (Φ ∘ T) by
      funext x
      simp [doubledCurvaturePullback, T, smul_eq_mul]]
  have hpull : ContDiff ℝ 1 (Φ ∘ T) :=
    (hΦ.of_le (by norm_num)).comp T.contDiff
  rw [iteratedFDeriv_const_smul_apply
    (i := 1) (a := (2 : ℝ)) (f := Φ ∘ T) (x := z) hpull.contDiffAt]
  rw [smul_apply, smul_eq_mul]
  have hcomp :
      iteratedFDeriv ℝ 1 (Φ ∘ T) z =
        (iteratedFDeriv ℝ 1 Φ (T z)).compContinuousLinearMap
          (fun _ ↦ T.toContinuousLinearMap) := by
    exact T.toContinuousLinearMap.iteratedFDeriv_comp_right hΦ z (by norm_num)
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  funext i
  fin_cases i
  simp [T]

/-- Normal derivative of the doubled pullback at the coordinate origin is small in the
small-value curvature branch. -/
theorem abs_doubledCurvaturePullback_normal_fderiv_zero_le
    {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hsmall :
      intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 <
        curvaturePreprocessValueThreshold C) :
    |fderiv ℝ
        (doubledCurvaturePullback
          (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) v hv)
        0 (splitNormalDirection n)| ≤
      positiveCurvatureCoordinateRadius C / 8 := by
  let Φ := intrinsicRescaledPatch u c (nonnegativeJetScale u c)
  let a := positiveCurvatureCoordinateRadius C
  let q := a / (16 * (C + 1))
  have hC : 0 ≤ C := hcontrol.constant_nonneg
  have ha : 0 < a := positiveCurvatureCoordinateRadius_pos hC
  have hq : 0 < q := by dsimp [q]; positivity
  have hΦ0 : 0 ≤ Φ 0 := intrinsicRescaledPatch_nonnegative hu.nonnegative c hR 0
  have hsqrtSq : Real.sqrt (Φ 0) ^ 2 = Φ 0 := Real.sq_sqrt hΦ0
  have hsqrt : Real.sqrt (Φ 0) ≤ q := by
    have hlt : Φ 0 < q ^ 2 := by simpa [Φ, q, a, curvaturePreprocessValueThreshold] using hsmall
    nlinarith [Real.sqrt_nonneg (Φ 0), sq_nonneg (Real.sqrt (Φ 0) - q)]
  have hgrad : ‖fderiv ℝ Φ 0‖ ≤ C * Real.sqrt (Φ 0) := by
    simpa [Φ] using norm_fderiv_intrinsicRescaledPatch_zero_le hu hcontrol c hR
  have heval : ‖fderiv ℝ Φ 0 v‖ ≤ ‖fderiv ℝ Φ 0‖ := by
    calc
      ‖fderiv ℝ Φ 0 v‖ ≤ ‖fderiv ℝ Φ 0‖ * ‖v‖ :=
        (fderiv ℝ Φ 0).le_opNorm v
      _ = ‖fderiv ℝ Φ 0‖ := by rw [hv, mul_one]
  rw [doubledCurvaturePullback_normal_fderiv
    (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)) v hv]
  simp only [map_zero]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Real.norm_eq_abs]
  calc
    2 * ‖fderiv ℝ Φ 0 v‖ ≤ 2 * ‖fderiv ℝ Φ 0‖ := by gcongr
    _ ≤ 2 * (C * Real.sqrt (Φ 0)) := by gcongr
    _ ≤ 2 * (C * q) := by gcongr
    _ ≤ a / 8 := by
      dsimp [q]
      have hCp : 0 < C + 1 := by linarith
      have hratio : C * (C + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hCp]
        linarith
      calc
        2 * (C * (a / (16 * (C + 1)))) =
            (a / 8) * (C * (C + 1)⁻¹) := by
              field_simp [hCp.ne']
              ring
        _ ≤ (a / 8) * 1 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = a / 8 := mul_one _

/-- Directional first derivatives vary by at most the Hessian operator bound times distance. -/
theorem abs_fderiv_apply_sub_le_of_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x y v : E} (hv : ‖v‖ ≤ 1) {M : ℝ}
    (hsecond : ∀ z ∈ segment ℝ x y, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) :
    |fderiv ℝ f y v - fderiv ℝ f x v| ≤ M * dist x y := by
  have hvariation :=
    norm_iteratedFDeriv_one_sub_le_of_hessian_bound hf hsecond
  have heval :
      ‖(iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x) (fun _ ↦ v)‖ ≤
        ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x‖ *
          ∏ _ : Fin 1, ‖v‖ :=
    (iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x).le_opNorm _
  calc
    |fderiv ℝ f y v - fderiv ℝ f x v| =
        ‖(iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x) (fun _ ↦ v)‖ := by
      simp [iteratedFDeriv_one_apply, Real.norm_eq_abs]
    _ ≤ ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x‖ *
          ∏ _ : Fin 1, ‖v‖ := heval
    _ ≤ ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x‖ * 1 := by
      gcongr
      simpa using hv
    _ ≤ M * dist x y := by simpa using hvariation

/-- The normal derivative stays within `a / 4` of zero on the bounded tangential centre
slice. This is the quantitative input needed to obtain endpoint signs from positive curvature. -/
theorem abs_doubledCurvaturePullback_normal_fderiv_centerSlice_le
    {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hsmall :
      intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 <
        curvaturePreprocessValueThreshold C)
    (y : Fin n → ℝ) (hy : ‖y‖ ≤ positiveCurvatureTangentialRadius C) :
    |fderiv ℝ
        (doubledCurvaturePullback
          (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) v hv)
        (0, y) (splitNormalDirection n)| ≤
      positiveCurvatureCoordinateRadius C / 4 := by
  let Φ := intrinsicRescaledPatch u c (nonnegativeJetScale u c)
  let T := unitDirectionCoordinateFrame v hv
  let a := positiveCurvatureCoordinateRadius C
  let b := positiveCurvatureTangentialRadius C
  let p : ℝ × (Fin n → ℝ) := (0, y)
  have hC : 0 ≤ C := hcontrol.constant_nonneg
  have ha : 0 < a := positiveCurvatureCoordinateRadius_pos hC
  have hb_le_a : b ≤ a := positiveCurvatureTangentialRadius_le_coordinateRadius hC
  have hpNorm : ‖p‖ = ‖y‖ := by simp [p, Prod.norm_def]
  have hTp :
      ‖T p‖ ≤ positiveCurvaturePersistenceRadius C := by
    calc
      ‖T p‖ ≤ 2 * ‖p‖ :=
        norm_unitDirectionCoordinateFrame_apply_le_two_mul v hv p
      _ = 2 * ‖y‖ := by rw [hpNorm]
      _ ≤ 2 * b := by gcongr
      _ ≤ 2 * a := by gcongr
      _ = positiveCurvaturePersistenceRadius C := by
        dsimp [a]
        rw [positiveCurvatureCoordinateRadius]
        ring
  have hrOne : positiveCurvaturePersistenceRadius C ≤ 1 :=
    positiveCurvaturePersistenceRadius_le_one hC
  have hsecond (w : Fin (n + 1) → ℝ)
      (hw : w ∈ segment ℝ (0 : Fin (n + 1) → ℝ) (T p)) :
      ‖iteratedFDeriv ℝ 2 Φ w‖ ≤ 4 * (C + 1) := by
    apply intrinsicRescaledPatch_uniform_deriv_on_unitBall hu hcontrol c hR w
    · have hwp : ‖w - 0‖ ≤ ‖T p - 0‖ := norm_sub_le_of_mem_segment hw
      have hwp' : ‖w‖ ≤ ‖T p‖ := by simpa only [sub_zero] using hwp
      exact hwp'.trans (hTp.trans hrOne)
    · norm_num
  have hambient :
      |fderiv ℝ Φ (T p) v - fderiv ℝ Φ 0 v| ≤
        4 * (C + 1) * dist (0 : Fin (n + 1) → ℝ) (T p) :=
    abs_fderiv_apply_sub_le_of_hessian_bound
      ((intrinsicRescaledPatch_contDiff hu.contDiff c
        (nonnegativeJetScale u c)).of_le (by norm_num)) hv.le hsecond
  have hambient' :
      |fderiv ℝ Φ (T p) v - fderiv ℝ Φ 0 v| ≤
        2 * (C + 1) * 4 * b := by
    calc
      |fderiv ℝ Φ (T p) v - fderiv ℝ Φ 0 v|
          ≤ 4 * (C + 1) * dist (0 : Fin (n + 1) → ℝ) (T p) := hambient
      _ = 4 * (C + 1) * ‖T p‖ := by simp [dist_eq_norm]
      _ ≤ 4 * (C + 1) * (2 * b) := by
        gcongr
        calc
          ‖T p‖ ≤ 2 * ‖p‖ :=
            norm_unitDirectionCoordinateFrame_apply_le_two_mul v hv p
          _ = 2 * ‖y‖ := by rw [hpNorm]
          _ ≤ 2 * b := by gcongr
      _ = 2 * (C + 1) * 4 * b := by ring
  have hnormalVariation :
      |fderiv ℝ (doubledCurvaturePullback Φ v hv) p (splitNormalDirection n) -
        fderiv ℝ (doubledCurvaturePullback Φ v hv) 0 (splitNormalDirection n)| ≤
          a / 8 := by
    rw [doubledCurvaturePullback_normal_fderiv
      (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)) v hv p]
    rw [doubledCurvaturePullback_normal_fderiv
      (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)) v hv 0]
    simp only [map_zero]
    rw [show 2 * fderiv ℝ Φ (T p) v - 2 * fderiv ℝ Φ 0 v =
      2 * (fderiv ℝ Φ (T p) v - fderiv ℝ Φ 0 v) by ring]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |fderiv ℝ Φ (T p) v - fderiv ℝ Φ 0 v|
          ≤ 2 * (2 * (C + 1) * 4 * b) := by gcongr
      _ = a / 8 := by
        dsimp [a, b, positiveCurvatureTangentialRadius]
        have hCp : C + 1 ≠ 0 := ne_of_gt (by linarith)
        field_simp [hCp]
        ring
  have hcenter :
      |fderiv ℝ (doubledCurvaturePullback Φ v hv) 0
        (splitNormalDirection n)| ≤ a / 8 := by
    simpa [Φ, a] using
      abs_doubledCurvaturePullback_normal_fderiv_zero_le
        hu hcontrol c hR v hv hsmall
  calc
    |fderiv ℝ (doubledCurvaturePullback Φ v hv) (0, y)
        (splitNormalDirection n)| =
      |(fderiv ℝ (doubledCurvaturePullback Φ v hv) p
          (splitNormalDirection n) -
        fderiv ℝ (doubledCurvaturePullback Φ v hv) 0
          (splitNormalDirection n)) +
        fderiv ℝ (doubledCurvaturePullback Φ v hv) 0
          (splitNormalDirection n)| := by
            simp only [p]
            congr 1
            ring
    _ ≤ |fderiv ℝ (doubledCurvaturePullback Φ v hv) p
          (splitNormalDirection n) -
        fderiv ℝ (doubledCurvaturePullback Φ v hv) 0
          (splitNormalDirection n)| +
        |fderiv ℝ (doubledCurvaturePullback Φ v hv) 0
          (splitNormalDirection n)| := abs_add_le _ _
    _ ≤ a / 8 + a / 8 := add_le_add hnormalVariation hcenter
    _ = a / 4 := by ring

/-- A lower normal-curvature bound and a small derivative on the centre slice force the two
normal endpoint signs, uniformly over a bounded tangential base. -/
theorem bounded_normal_endpoint_signs
    {n : ℕ} {F : (ℝ × (Fin n → ℝ)) → ℝ} (hF : ContDiff ℝ 6 F)
    {a b : ℝ} (ha : 0 < a)
    (hcenter : ∀ y, ‖y‖ ≤ b →
      |fderiv ℝ F (0, y) (splitNormalDirection n)| ≤ a / 4)
    (hcurvature : ∀ z ∈ boundedSplitCylinder a b,
      (1 / 4 : ℝ) ≤
        fderiv ℝ (fun w ↦ fderiv ℝ F w (splitNormalDirection n)) z
          (splitNormalDirection n)) :
    (∀ y, ‖y‖ ≤ b →
      fderiv ℝ F (-a, y) (splitNormalDirection n) ≤ 0) ∧
    (∀ y, ‖y‖ ≤ b →
      0 ≤ fderiv ℝ F (a, y) (splitNormalDirection n)) := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ :=
    fun z ↦ fderiv ℝ F z (splitNormalDirection n)
  have hN : ContDiff ℝ 5 N :=
    (hF.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  constructor
  · intro y hy
    let φ : ℝ → ℝ := fun t ↦ N (t, y)
    have hφ : ContDiff ℝ 5 φ := hN.comp (by fun_prop)
    have hderiv (t : ℝ) :
        deriv φ t = fderiv ℝ N (t, y) (splitNormalDirection n) := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s, y)) (splitNormalDirection n) t := by
        simpa [splitNormalDirection] using
          (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have hchain :=
        (hN.differentiable (by norm_num) (t, y)).hasFDerivAt.comp_hasDerivAt t hline
      change deriv (N ∘ fun s : ℝ ↦ (s, y)) t = _
      exact hchain.deriv
    have hlower : ∀ t ∈ interior (Set.Icc (-a) a), (1 / 4 : ℝ) ≤ deriv φ t := by
      intro t ht
      rw [hderiv]
      apply hcurvature (t, y)
      have htIcc : t ∈ Set.Icc (-a) a := interior_subset ht
      exact ⟨(abs_le).2 htIcc, hy⟩
    have hgrowth := (convex_Icc (-a) a).mul_sub_le_image_sub_of_le_deriv
      hφ.continuous.continuousOn
        (hφ.differentiable (by norm_num)).differentiableOn hlower
      (-a) (by exact ⟨le_rfl, by linarith⟩)
      0 (by exact ⟨by linarith, ha.le⟩) (by linarith)
    have hc := (abs_le.mp (hcenter y hy)).2
    dsimp [φ, N] at hgrowth
    nlinarith
  · intro y hy
    let φ : ℝ → ℝ := fun t ↦ N (t, y)
    have hφ : ContDiff ℝ 5 φ := hN.comp (by fun_prop)
    have hderiv (t : ℝ) :
        deriv φ t = fderiv ℝ N (t, y) (splitNormalDirection n) := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s, y)) (splitNormalDirection n) t := by
        simpa [splitNormalDirection] using
          (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have hchain :=
        (hN.differentiable (by norm_num) (t, y)).hasFDerivAt.comp_hasDerivAt t hline
      change deriv (N ∘ fun s : ℝ ↦ (s, y)) t = _
      exact hchain.deriv
    have hlower : ∀ t ∈ interior (Set.Icc (-a) a), (1 / 4 : ℝ) ≤ deriv φ t := by
      intro t ht
      rw [hderiv]
      apply hcurvature (t, y)
      have htIcc : t ∈ Set.Icc (-a) a := interior_subset ht
      exact ⟨(abs_le).2 htIcc, hy⟩
    have hgrowth := (convex_Icc (-a) a).mul_sub_le_image_sub_of_le_deriv
      hφ.continuous.continuousOn
        (hφ.differentiable (by norm_num)).differentiableOn hlower
      0 (by exact ⟨by linarith, ha.le⟩)
      a (by exact ⟨by linarith, le_rfl⟩) ha.le
    have hc := (abs_le.mp (hcenter y hy)).1
    dsimp [φ, N] at hgrowth
    nlinarith

/-- The exact bounded analogue of the analytic fields of `NormalizedLocalSplitInput`.
Unlike that structure, endpoint signs and curvature are requested only above a bounded
tangential base. -/
structure BoundedNormalizedLocalSplitInput (n : ℕ)
    extends BoundedCurvatureCylinderData n where
  normal_derivative_left_nonpos : ∀ y, ‖y‖ ≤ tangentialRadius →
    fderiv ℝ function (-normalRadius, y) (splitNormalDirection n) ≤ 0
  normal_derivative_right_nonneg : ∀ y, ‖y‖ ≤ tangentialRadius →
    0 ≤ fderiv ℝ function (normalRadius, y) (splitNormalDirection n)

/-- The retained small-value information closes the endpoint signs, so the positive-curvature
branch produces the full bounded analogue of `NormalizedLocalSplitInput` without an admission. -/
noncomputable def boundedNormalizedLocalSplitInput_of_intrinsic
    {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hsmall :
      intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 <
        curvaturePreprocessValueThreshold C)
    (hcurvature :
      1 / 4 ≤ iteratedFDeriv ℝ 2
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0 ![v, v]) :
    BoundedNormalizedLocalSplitInput n := by
  let Φ := intrinsicRescaledPatch u c (nonnegativeJetScale u c)
  let F := doubledCurvaturePullback Φ v hv
  let a := positiveCurvatureCoordinateRadius C
  let b := positiveCurvatureTangentialRadius C
  have hC : 0 ≤ C := hcontrol.constant_nonneg
  have ha : 0 < a := positiveCurvatureCoordinateRadius_pos hC
  have hb : 0 < b := positiveCurvatureTangentialRadius_pos hC
  have hb_le_a : b ≤ a := positiveCurvatureTangentialRadius_le_coordinateRadius hC
  have hF : ContDiff ℝ 6 F :=
    doubledCurvaturePullback_contDiff
      (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)) v hv
  have hcurvBox : ∀ z ∈ boundedSplitCylinder a b,
      (1 / 4 : ℝ) ≤
        fderiv ℝ (fun w ↦ fderiv ℝ F w (splitNormalDirection n)) z
          (splitNormalDirection n) := by
    intro z hz
    have hz' : z ∈ boundedSplitCylinder a a :=
      ⟨hz.1, hz.2.trans hb_le_a⟩
    exact (boundedCurvatureCylinderData_of_intrinsic
      hu hcontrol c hR v hv hcurvature).normal_curvature z hz'
  have hcenter : ∀ y, ‖y‖ ≤ b →
      |fderiv ℝ F (0, y) (splitNormalDirection n)| ≤ a / 4 := by
    intro y hy
    simpa [F, Φ, a, b] using
      abs_doubledCurvaturePullback_normal_fderiv_centerSlice_le
        hu hcontrol c hR v hv hsmall y hy
  have hsigns := bounded_normal_endpoint_signs hF ha hcenter hcurvBox
  exact {
    function := F
    normalRadius := a
    tangentialRadius := b
    normalRadius_pos := ha
    tangentialRadius_pos := hb
    nonnegative := by
      intro z
      exact mul_nonneg (by norm_num)
        (intrinsicRescaledPatch_nonnegative hu.nonnegative c hR
          (unitDirectionCoordinateFrame v hv z))
    contDiff := hF
    normal_curvature := hcurvBox
    normal_derivative_left_nonpos := hsigns.1
    normal_derivative_right_nonneg := hsigns.2
  }

/-- The corrected cylinder is genuinely bounded in the product sup norm. -/
theorem boundedSplitCylinder_subset_closedBall
    {n : ℕ} {a b : ℝ} :
    boundedSplitCylinder (n := n) a b ⊆
      Metric.closedBall 0 (max a b) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Prod.norm_def]
  apply max_le
  · exact (by simpa [Real.norm_eq_abs] using hz.1.trans (le_max_left a b))
  · exact hz.2.trans (le_max_right a b)

/-- In positive tangential dimension, every nondegenerate full slab contains points outside
every ball. This is the precise obstruction to deriving `NormalizedLocalSplitInput.cylinder`
from parent-patch estimates on an intrinsic ball. -/
theorem splitSlab_not_subset_closedBall
    {n : ℕ} (hn : 0 < n) {tLeft tRight R : ℝ} (htr : tLeft < tRight) :
    ¬ ({z : ℝ × (Fin n → ℝ) | tLeft ≤ z.1 ∧ z.1 ≤ tRight} ⊆
      Metric.closedBall 0 R) := by
  intro hsubset
  let p : Fin n := ⟨0, hn⟩
  let y : Fin n → ℝ := fun _ ↦ |R| + 1
  let z : ℝ × (Fin n → ℝ) := (tLeft, y)
  have hzslab :
      z ∈ {w : ℝ × (Fin n → ℝ) | tLeft ≤ w.1 ∧ w.1 ≤ tRight} :=
    ⟨le_rfl, htr.le⟩
  have hzball := hsubset hzslab
  have hycoord : |R| + 1 ≤ ‖y‖ := by
    have hp := norm_le_pi_norm y p
    have hnonneg : 0 ≤ |R| + 1 := by positivity
    simpa only [y, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hp
  have hypair : ‖y‖ ≤ ‖z‖ := by
    change ‖y‖ ≤ max ‖tLeft‖ ‖y‖
    exact le_max_right _ _
  have hnorm : |R| + 1 ≤ ‖z‖ := hycoord.trans hypair
  have hball : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzball
  nlinarith [le_abs_self R]

/-- Consequently, the current local-split cylinder of any positive-dimensional input is never
contained in a parent-patch ball. -/
theorem NormalizedLocalSplitInput.cylinder_not_subset_closedBall
    {n : ℕ} (input : NormalizedLocalSplitInput n) (hn : 0 < n) (R : ℝ) :
    ¬ input.cylinder ⊆ Metric.closedBall 0 R := by
  rw [input.cylinder_eq]
  exact splitSlab_not_subset_closedBall hn input.left_lt_right

/-- With no tangential coordinate the obstruction disappears, and the bounded data does give
the existing full-slab interface. -/
def BoundedNormalizedLocalSplitInput.toNormalizedLocalSplitInputZero
    (input : BoundedNormalizedLocalSplitInput 0) :
    NormalizedLocalSplitInput 0 where
  function := input.function
  cylinder :=
    {z : ℝ × (Fin 0 → ℝ) |
      -input.normalRadius ≤ z.1 ∧ z.1 ≤ input.normalRadius}
  tLeft := -input.normalRadius
  tRight := input.normalRadius
  left_lt_right := by linarith [input.normalRadius_pos]
  cylinder_eq := rfl
  nonnegative_on := fun z _ ↦ input.nonnegative z
  contDiff := input.contDiff
  normal_derivative_left_nonpos := by
    intro y
    apply input.normal_derivative_left_nonpos y
    rw [show ‖y‖ = 0 from norm_eq_zero.mpr (Subsingleton.elim _ _)]
    exact input.tangentialRadius_pos.le
  normal_derivative_right_nonneg := by
    intro y
    apply input.normal_derivative_right_nonneg y
    rw [show ‖y‖ = 0 from norm_eq_zero.mpr (Subsingleton.elim _ _)]
    exact input.tangentialRadius_pos.le
  normal_curvature := by
    intro z hz
    apply input.normal_curvature z
    refine ⟨(abs_le).2 hz, ?_⟩
    rw [show ‖z.2‖ = 0 from norm_eq_zero.mpr (Subsingleton.elim _ _)]
    exact input.tangentialRadius_pos.le

/-- Bounded split data tied to the parent function, rather than merely asserting that
some abstract bounded input exists.  The equations retain the coordinate frame, amplitude
normalization, and both quantitative radii needed to transport a split back to the parent. -/
structure IntrinsicBoundedSplitPreprocessing
    (n : ℕ) (Φ : (Fin (n + 1) → ℝ) → ℝ) (C : ℝ) where
  direction : Fin (n + 1) → ℝ
  direction_norm : ‖direction‖ = 1
  small_value : Φ 0 < curvaturePreprocessValueThreshold C
  center_curvature :
    1 / 4 ≤ iteratedFDeriv ℝ 2 Φ 0 ![direction, direction]
  input : BoundedNormalizedLocalSplitInput n
  function_eq :
    input.function = doubledCurvaturePullback Φ direction direction_norm
  normalRadius_eq :
    input.normalRadius = positiveCurvatureCoordinateRadius C
  tangentialRadius_eq :
    input.tangentialRadius = positiveCurvatureTangentialRadius C

/-- The explicit constructor retains all relations between the bounded input and its intrinsic
parent patch. -/
noncomputable def intrinsicBoundedSplitPreprocessing_of_intrinsic
    {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hsmall :
      intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 <
        curvaturePreprocessValueThreshold C)
    (hcurvature :
      1 / 4 ≤ iteratedFDeriv ℝ 2
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0 ![v, v]) :
    IntrinsicBoundedSplitPreprocessing n
      (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) C where
  direction := v
  direction_norm := hv
  small_value := hsmall
  center_curvature := hcurvature
  input := boundedNormalizedLocalSplitInput_of_intrinsic
    hu hcontrol c hR v hv hsmall hcurvature
  function_eq := rfl
  normalRadius_eq := rfl
  tangentialRadius_eq := rfl

/-- The complete preprocessing dichotomy: either the parent has a quantitative positive value,
or the positive-curvature branch carries bounded split data explicitly tied to that parent. -/
theorem intrinsicRescaledPatch_value_or_boundedSplitPreprocessing
    {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c) :
    curvaturePreprocessValueThreshold C ≤
        intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 ∨
      Nonempty (IntrinsicBoundedSplitPreprocessing n
        (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) C) := by
  rcases intrinsicRescaledPatch_value_or_small_positive_curvature
    hu hcontrol c hR with hvalue | ⟨hsmall, v, hv, hcurvature⟩
  · exact Or.inl hvalue
  · exact Or.inr ⟨intrinsicBoundedSplitPreprocessing_of_intrinsic
      hu hcontrol c hR v hv hsmall hcurvature⟩

end OptimalConvergenceRates.QuarticConvergence
end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.SplitAtomAssembly
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/SplitAtomAssembly.lean

  Quantitative assembly of the two terms in a one-normal-coordinate square split.

  This file deliberately sits downstream of `Atoms`: it isolates the countable-product,
  support, overlap, and normalization bookkeeping from the local analytic estimates which
  produce a `UniformLocalSplitData` with uniform derivative bounds.
-/




open Set
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Every individual square in an atom family is bounded by the represented nonnegative sum. -/
theorem EuclideanAtomFamily.root_sq_le_target {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) (i : ℕ) (x : Fin n → ℝ) :
    atoms.root i x ^ 2 ≤ u x := by
  exact le_hasSum (atoms.square_identity x) i (fun k _hk ↦ sq_nonneg (atoms.root k x))

/-- Remove active indices whose root is the zero function.  This does not alter any roots or the
represented target, but makes activity carry the useful fact that the root has nonempty support. -/
def EuclideanAtomFamily.pruneZeroRoots {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) :
    EuclideanAtomFamily u A radiusCap C B where
  root := atoms.root
  active := atoms.active ∩ {i | atoms.root i ≠ 0}
  center := atoms.center
  radius := atoms.radius
  root_eq_zero_of_not_active := by
    intro i hi
    by_cases hia : i ∈ atoms.active
    · have hz : atoms.root i = 0 := by
        by_contra hnz
        exact hi ⟨hia, hnz⟩
      exact hz
    · exact atoms.root_eq_zero_of_not_active i hia
  radius_pos := by
    intro i hi
    exact atoms.radius_pos i hi.1
  radius_le_cap := by
    intro i hi
    exact atoms.radius_le_cap i hi.1
  root_contDiff := atoms.root_contDiff
  root_compact_support := atoms.root_compact_support
  supported := atoms.supported
  square_identity := atoms.square_identity
  dilated_overlap := by
    intro x s
    let small : Set ℕ := {i | i ∈ s ∧ i ∈ atoms.active ∩ {k | atoms.root k ≠ 0} ∧
      x ∈ Metric.ball (atoms.center i) (A * atoms.radius i)}
    let large : Set ℕ := {i | i ∈ s ∧ i ∈ atoms.active ∧
      x ∈ Metric.ball (atoms.center i) (A * atoms.radius i)}
    have hsub : small ⊆ large := by
      intro i hi
      exact ⟨hi.1, hi.2.1.1, hi.2.2⟩
    have hfinite : large.Finite := s.finite_toSet.subset (fun _ hi ↦ hi.1)
    change Set.ncard small ≤ B
    exact (Set.ncard_le_ncard hsub hfinite).trans (atoms.dilated_overlap x s)
  scaled_jets := by
    intro i j hj x
    exact atoms.scaled_jets i j hj x

@[simp] theorem EuclideanAtomFamily.pruneZeroRoots_root {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) :
    atoms.pruneZeroRoots.root = atoms.root := rfl

theorem EuclideanAtomFamily.pruneZeroRoots_active_nonzero {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) {i : ℕ}
    (hi : i ∈ atoms.pruneZeroRoots.active) : atoms.root i ≠ 0 :=
  hi.2

/-- A family representing a target supported in one ball can be made genuinely localized by
discarding zero roots.  The additive `radiusCap` margin accounts for locating an active center
from one nonzero point of its root. -/
noncomputable def EuclideanAtomFamily.localizeOfTargetSupport {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B)
    {parentCenter : Fin n → ℝ} {supportRadius parentRadius parentDilation : ℝ}
    (hA : 0 ≤ A)
    (hsupport : Function.support u ⊆ Metric.ball parentCenter supportRadius)
    (hmargin : (A + 1) * radiusCap + supportRadius ≤
      parentDilation * parentRadius) :
    LocalizedEuclideanAtomFamily u A radiusCap C B
      parentCenter parentRadius parentDilation where
  atoms := atoms.pruneZeroRoots
  dilated_ball_subset_parent := by
    intro i hi z hz
    have hia : i ∈ atoms.active := hi.1
    have hinz : atoms.root i ≠ 0 := hi.2
    obtain ⟨x, hx⟩ : ∃ x, atoms.root i x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hinz
      funext x
      exact hall x
    have hxAtom : x ∈ Metric.ball (atoms.center i) (atoms.radius i) :=
      atoms.supported i hx
    have htargetPos : 0 < u x :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hx) (atoms.root_sq_le_target i x)
    have hxTarget : x ∈ Function.support u := by
      simpa [Function.mem_support] using htargetPos.ne'
    have hxParent := hsupport hxTarget
    have hri : 0 < atoms.radius i := atoms.radius_pos i hia
    have hriCap : atoms.radius i ≤ radiusCap := atoms.radius_le_cap i hia
    have hAone : 0 ≤ A + 1 := by linarith
    have hcap : (A + 1) * atoms.radius i ≤ (A + 1) * radiusCap :=
      mul_le_mul_of_nonneg_left hriCap hAone
    rw [Metric.mem_ball] at hz hxAtom hxParent ⊢
    have hz' : dist z (atoms.center i) < A * atoms.radius i := hz
    have htriangle : dist z parentCenter ≤
        dist z (atoms.center i) + dist (atoms.center i) x + dist x parentCenter := by
      calc
        dist z parentCenter ≤ dist z (atoms.center i) + dist (atoms.center i) parentCenter :=
          dist_triangle _ _ _
        _ ≤ dist z (atoms.center i) +
            (dist (atoms.center i) x + dist x parentCenter) := by
          gcongr
          exact dist_triangle _ _ _
        _ = _ := by ring
    have hstrict : dist z (atoms.center i) + dist (atoms.center i) x +
        dist x parentCenter < (A + 1) * atoms.radius i + supportRadius := by
      rw [dist_comm (atoms.center i) x]
      calc
        dist z (atoms.center i) + dist x (atoms.center i) + dist x parentCenter <
            A * atoms.radius i + atoms.radius i + supportRadius := by
          linarith [hz', hxAtom, hxParent]
        _ = (A + 1) * atoms.radius i + supportRadius := by ring
    exact htriangle.trans_lt
      (hstrict.trans_le ((add_le_add hcap le_rfl).trans hmargin))
/-- Enlarge only the radius cap advertised by a localized family. -/
def LocalizedEuclideanAtomFamily.increaseRadiusCap {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap newCap C : ℝ} {B : ℕ}
    {parentCenter : Fin n → ℝ} {parentRadius parentDilation : ℝ}
    (atoms : LocalizedEuclideanAtomFamily u A radiusCap C B
      parentCenter parentRadius parentDilation) (hcap : radiusCap ≤ newCap) :
    LocalizedEuclideanAtomFamily u A newCap C B
      parentCenter parentRadius parentDilation where
  atoms := atoms.atoms.increaseRadiusCap hcap
  dilated_ball_subset_parent := atoms.dilated_ball_subset_parent

/-- A one-root Euclidean family, without asking for parent-localization data. -/
noncomputable def singleEuclideanAtomFamily {n : ℕ}
    {target root : (Fin n → ℝ) → ℝ} {A radiusCap C r : ℝ}
    {center : Fin n → ℝ}
    (hr : 0 < r) (hrCap : r ≤ radiusCap) (hC : 0 ≤ C)
    (hrootSmooth : ContDiff ℝ 4 root) (hrootCompact : HasCompactSupport root)
    (hrootSupport : Function.support root ⊆ Metric.ball center r)
    (hsquare : ∀ x, target x = root x ^ 2)
    (hjets : ∀ j, j ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ j root x‖ * r ^ j ≤ C * r ^ 2) :
    EuclideanAtomFamily target A radiusCap C 1 :=
  (singleLocalizedEuclideanAtomFamily hr hrCap hC hrootSmooth hrootCompact
    hrootSupport hsquare hjets (fun _ hx ↦ hx)).atoms

/-- Use the atom radius on active indices and a harmless unit fallback on inactive indices.  This
lets us choose an interval square partition for every natural index without imposing positivity
on the unused radii of an `EuclideanAtomFamily`. -/
noncomputable def EuclideanAtomFamily.intervalLiftScale {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ atoms.active then atoms.radius i else 1

theorem EuclideanAtomFamily.intervalLiftScale_pos {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) (i : ℕ) :
    0 < atoms.intervalLiftScale i := by
  by_cases hi : i ∈ atoms.active
  · simpa [EuclideanAtomFamily.intervalLiftScale, hi] using atoms.radius_pos i hi
  · simp [EuclideanAtomFamily.intervalLiftScale, hi]

@[simp] theorem EuclideanAtomFamily.intervalLiftScale_of_active {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) {i : ℕ}
    (hi : i ∈ atoms.active) : atoms.intervalLiftScale i = atoms.radius i := by
  simp [EuclideanAtomFamily.intervalLiftScale, hi]

/-- An interval square partition selected at the radius of every active tangential atom. -/
structure AtomwiseIntervalSquarePartitions {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) (D Cp : ℝ) (Bp : ℕ) where
  partition : ∀ i, ScaledIntervalSquarePartition
    (atoms.intervalLiftScale i) D Cp Bp

/-- The proved one-dimensional construction supplies partitions simultaneously at all atom
radii.  No countable choice beyond the already noncomputable atom theorem is exposed downstream. -/
theorem exists_atomwiseIntervalSquarePartitions {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) {D : ℝ} (hD : 0 ≤ D) :
    ∃ Cp : ℝ, ∃ Bp : ℕ, 1 ≤ Cp ∧ 0 < Bp ∧
      Nonempty (AtomwiseIntervalSquarePartitions atoms D Cp Bp) := by
  classical
  obtain ⟨Cp, Bp, hCp, hBp, hpart⟩ := exists_scaledIntervalSquarePartition D hD
  refine ⟨Cp, Bp, hCp, hBp, ⟨⟨fun i ↦ Classical.choice
    (hpart (atoms.intervalLiftScale i) (atoms.intervalLiftScale_pos i))⟩⟩⟩

/-- Pullback through a norm-at-most-one continuous linear map cannot increase the norm of an
iterated derivative. -/
theorem norm_iteratedFDeriv_comp_continuousLinearMap_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → ℝ}
    (hf : ContDiff ℝ 4 f) {j : ℕ} (hj : j ≤ 4) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (L y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (L x)‖ := by
  have hcomp : iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hf x (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [hcomp]
  calc
    ‖(iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ ↦ L)‖ ≤
        ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg L) (fun _ _ ↦ hL))
        (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j f (L x)‖ := by simp

/-- Normal-coordinate pullback. -/
def normalCoordinatePullback {n : ℕ} (f : ℝ → ℝ)
    (z : ℝ × (Fin n → ℝ)) : ℝ := f z.1

/-- Tangential-coordinate pullback. -/
def tangentialCoordinatePullback {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (z : ℝ × (Fin n → ℝ)) : ℝ := f z.2

theorem normalCoordinatePullback_contDiff {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) : ContDiff ℝ 4 (normalCoordinatePullback (n := n) f) := by
  exact hf.comp contDiff_fst

theorem tangentialCoordinatePullback_contDiff {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 4 (tangentialCoordinatePullback f) := by
  exact hf.comp contDiff_snd

theorem norm_iteratedFDeriv_normalCoordinatePullback_le {n j : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hj : j ≤ 4)
    (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ j (normalCoordinatePullback f) z‖ ≤
      ‖iteratedFDeriv ℝ j f z.1‖ := by
  let L : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [L, ContinuousLinearMap.coe_fst', one_mul] using norm_fst_le z
  change ‖iteratedFDeriv ℝ j (fun y ↦ f y.1) z‖ ≤
    ‖iteratedFDeriv ℝ j f z.1‖
  simpa only [L, ContinuousLinearMap.coe_fst'] using
    norm_iteratedFDeriv_comp_continuousLinearMap_le L hL hf hj z

theorem norm_iteratedFDeriv_tangentialCoordinatePullback_le {n j : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (hj : j ≤ 4)
    (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ j (tangentialCoordinatePullback f) z‖ ≤
      ‖iteratedFDeriv ℝ j f z.2‖ := by
  let L : (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [L, ContinuousLinearMap.coe_snd', one_mul] using norm_snd_le z
  change ‖iteratedFDeriv ℝ j (fun y ↦ f y.2) z‖ ≤
    ‖iteratedFDeriv ℝ j f z.2‖
  simpa only [L, ContinuousLinearMap.coe_snd'] using
    norm_iteratedFDeriv_comp_continuousLinearMap_le L hL hf hj z

/-- Lift lower-dimensional atoms through atom-scale normal square partitions and multiply by a
compact parent cutoff.  The output is expressed in the repository's canonical `Fin (n+1)`
coordinates.  The factor `1024` is the explicit four-derivative product/isometry loss, and the
overlap budget is exactly the tangential budget times the interval budget. -/
noncomputable def EuclideanAtomFamily.liftThroughNormalPartition {n : ℕ}
    {v : (Fin n → ℝ) → ℝ} {A radiusCap Cchild Cp Mparent : ℝ}
    {Bchild Bp : ℕ}
    (atoms : EuclideanAtomFamily v (2 * A) radiusCap Cchild Bchild)
    (partitions : AtomwiseIntervalSquarePartitions atoms (2 * A) Cp Bp)
    (parent : (ℝ × (Fin n → ℝ)) → ℝ)
    (hCchild : 0 ≤ Cchild) (hCp : 0 ≤ Cp) (hMparent : 0 ≤ Mparent)
    (hparentSmooth : ContDiff ℝ 4 parent) (hparentCompact : HasCompactSupport parent)
    (hparentScaled : ∀ i, i ∈ atoms.active → ∀ q, q ≤ 4 → ∀ z,
      ‖iteratedFDeriv ℝ q parent z‖ * atoms.radius i ^ q ≤ Mparent) :
    EuclideanAtomFamily
      (fun x ↦
        parent (finSuccSplitIsometry n x) ^ 2 * v (finSuccSplitIsometry n x).2)
      A (2 * radiusCap) (1024 * Mparent * Cp * Cchild) (Bchild * Bp) := by
  classical
  let split := finSuccSplitIsometry n
  let join := finSuccJoinIsometry n
  let liftedRoot : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k x ↦
    let p := Nat.pairEquiv.symm k
    parent (split x) *
      (partitions.partition p.1).cutoff p.2 (split x).1 *
        atoms.root p.1 (split x).2
  refine {
    root := liftedRoot
    active := {k | (Nat.pairEquiv.symm k).1 ∈ atoms.active}
    center := fun k ↦
      let p := Nat.pairEquiv.symm k
      join ((partitions.partition p.1).center p.2, atoms.center p.1)
    radius := fun k ↦ 2 * atoms.radius (Nat.pairEquiv.symm k).1
    root_eq_zero_of_not_active := ?_
    radius_pos := ?_
    radius_le_cap := ?_
    root_contDiff := ?_
    root_compact_support := ?_
    supported := ?_
    square_identity := ?_
    dilated_overlap := ?_
    scaled_jets := ?_ }
  · intro k hk
    let p := Nat.pairEquiv.symm k
    have hpi : p.1 ∉ atoms.active := by simpa [p] using hk
    have hz := atoms.root_eq_zero_of_not_active p.1 hpi
    funext x
    change parent (split x) * (partitions.partition p.1).cutoff p.2 (split x).1 *
      atoms.root p.1 (split x).2 = 0
    rw [hz]
    simp
  · intro k hk
    have hpi : (Nat.pairEquiv.symm k).1 ∈ atoms.active := hk
    exact mul_pos (by norm_num) (atoms.radius_pos _ hpi)
  · intro k hk
    have hpi : (Nat.pairEquiv.symm k).1 ∈ atoms.active := hk
    exact mul_le_mul_of_nonneg_left (atoms.radius_le_cap _ hpi) (by norm_num)
  · intro k
    let p := Nat.pairEquiv.symm k
    have hnormal : ContDiff ℝ 4
        (normalCoordinatePullback (n := n) ((partitions.partition p.1).cutoff p.2)) :=
      normalCoordinatePullback_contDiff
        ((partitions.partition p.1).cutoff_contDiff p.2 |>.of_le (by norm_num))
    have hchild : ContDiff ℝ 4
        (tangentialCoordinatePullback (atoms.root p.1)) :=
      tangentialCoordinatePullback_contDiff (atoms.root_contDiff p.1)
    have hproduct : ContDiff ℝ 4 (fun z ↦ parent z *
        normalCoordinatePullback (n := n) ((partitions.partition p.1).cutoff p.2) z *
          tangentialCoordinatePullback (atoms.root p.1) z) :=
      (hparentSmooth.mul hnormal).mul hchild
    simpa [liftedRoot, p, split, normalCoordinatePullback,
      tangentialCoordinatePullback, Function.comp_def] using
      hproduct.comp (finSuccSplit_contDiff n 4)
  · intro k
    let p := Nat.pairEquiv.symm k
    let productRoot : (ℝ × (Fin n → ℝ)) → ℝ := fun z ↦
      parent z * normalCoordinatePullback (n := n) ((partitions.partition p.1).cutoff p.2) z *
        tangentialCoordinatePullback (atoms.root p.1) z
    have hproductCompact : HasCompactSupport productRoot := by
      exact hparentCompact.mul_right.mul_right
    simpa [liftedRoot, productRoot, p, split, normalCoordinatePullback,
      tangentialCoordinatePullback, Function.comp_def] using
      hproductCompact.comp_homeomorph (finSuccSplitEquiv n).toHomeomorph
  · intro k x hx
    let p := Nat.pairEquiv.symm k
    by_cases hpi : p.1 ∈ atoms.active
    · have hnormalNe : (partitions.partition p.1).cutoff p.2 (split x).1 ≠ 0 := by
        intro hzero
        apply hx
        change parent (split x) * (partitions.partition p.1).cutoff p.2 (split x).1 *
          atoms.root p.1 (split x).2 = 0
        simp [hzero]
      have hchildNe : atoms.root p.1 (split x).2 ≠ 0 := by
        intro hzero
        apply hx
        change parent (split x) * (partitions.partition p.1).cutoff p.2 (split x).1 *
          atoms.root p.1 (split x).2 = 0
        simp [hzero]
      have hnormal := (partitions.partition p.1).cutoff_support p.2 hnormalNe
      have hchild := atoms.supported p.1 hchildNe
      have hr : 0 < atoms.radius p.1 := atoms.radius_pos p.1 hpi
      rw [Metric.mem_ball] at hnormal hchild ⊢
      have hnormal' : dist (split x).1 ((partitions.partition p.1).center p.2) <
          2 * atoms.radius p.1 := by
        simpa [EuclideanAtomFamily.intervalLiftScale, hpi] using hnormal
      have hdist : dist x
          (join ((partitions.partition p.1).center p.2, atoms.center p.1)) =
          dist (split x)
            ((partitions.partition p.1).center p.2, atoms.center p.1) := by
        rw [← dist_finSuccJoinIsometry n]
        simp [split, join]
      rw [hdist, Prod.dist_eq]
      exact max_lt hnormal' (hchild.trans (by linarith))
    · have hzero := atoms.root_eq_zero_of_not_active p.1 hpi
      exfalso
      apply hx
      change parent (split x) * (partitions.partition p.1).cutoff p.2 (split x).1 *
        atoms.root p.1 (split x).2 = 0
      simp [hzero]
  · intro x
    let z := split x
    let f : ℕ × ℕ → ℝ := fun p ↦
      (parent z * (partitions.partition p.1).cutoff p.2 z.1 *
        atoms.root p.1 z.2) ^ 2
    have hinner : ∀ i, HasSum (fun k ↦ f (i, k))
        (parent z ^ 2 * atoms.root i z.2 ^ 2) := by
      intro i
      have hcut : HasSum (fun k ↦ (partitions.partition i).cutoff k z.1 ^ 2) 1 := by
        have hs := ((partitions.partition i).summable_cutoff_sq z.1).hasSum
        rw [(partitions.partition i).square_partition] at hs
        exact hs
      have hscaled := hcut.mul_right (parent z ^ 2 * atoms.root i z.2 ^ 2)
      convert! hscaled using 1
      · funext k
        simp [f]
        ring
      · simp
    have houter : HasSum (fun i ↦ parent z ^ 2 * atoms.root i z.2 ^ 2)
        (parent z ^ 2 * v z.2) := by
      exact (atoms.square_identity z.2).mul_left (parent z ^ 2)
    have hprodSummable : Summable f := by
      rw [summable_prod_of_nonneg (fun p ↦ sq_nonneg
        (parent z * (partitions.partition p.1).cutoff p.2 z.1 *
          atoms.root p.1 z.2))]
      refine ⟨fun i ↦ (hinner i).summable, ?_⟩
      convert houter.summable using 1
      funext i
      exact (hinner i).tsum_eq
    have hprod : HasSum f (parent z ^ 2 * v z.2) := by
      have h := hprodSummable.hasSum
      have htsum : ∑' p, f p = parent z ^ 2 * v z.2 := by
        rw [hprodSummable.tsum_prod' (fun i ↦ (hinner i).summable)]
        exact (tsum_congr fun i ↦ (hinner i).tsum_eq).trans houter.tsum_eq
      rwa [htsum] at h
    have hreindexed : HasSum (f ∘ Nat.pairEquiv.symm)
        (parent z ^ 2 * v z.2) :=
      (Nat.pairEquiv.symm.hasSum_iff).2 hprod
    change HasSum (f ∘ Nat.pairEquiv.symm)
      (parent z ^ 2 * v z.2)
    exact hreindexed
  · intro x s
    let z := split x
    let pairTarget : Set (ℕ × ℕ) := {p |
      Nat.pairEquiv p ∈ s ∧ p.1 ∈ atoms.active ∧
        x ∈ Metric.ball
          (join ((partitions.partition p.1).center p.2, atoms.center p.1))
          (A * (2 * atoms.radius p.1))}
    have hpairFinite : pairTarget.Finite := by
      have hpre : (Nat.pairEquiv ⁻¹' (s : Set ℕ)).Finite :=
        s.finite_toSet.preimage Nat.pairEquiv.injective.injOn
      exact hpre.subset (fun _ hp ↦ hp.1)
    have hbase : Set.ncard (Prod.fst '' pairTarget) ≤ Bchild := by
      let baseIndices : Finset ℕ := s.image (fun k ↦ (Nat.pairEquiv.symm k).1)
      let baseTarget : Set ℕ := {i | i ∈ baseIndices ∧ i ∈ atoms.active ∧
        z.2 ∈ Metric.ball (atoms.center i) ((2 * A) * atoms.radius i)}
      have hsubset : Prod.fst '' pairTarget ⊆ baseTarget := by
        rintro i ⟨p, hp, rfl⟩
        refine ⟨?_, hp.2.1, ?_⟩
        · simp only [Nat.pairEquiv_symm_apply, Finset.mem_image, baseIndices]
          exact ⟨Nat.pairEquiv p, hp.1,
            congr_arg Prod.fst (Nat.pairEquiv.symm_apply_apply p)⟩
        · have hpball := hp.2.2
          rw [Metric.mem_ball] at hpball ⊢
          have hdist : dist x
              (join ((partitions.partition p.1).center p.2, atoms.center p.1)) =
              dist z ((partitions.partition p.1).center p.2, atoms.center p.1) := by
            rw [← dist_finSuccJoinIsometry n]
            simp [z, split, join]
          rw [hdist, Prod.dist_eq] at hpball
          have htangential := (le_max_right
            (dist z.1 ((partitions.partition p.1).center p.2))
            (dist z.2 (atoms.center p.1))).trans_lt hpball
          simpa [mul_assoc, mul_left_comm, mul_comm] using htangential
      have hfinite : baseTarget.Finite :=
        baseIndices.finite_toSet.subset (fun _ hi ↦ hi.1)
      exact (Set.ncard_le_ncard hsubset hfinite).trans
        (atoms.dilated_overlap z.2 baseIndices)
    have hfiber : ∀ i ∈ Prod.fst '' pairTarget,
        Set.ncard {p | p ∈ pairTarget ∧ p.1 = i} ≤ Bp := by
      intro i hi
      let fiber : Set (ℕ × ℕ) := {p | p ∈ pairTarget ∧ p.1 = i}
      have hfiberFinite : fiber.Finite := hpairFinite.subset (fun _ hp ↦ hp.1)
      have hsndInj : Set.InjOn Prod.snd fiber := by
        intro p hp q hq heq
        apply Prod.ext
        · exact hp.2.trans hq.2.symm
        · exact heq
      have hsndFinite : (Prod.snd '' fiber).Finite := hfiberFinite.image Prod.snd
      let children : Finset ℕ := hsndFinite.toFinset
      have hiActive : i ∈ atoms.active := by
        rcases hi with ⟨p, hp, rfl⟩
        exact hp.2.1
      have hchildSet : {k | k ∈ children ∧
          z.1 ∈ Metric.ball ((partitions.partition i).center k)
            ((2 * A) * atoms.intervalLiftScale i)} = Prod.snd '' fiber := by
        ext k
        constructor
        · intro hk
          simpa [children] using hk.1
        · rintro ⟨p, hp, rfl⟩
          have hpi : p.1 = i := hp.2
          have hpdata := hp.1
          subst i
          refine ⟨?_, ?_⟩
          · simp only [children, Set.Finite.mem_toFinset, Set.mem_image Prod.snd fiber]
            exact ⟨p, hp, rfl⟩
          · have hpball := hpdata.2.2
            rw [Metric.mem_ball] at hpball ⊢
            have hdist : dist x
                (join ((partitions.partition p.1).center p.2, atoms.center p.1)) =
                dist z ((partitions.partition p.1).center p.2, atoms.center p.1) := by
              rw [← dist_finSuccJoinIsometry n]
              simp [z, split, join]
            rw [hdist, Prod.dist_eq] at hpball
            have hnormal := (le_max_left
              (dist z.1 ((partitions.partition p.1).center p.2))
              (dist z.2 (atoms.center p.1))).trans_lt hpball
            simpa [EuclideanAtomFamily.intervalLiftScale, hpdata.2.1,
              mul_assoc, mul_left_comm, mul_comm] using hnormal
      have hwithin := (partitions.partition i).overlap z.1 children
      rw [hchildSet] at hwithin
      rw [← hsndInj.ncard_image]
      exact hwithin
    have hpairCard : Set.ncard pairTarget ≤ Bchild * Bp :=
      ncard_pair_set_le_mul hpairFinite hbase hfiber
    let natTarget : Set ℕ := {k | k ∈ s ∧
      (Nat.pairEquiv.symm k).1 ∈ atoms.active ∧
      x ∈ Metric.ball
        (join ((partitions.partition (Nat.pairEquiv.symm k).1).center
          (Nat.pairEquiv.symm k).2, atoms.center (Nat.pairEquiv.symm k).1))
        (A * (2 * atoms.radius (Nat.pairEquiv.symm k).1))}
    have hnatImage : Nat.pairEquiv '' pairTarget = natTarget := by
      ext k
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hinv := Nat.pairEquiv.symm_apply_apply p
        change Nat.pairEquiv p ∈ s ∧
          (Nat.pairEquiv.symm (Nat.pairEquiv p)).1 ∈ atoms.active ∧
          x ∈ Metric.ball
            (join ((partitions.partition (Nat.pairEquiv.symm (Nat.pairEquiv p)).1).center
              (Nat.pairEquiv.symm (Nat.pairEquiv p)).2,
              atoms.center (Nat.pairEquiv.symm (Nat.pairEquiv p)).1))
            (A * (2 * atoms.radius (Nat.pairEquiv.symm (Nat.pairEquiv p)).1))
        rw [hinv]
        exact hp
      · intro hk
        change k ∈ s ∧ (Nat.pairEquiv.symm k).1 ∈ atoms.active ∧
          x ∈ Metric.ball
            (join ((partitions.partition (Nat.pairEquiv.symm k).1).center
              (Nat.pairEquiv.symm k).2, atoms.center (Nat.pairEquiv.symm k).1))
            (A * (2 * atoms.radius (Nat.pairEquiv.symm k).1)) at hk
        refine ⟨Nat.pairEquiv.symm k, ?_, Nat.pairEquiv.apply_symm_apply k⟩
        change Nat.pairEquiv (Nat.pairEquiv.symm k) ∈ s ∧
          (Nat.pairEquiv.symm k).1 ∈ atoms.active ∧
          x ∈ Metric.ball
            (join ((partitions.partition (Nat.pairEquiv.symm k).1).center
              (Nat.pairEquiv.symm k).2, atoms.center (Nat.pairEquiv.symm k).1))
            (A * (2 * atoms.radius (Nat.pairEquiv.symm k).1))
        refine ⟨?_, hk.2.1, hk.2.2⟩
        simpa only [Nat.pairEquiv.apply_symm_apply] using hk.1
    have hcardEq : Set.ncard natTarget = Set.ncard pairTarget := by
      rw [← hnatImage, Nat.pairEquiv.injective.injOn.ncard_image]
    change Set.ncard natTarget ≤ Bchild * Bp
    rw [hcardEq]
    exact hpairCard
  · intro k j hj x
    let p := Nat.pairEquiv.symm k
    by_cases hpi : p.1 ∈ atoms.active
    · let normal : (ℝ × (Fin n → ℝ)) → ℝ :=
        normalCoordinatePullback (n := n) ((partitions.partition p.1).cutoff p.2)
      let child : (ℝ × (Fin n → ℝ)) → ℝ :=
        tangentialCoordinatePullback (atoms.root p.1)
      let parentAmbient : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ parent (split y)
      let normalAmbient : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ normal (split y)
      let childAmbient : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ child (split y)
      have hnormalSmooth : ContDiff ℝ 4 normal :=
        normalCoordinatePullback_contDiff
          ((partitions.partition p.1).cutoff_contDiff p.2 |>.of_le (by norm_num))
      have hchildSmooth : ContDiff ℝ 4 child :=
        tangentialCoordinatePullback_contDiff (atoms.root_contDiff p.1)
      have hparentAmbientSmooth : ContDiff ℝ 4 parentAmbient := by
        exact hparentSmooth.comp (finSuccSplit_contDiff n 4)
      have hnormalAmbientSmooth : ContDiff ℝ 4 normalAmbient := by
        exact hnormalSmooth.comp (finSuccSplit_contDiff n 4)
      have hchildAmbientSmooth : ContDiff ℝ 4 childAmbient := by
        exact hchildSmooth.comp (finSuccSplit_contDiff n 4)
      have hparentBound : ∀ q, q ≤ 4 →
          ‖iteratedFDeriv ℝ q parentAmbient x‖ * atoms.radius p.1 ^ q ≤ Mparent := by
        intro q hq
        have hnorm : ‖iteratedFDeriv ℝ q parentAmbient x‖ =
            ‖iteratedFDeriv ℝ q parent (split x)‖ := by
          simpa [parentAmbient, split, Function.comp_def] using
            (finSuccSplitIsometry n).norm_iteratedFDeriv_comp_right parent x q
        rw [hnorm]
        exact hparentScaled p.1 hpi q hq (split x)
      have hnormalBound : ∀ q, q ≤ 4 →
          ‖iteratedFDeriv ℝ q normalAmbient x‖ * atoms.radius p.1 ^ q ≤ Cp := by
        intro q hq
        have hnorm : ‖iteratedFDeriv ℝ q normalAmbient x‖ =
            ‖iteratedFDeriv ℝ q normal (split x)‖ := by
          simpa [normalAmbient, split, Function.comp_def] using
            (finSuccSplitIsometry n).norm_iteratedFDeriv_comp_right normal x q
        rw [hnorm]
        calc
          ‖iteratedFDeriv ℝ q normal (split x)‖ * atoms.radius p.1 ^ q ≤
              ‖iteratedFDeriv ℝ q ((partitions.partition p.1).cutoff p.2)
                (split x).1‖ * atoms.radius p.1 ^ q :=
            mul_le_mul_of_nonneg_right
              (norm_iteratedFDeriv_normalCoordinatePullback_le
                ((partitions.partition p.1).cutoff_contDiff p.2 |>.of_le (by norm_num))
                hq (split x)) (pow_nonneg (atoms.radius_pos p.1 hpi).le q)
          _ ≤ Cp := by
            simpa [EuclideanAtomFamily.intervalLiftScale, hpi] using
              (partitions.partition p.1).scaled_cutoff p.2 q hq (split x).1
      have hchildBound : ∀ q, q ≤ 4 →
          ‖iteratedFDeriv ℝ q childAmbient x‖ * atoms.radius p.1 ^ q ≤
            Cchild * atoms.radius p.1 ^ 2 := by
        intro q hq
        have hnorm : ‖iteratedFDeriv ℝ q childAmbient x‖ =
            ‖iteratedFDeriv ℝ q child (split x)‖ := by
          simpa [childAmbient, split, Function.comp_def] using
            (finSuccSplitIsometry n).norm_iteratedFDeriv_comp_right child x q
        rw [hnorm]
        exact (mul_le_mul_of_nonneg_right
          (norm_iteratedFDeriv_tangentialCoordinatePullback_le
            (atoms.root_contDiff p.1) hq (split x))
          (pow_nonneg (atoms.radius_pos p.1 hpi).le q)).trans
            (atoms.scaled_jets p.1 q hq (split x).2)
      have hbase := liftedAtom_scaledJets
        (m := n + 1) (parent := parentAmbient) (normal := normalAmbient)
        (child := childAmbient) (x := x) (atoms.radius_pos p.1 hpi)
        hMparent hCp hCchild hparentAmbientSmooth hnormalAmbientSmooth
        hchildAmbientSmooth hparentBound hnormalBound hchildBound hj
      have hrootEq : liftedRoot k = fun y ↦
          parentAmbient y * normalAmbient y * childAmbient y := by
        funext y
        simp [liftedRoot, parentAmbient, normalAmbient, childAmbient, normal, child,
          p, split, normalCoordinatePullback, tangentialCoordinatePullback]
      rw [hrootEq, mul_pow]
      have hpow : (2 : ℝ) ^ j ≤ 16 := by
        interval_cases j <;> norm_num
      calc
        ‖iteratedFDeriv ℝ j (fun y ↦
            parentAmbient y * normalAmbient y * childAmbient y) x‖ *
            (2 ^ j * atoms.radius p.1 ^ j) =
            (‖iteratedFDeriv ℝ j (fun y ↦
              parentAmbient y * normalAmbient y * childAmbient y) x‖ *
              atoms.radius p.1 ^ j) * 2 ^ j := by ring
        _ ≤ (256 * Mparent * Cp * Cchild * atoms.radius p.1 ^ 2) * 2 ^ j :=
          mul_le_mul_of_nonneg_right hbase (pow_nonneg (by norm_num) j)
        _ ≤ (256 * Mparent * Cp * Cchild * atoms.radius p.1 ^ 2) * 16 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (1024 * Mparent * Cp * Cchild) *
            (2 * atoms.radius p.1) ^ 2 := by ring
    · have hzero := atoms.root_eq_zero_of_not_active p.1 hpi
      have hfun : liftedRoot k = 0 := by
        funext y
        change parent (split y) * (partitions.partition p.1).cutoff p.2 (split y).1 *
          atoms.root p.1 (split y).2 = 0
        simp [hzero]
      rw [hfun]
      change ‖iteratedFDeriv ℝ j (fun _ : Fin (n + 1) → ℝ ↦ (0 : ℝ)) x‖ *
          (2 * atoms.radius p.1) ^ j ≤
        (1024 * Mparent * Cp * Cchild) * (2 * atoms.radius p.1) ^ 2
      rw [iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero, zero_mul]
      positivity

/-- Pull an atom family back through a uniformly conditioned continuous linear equivalence.
The input dilation is enlarged by both condition numbers.  The output radii grow by the inverse
Lipschitz bound, and the four-jet constant records the worst derivative loss. -/
noncomputable def EuclideanAtomFamily.pullbackContinuousLinearEquiv {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C K Kinv : ℝ} {B : ℕ}
    (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (atoms : EuclideanAtomFamily u (K * Kinv * A) radiusCap C B)
    (hK : 1 ≤ K) (hT : ‖T.toContinuousLinearMap‖ ≤ K)
    (hKinv : 1 ≤ Kinv) (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ Kinv)
    (hC : 0 ≤ C) :
    EuclideanAtomFamily (fun x ↦ u (T x)) A (Kinv * radiusCap)
      (C * (K * Kinv) ^ 4) B where
  root := fun i x ↦ atoms.root i (T x)
  active := atoms.active
  center := fun i ↦ T.symm (atoms.center i)
  radius := fun i ↦ Kinv * atoms.radius i
  root_eq_zero_of_not_active := by
    intro i hi
    rw [atoms.root_eq_zero_of_not_active i hi]
    rfl
  radius_pos := by
    intro i hi
    exact mul_pos (lt_of_lt_of_le zero_lt_one hKinv) (atoms.radius_pos i hi)
  radius_le_cap := by
    intro i hi
    exact mul_le_mul_of_nonneg_left (atoms.radius_le_cap i hi)
      (zero_le_one.trans hKinv)
  root_contDiff := by
    intro i
    exact (atoms.root_contDiff i).comp T.contDiff
  root_compact_support := by
    intro i
    simpa [Function.comp_def] using
      (atoms.root_compact_support i).comp_homeomorph T.toHomeomorph
  supported := by
    intro i x hx
    have hold := atoms.supported i hx
    rw [Metric.mem_ball] at hold ⊢
    have hrewrite : x - T.symm (atoms.center i) =
        T.symm (T x - atoms.center i) := by
      rw [map_sub, T.symm_apply_apply]
    rw [dist_eq_norm, hrewrite]
    rw [dist_eq_norm] at hold
    calc
      ‖T.symm (T x - atoms.center i)‖ ≤
          ‖T.symm.toContinuousLinearMap‖ * ‖T x - atoms.center i‖ :=
        T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ Kinv * ‖T x - atoms.center i‖ :=
        mul_le_mul_of_nonneg_right hTinv (norm_nonneg _)
      _ < Kinv * atoms.radius i :=
        mul_lt_mul_of_pos_left hold (lt_of_lt_of_le zero_lt_one hKinv)
  square_identity := by
    intro x
    exact atoms.square_identity (T x)
  dilated_overlap := by
    intro x s
    let small : Set ℕ := {i | i ∈ s ∧ i ∈ atoms.active ∧
      x ∈ Metric.ball (T.symm (atoms.center i)) (A * (Kinv * atoms.radius i))}
    let large : Set ℕ := {i | i ∈ s ∧ i ∈ atoms.active ∧
      T x ∈ Metric.ball (atoms.center i) ((K * Kinv * A) * atoms.radius i)}
    have hsub : small ⊆ large := by
      intro i hi
      change i ∈ s ∧ i ∈ atoms.active ∧
        x ∈ Metric.ball (T.symm (atoms.center i))
          (A * (Kinv * atoms.radius i)) at hi
      refine ⟨hi.1, hi.2.1, ?_⟩
      have hiball := hi.2.2
      rw [Metric.mem_ball] at hiball ⊢
      have hrewrite : T x - atoms.center i = T (x - T.symm (atoms.center i)) := by
        rw [map_sub, T.apply_symm_apply]
      rw [dist_eq_norm, hrewrite]
      rw [dist_eq_norm] at hiball
      calc
        ‖T (x - T.symm (atoms.center i))‖ ≤
            ‖T.toContinuousLinearMap‖ * ‖x - T.symm (atoms.center i)‖ :=
          T.toContinuousLinearMap.le_opNorm _
        _ ≤ K * ‖x - T.symm (atoms.center i)‖ :=
          mul_le_mul_of_nonneg_right hT (norm_nonneg _)
        _ < K * (A * (Kinv * atoms.radius i)) :=
          mul_lt_mul_of_pos_left hiball (lt_of_lt_of_le zero_lt_one hK)
        _ = (K * Kinv * A) * atoms.radius i := by ring
    have hfinite : large.Finite := s.finite_toSet.subset (fun _ hi ↦ hi.1)
    change Set.ncard small ≤ B
    exact (Set.ncard_le_ncard hsub hfinite).trans (atoms.dilated_overlap (T x) s)
  scaled_jets := by
    intro i j hj x
    by_cases hia : i ∈ atoms.active
    · have hri : 0 < atoms.radius i := atoms.radius_pos i hia
      have hcomp : iteratedFDeriv ℝ j (atoms.root i ∘ T) x =
          (iteratedFDeriv ℝ j (atoms.root i) (T x)).compContinuousLinearMap
            (fun _ ↦ T.toContinuousLinearMap) :=
        T.toContinuousLinearMap.iteratedFDeriv_comp_right (atoms.root_contDiff i) x
          (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (atoms.root i ∘ T) x‖ *
          (Kinv * atoms.radius i) ^ j ≤
        (C * (K * Kinv) ^ 4) * (Kinv * atoms.radius i) ^ 2
      rw [hcomp]
      have hprod : (∏ _ : Fin j, ‖T.toContinuousLinearMap‖) ≤ K ^ j := by
        calc
          (∏ _ : Fin j, ‖T.toContinuousLinearMap‖) ≤ ∏ _ : Fin j, K :=
            Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
              (fun _ _ ↦ hT)
          _ = K ^ j := by simp
      have hKi : 0 < Kinv := lt_of_lt_of_le zero_lt_one hKinv
      have hK0 : 0 ≤ K := zero_le_one.trans hK
      have hKinv0 : 0 ≤ Kinv := hKi.le
      have hcond : 1 ≤ K * Kinv := by nlinarith
      have hjpow : (K * Kinv) ^ j ≤ (K * Kinv) ^ 4 :=
        pow_le_pow_right₀ hcond hj
      have hnormComp :
          ‖(iteratedFDeriv ℝ j (atoms.root i) (T x)).compContinuousLinearMap
            (fun _ ↦ T.toContinuousLinearMap)‖ ≤
          ‖iteratedFDeriv ℝ j (atoms.root i) (T x)‖ * K ^ j := by
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      calc
        ‖(iteratedFDeriv ℝ j (atoms.root i) (T x)).compContinuousLinearMap
            (fun _ ↦ T.toContinuousLinearMap)‖ *
            (Kinv * atoms.radius i) ^ j ≤
          (‖iteratedFDeriv ℝ j (atoms.root i) (T x)‖ * K ^ j) *
            (Kinv * atoms.radius i) ^ j :=
          mul_le_mul_of_nonneg_right hnormComp
            (pow_nonneg (mul_nonneg hKinv0 hri.le) j)
        _ = (‖iteratedFDeriv ℝ j (atoms.root i) (T x)‖ * atoms.radius i ^ j) *
            (K * Kinv) ^ j := by
          rw [mul_pow]
          ring
        _ ≤ (C * atoms.radius i ^ 2) * (K * Kinv) ^ j :=
          mul_le_mul_of_nonneg_right (atoms.scaled_jets i j hj (T x))
            (pow_nonneg (mul_nonneg hK0 hKinv0) j)
        _ ≤ (C * atoms.radius i ^ 2) * (K * Kinv) ^ 4 :=
          mul_le_mul_of_nonneg_left hjpow (mul_nonneg hC (sq_nonneg _))
        _ ≤ (C * (K * Kinv) ^ 4) * (Kinv * atoms.radius i) ^ 2 := by
          have hsquare : atoms.radius i ^ 2 ≤ (Kinv * atoms.radius i) ^ 2 := by
            nlinarith [sq_nonneg ((Kinv - 1) * atoms.radius i)]
          calc
            (C * atoms.radius i ^ 2) * (K * Kinv) ^ 4 =
                (C * (K * Kinv) ^ 4) * atoms.radius i ^ 2 := by ring
            _ ≤ (C * (K * Kinv) ^ 4) * (Kinv * atoms.radius i) ^ 2 :=
              mul_le_mul_of_nonneg_left hsquare
                (mul_nonneg hC (pow_nonneg (mul_nonneg hK0 hKinv0) 4))
    · have hz := atoms.root_eq_zero_of_not_active i hia
      have hfun : (fun x ↦ atoms.root i (T x)) = 0 := by
        rw [hz]
        rfl
      rw [hfun]
      change ‖iteratedFDeriv ℝ j (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x‖ *
          (Kinv * atoms.radius i) ^ j ≤
        (C * (K * Kinv) ^ 4) * (Kinv * atoms.radius i) ^ 2
      rw [iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero, zero_mul]
      positivity
/-- The ambient automorphism taking canonical leading/trailing coordinates to the chosen
unit-direction frame. -/
def canonicalToUnitDirectionFrame {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (finSuccSplitEquiv n).trans (unitDirectionCoordinateFrame v hv)

theorem canonicalToUnitDirectionFrame_apply {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) (x : Fin (n + 1) → ℝ) :
    canonicalToUnitDirectionFrame v hv x =
      unitDirectionCoordinateFrame v hv (finSuccSplitIsometry n x) := rfl

theorem norm_canonicalToUnitDirectionFrame_le_two {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    ‖(canonicalToUnitDirectionFrame v hv).toContinuousLinearMap‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖unitDirectionCoordinateFrame v hv (finSuccSplitEquiv n x)‖ ≤ 2 * ‖x‖
  calc
    ‖unitDirectionCoordinateFrame v hv (finSuccSplitEquiv n x)‖ ≤
        2 * ‖finSuccSplitEquiv n x‖ :=
      norm_unitDirectionCoordinateFrame_apply_le_two_mul v hv _
    _ = 2 * ‖x‖ := by rw [norm_finSuccSplitEquiv]
theorem norm_canonicalToUnitDirectionFrame_symm_le_two {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    ‖(canonicalToUnitDirectionFrame v hv).symm.toContinuousLinearMap‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖finSuccJoinEquiv n ((unitDirectionCoordinateFrame v hv).symm x)‖ ≤ 2 * ‖x‖
  rw [norm_finSuccJoinEquiv]
  exact norm_unitDirectionCoordinateFrame_symm_apply_le_two_mul v hv x

/-- Undo the canonical unit-direction coordinates.  This is the concrete transport used after
the normal/tangential lift; it costs a factor two in radius and `4^4 = 256` in fourth-order jets. -/
noncomputable def EuclideanAtomFamily.fromUnitDirectionCoordinates {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} {A radiusCap C : ℝ} {B : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (atoms : EuclideanAtomFamily
      (fun x ↦ u (canonicalToUnitDirectionFrame v hv x))
      (4 * A) radiusCap C B) (hC : 0 ≤ C) :
    EuclideanAtomFamily u A (2 * radiusCap) (256 * C) B := by
  let Q := canonicalToUnitDirectionFrame v hv
  have atoms' : EuclideanAtomFamily
      (fun x ↦ u (Q x)) (((2 : ℝ) * 2) * A) radiusCap C B := by
    rw [show ((2 : ℝ) * 2) * A = 4 * A by ring]
    simpa [Q] using atoms
  let pulled := atoms'.pullbackContinuousLinearEquiv Q.symm
    (A := A) (K := 2) (Kinv := 2) (by norm_num)
    (norm_canonicalToUnitDirectionFrame_symm_le_two v hv)
    (by norm_num) (norm_canonicalToUnitDirectionFrame_le_two v hv) hC
  have htarget : (fun x ↦ (fun y ↦ u (Q y)) (Q.symm x)) = u := by
    funext x
    simp [Q]
  have hconstant : C * ((2 : ℝ) * 2) ^ 4 = 256 * C := by ring
  simpa [pulled, Q, hconstant, mul_assoc] using pulled.congrTarget htarget

/-! ## Quantitative curvature-split assembly -/

/-- Coordinates of an ambient point in the normal/tangential frame selected by a curvature
preprocessing package. -/
def curvatureSplitCoordinates {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C) :
    (Fin (n + 1) → ℝ) → (ℝ × (Fin n → ℝ)) :=
  (unitDirectionCoordinateFrame prep.direction prep.direction_norm).symm

/-- The parent cutoff pulled back to the selected normal/tangential frame. -/
def curvatureParentCutoffPullback {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  cutoff ∘ unitDirectionCoordinateFrame prep.direction prep.direction_norm

/-- The explicit square root of the main term after undoing the doubled curvature
normalization. -/
def curvatureMainRoot {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ)
    (root : (ℝ × (Fin n → ℝ)) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (Real.sqrt (1 / 2 : ℝ) * cutoff x) *
    root (curvatureSplitCoordinates prep x)

/-- The residual target before using that the tangential cutoff is one over the parent cutoff. -/
def curvatureCutoffResidual {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ)
    (zeta residual : (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * cutoff x ^ 2 *
    (zeta (curvatureSplitCoordinates prep x).2 ^ 2 *
      residual (curvatureSplitCoordinates prep x).2)

theorem curvatureMainRoot_contDiff {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    {root : (ℝ × (Fin n → ℝ)) → ℝ}
    (hcutoff : ContDiff ℝ 4 cutoff) (hroot : ContDiff ℝ 4 root) :
    ContDiff ℝ 4 (curvatureMainRoot prep cutoff root) := by
  have hcoordinates : ContDiff ℝ 4 (curvatureSplitCoordinates prep) :=
    (unitDirectionCoordinateFrame prep.direction prep.direction_norm).symm.contDiff
  have hconstant : ContDiff ℝ 4
      (fun _ : Fin (n + 1) → ℝ ↦ Real.sqrt (1 / 2 : ℝ)) := contDiff_const
  change ContDiff ℝ 4 (fun x ↦
    (Real.sqrt (1 / 2 : ℝ) * cutoff x) *
      root (curvatureSplitCoordinates prep x))
  exact (hconstant.mul hcutoff).mul (hroot.comp hcoordinates)

theorem curvatureMainRoot_compactSupport {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    (root : (ℝ × (Fin n → ℝ)) → ℝ)
    (hcutoff : HasCompactSupport cutoff) :
    HasCompactSupport (curvatureMainRoot prep cutoff root) := by
  have hscaled := hcutoff.smul_left
    (f := fun _ : Fin (n + 1) → ℝ ↦ Real.sqrt (1 / 2 : ℝ))
  change HasCompactSupport (fun x ↦ Real.sqrt (1 / 2 : ℝ) * cutoff x) at hscaled
  change HasCompactSupport (fun x ↦
    (Real.sqrt (1 / 2 : ℝ) * cutoff x) *
      root (curvatureSplitCoordinates prep x))
  exact hscaled.mul_right
theorem support_curvatureMainRoot_subset {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ)
    (root : (ℝ × (Fin n → ℝ)) → ℝ) :
    Function.support (curvatureMainRoot prep cutoff root) ⊆
      Function.support cutoff := by
  intro x hx hzero
  apply hx
  simp [curvatureMainRoot, hzero]

theorem curvatureMainRoot_sq {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ)
    (root : (ℝ × (Fin n → ℝ)) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    curvatureMainRoot prep cutoff root x ^ 2 =
      (1 / 2 : ℝ) * cutoff x ^ 2 *
        root (curvatureSplitCoordinates prep x) ^ 2 := by
  rw [curvatureMainRoot, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]

theorem support_curvatureCutoffResidual_subset {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ)
    (zeta residual : (Fin n → ℝ) → ℝ) :
    Function.support (curvatureCutoffResidual prep cutoff zeta residual) ⊆
      Function.support cutoff := by
  intro x hx hzero
  apply hx
  simp [curvatureCutoffResidual, hzero]

/-- Exactly the quantitative information which the bounded analytic split must supply to the
atom-assembly layer.  All bounds are global; the exact identities are needed only where the
actual parent cutoff is nonzero. -/
structure QuantitativeCurvatureSplitOutput {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    (cutoff : (Fin (n + 1) → ℝ) → ℝ)
    (parentRadius Mmain Azeta Aresidual : ℝ) where
  root : (ℝ × (Fin n → ℝ)) → ℝ
  residual : (Fin n → ℝ) → ℝ
  zeta : (Fin n → ℝ) → ℝ
  root_contDiff : ContDiff ℝ 4 root
  residual_contDiff : ContDiff ℝ 6 residual
  residual_nonnegative : ∀ y, 0 ≤ residual y
  zeta_contDiff : ContDiff ℝ 6 zeta
  zeta_compactSupport : HasCompactSupport zeta
  exact_square_on_cutoff : ∀ z,
    cutoff (unitDirectionCoordinateFrame prep.direction prep.direction_norm z) ≠ 0 →
      prep.input.function z = root z ^ 2 + residual z.2
  zeta_eq_one_on_cutoff : ∀ z,
    cutoff (unitDirectionCoordinateFrame prep.direction prep.direction_norm z) ≠ 0 →
      zeta z.2 = 1
  main_scaled_jets : ∀ j, j ≤ 4 → ∀ x,
    ‖iteratedFDeriv ℝ j (curvatureMainRoot prep cutoff root) x‖ *
        (2 * parentRadius) ^ j ≤ Mmain * (2 * parentRadius) ^ 2
  zeta_global_jets : ∀ j, j ≤ 6 → ∀ y,
    ‖iteratedFDeriv ℝ j zeta y‖ ≤ Azeta
  residual_global_jets : ∀ j, j ≤ 6 → ∀ y,
    ‖iteratedFDeriv ℝ j residual y‖ ≤ Aresidual

theorem QuantitativeCurvatureSplitOutput.target_identity {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    {prep : IntrinsicBoundedSplitPreprocessing n Φ C}
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    {parentRadius Mmain Azeta Aresidual : ℝ}
    (data : QuantitativeCurvatureSplitOutput prep cutoff
      parentRadius Mmain Azeta Aresidual) (x : Fin (n + 1) → ℝ) :
    curvatureMainRoot prep cutoff data.root x ^ 2 +
        curvatureCutoffResidual prep cutoff data.zeta data.residual x =
      cutoff x ^ 2 * Φ x := by
  by_cases hcut : cutoff x = 0
  · simp [curvatureMainRoot, curvatureCutoffResidual, hcut]
  · let T := unitDirectionCoordinateFrame prep.direction prep.direction_norm
    let z := T.symm x
    have hTz : T z = x := T.apply_symm_apply x
    have hsplit := data.exact_square_on_cutoff z (by simpa [T, hTz] using hcut)
    have hzeta := data.zeta_eq_one_on_cutoff z (by simpa [T, hTz] using hcut)
    have hfunction := congrFun prep.function_eq z
    have hfunction' : prep.input.function z = 2 * Φ x := by
      simpa [doubledCurvaturePullback, T, hTz] using hfunction
    rw [curvatureMainRoot_sq]
    simp only [curvatureCutoffResidual]
    have hcoordinates : curvatureSplitCoordinates prep x = z := by
      simp [curvatureSplitCoordinates, z, T]
    rw [hcoordinates, hzeta]
    norm_num
    nlinarith

/-- Assemble atomwise interval partitions from a single scale-uniform selector. -/
noncomputable def AtomwiseIntervalSquarePartitions.ofSelector {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C D Cp : ℝ} {B Bp : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B)
    (selector : ∀ r : ℝ, 0 < r → Nonempty (ScaledIntervalSquarePartition r D Cp Bp)) :
    AtomwiseIntervalSquarePartitions atoms D Cp Bp where
  partition := fun i ↦ Classical.choice
    (selector (atoms.intervalLiftScale i) (atoms.intervalLiftScale_pos i))

theorem curvatureParentCutoffPullback_contDiff {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    (hcutoff : ContDiff ℝ 4 cutoff) :
    ContDiff ℝ 4 (curvatureParentCutoffPullback prep cutoff) := by
  exact hcutoff.comp
    (unitDirectionCoordinateFrame prep.direction prep.direction_norm).contDiff

theorem curvatureParentCutoffPullback_compactSupport {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    (hcutoff : HasCompactSupport cutoff) :
    HasCompactSupport (curvatureParentCutoffPullback prep cutoff) := by
  simpa [curvatureParentCutoffPullback, Function.comp_def] using
    hcutoff.comp_homeomorph
      (unitDirectionCoordinateFrame prep.direction prep.direction_norm).toHomeomorph

/-- Pulling the parent cutoff into a unit-direction frame costs at most `2^j`, hence at most
sixteen through the fourth derivative. -/
theorem norm_iteratedFDeriv_curvatureParentCutoffPullback_le {n j : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C Acut : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    (hcutoff : ContDiff ℝ 4 cutoff) (hAcut : 0 ≤ Acut)
    (hcutoffBound : ∀ q, q ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ q cutoff x‖ ≤ Acut)
    (hj : j ≤ 4) (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ j (curvatureParentCutoffPullback prep cutoff) z‖ ≤
      16 * Acut := by
  let T := unitDirectionCoordinateFrame prep.direction prep.direction_norm
  have hpull := coordinateFramePullback_iteratedFDeriv
    (m := 4) hcutoff T z hj
  have hcomp : iteratedFDeriv ℝ j (curvatureParentCutoffPullback prep cutoff) z =
      (iteratedFDeriv ℝ j cutoff (T z)).compContinuousLinearMap
        (fun _ ↦ T.toContinuousLinearMap) := by
    simpa [curvatureParentCutoffPullback, coordinateFramePullback, T] using hpull
  rw [hcomp]
  have hnormT : ‖T.toContinuousLinearMap‖ ≤ 2 := by
    simpa [T] using norm_unitDirectionCoordinateFrame_le_two
      prep.direction prep.direction_norm
  have hprod : (∏ _ : Fin j, ‖T.toContinuousLinearMap‖) ≤ (2 : ℝ) ^ j := by
    calc
      (∏ _ : Fin j, ‖T.toContinuousLinearMap‖) ≤ ∏ _ : Fin j, (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hnormT)
      _ = (2 : ℝ) ^ j := by simp
  have hpow : (2 : ℝ) ^ j ≤ 16 := by
    interval_cases j <;> norm_num
  calc
    ‖(iteratedFDeriv ℝ j cutoff (T z)).compContinuousLinearMap
        (fun _ ↦ T.toContinuousLinearMap)‖ ≤
      ‖iteratedFDeriv ℝ j cutoff (T z)‖ *
        ∏ _ : Fin j, ‖T.toContinuousLinearMap‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ Acut * (2 : ℝ) ^ j :=
      mul_le_mul (hcutoffBound j hj (T z)) hprod
        (by positivity) hAcut
    _ ≤ Acut * 16 := mul_le_mul_of_nonneg_left hpow hAcut
    _ = 16 * Acut := by ring

theorem curvatureParentCutoffPullback_scaled_le {n j : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C Acut r : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    (hcutoff : ContDiff ℝ 4 cutoff) (hAcut : 0 ≤ Acut)
    (hcutoffBound : ∀ q, q ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ q cutoff x‖ ≤ Acut)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hj : j ≤ 4)
    (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ j (curvatureParentCutoffPullback prep cutoff) z‖ * r ^ j ≤
      16 * Acut := by
  have hglobal := norm_iteratedFDeriv_curvatureParentCutoffPullback_le
    prep hcutoff hAcut hcutoffBound hj z
  have hrpow : r ^ j ≤ 1 := pow_le_one₀ hr0 hr1
  calc
    ‖iteratedFDeriv ℝ j (curvatureParentCutoffPullback prep cutoff) z‖ * r ^ j ≤
        (16 * Acut) * r ^ j :=
      mul_le_mul_of_nonneg_right hglobal (pow_nonneg hr0 j)
    _ ≤ (16 * Acut) * 1 :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 16 * Acut := by ring

/-- Fixed child cap leaving enough room for interval lifting and the norm-two frame pullback. -/
def curvatureChildRadiusCap (A parentA : ℝ) : ℝ :=
  1 / (16 * (A + 1) * parentA)

theorem curvatureChildRadiusCap_pos {A parentA : ℝ}
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA) :
    0 < curvatureChildRadiusCap A parentA := by
  apply one_div_pos.mpr
  positivity

theorem curvatureChildRadiusCap_le_one {A parentA : ℝ}
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA) :
    curvatureChildRadiusCap A parentA ≤ 1 := by
  rw [curvatureChildRadiusCap, div_le_one (by positivity)]
  nlinarith [mul_pos (show 0 < A + 1 by linarith)
    (show 0 < parentA by linarith)]

theorem four_mul_curvatureChildRadiusCap_le_one {A parentA : ℝ}
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA) :
    4 * curvatureChildRadiusCap A parentA ≤ 1 := by
  rw [curvatureChildRadiusCap]
  have hden : 0 < 16 * (A + 1) * parentA := by positivity
  rw [show 4 * (1 / (16 * (A + 1) * parentA)) =
      4 / (16 * (A + 1) * parentA) by ring]
  rw [div_le_one hden]
  nlinarith [mul_pos (show 0 < A + 1 by linarith)
    (show 0 < parentA by linarith)]

/-- The exact margin inequality used after lift (factor two) and frame pullback (factor two). -/
theorem curvatureResidual_localization_margin
    {A parentA parentRadius parentDilation : ℝ}
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA)
    (hparentRadius : parentA⁻¹ ≤ parentRadius)
    (hD : 4 * A ≤ parentDilation) :
    (A + 1) * (4 * curvatureChildRadiusCap A parentA) +
        2 * parentRadius ≤ parentDilation * parentRadius := by
  have hAp : 0 < A + 1 := by linarith
  have hp : 0 < parentA := by linarith
  have hq : 0 < parentRadius := lt_of_lt_of_le (inv_pos.mpr hp) hparentRadius
  have hcap : (A + 1) * (4 * curvatureChildRadiusCap A parentA) =
      1 / (4 * parentA) := by
    rw [curvatureChildRadiusCap]
    field_simp
    ring
  have hinvQuarter : 1 / (4 * parentA) ≤ parentRadius / 4 := by
    have := mul_le_mul_of_nonneg_right hparentRadius (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa [div_eq_mul_inv] using this
  have hfour : parentRadius / 4 + 2 * parentRadius ≤ 4 * A * parentRadius := by
    nlinarith
  have hDmul : 4 * A * parentRadius ≤ parentDilation * parentRadius :=
    mul_le_mul_of_nonneg_right hD hq.le
  rw [hcap]
  nlinarith [hinvQuarter, hfour, hDmul]

theorem curvatureMain_ball_localization {n : ℕ}
    {A parentRadius parentDilation : ℝ} (hparentRadius : 0 < parentRadius)
    (hD : 2 * A ≤ parentDilation) :
    Metric.ball (0 : Fin n → ℝ) (A * (2 * parentRadius)) ⊆
      Metric.ball 0 (parentDilation * parentRadius) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hradius : A * (2 * parentRadius) ≤ parentDilation * parentRadius := by
    nlinarith
  exact hx.trans_le hradius

/-- Normalization used before applying the lower-dimensional induction hypothesis. -/
def curvatureResidualNormalizationConstant (Azeta Aresidual : ℝ) : ℝ :=
  max 1 (64 * (64 * Azeta * Azeta) * Aresidual)

def normalizedCurvatureResidual {n : ℕ}
    (zeta residual : (Fin n → ℝ) → ℝ) (Azeta Aresidual : ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun y ↦ (curvatureResidualNormalizationConstant Azeta Aresidual)⁻¹ *
    (zeta y ^ 2 * residual y)

theorem curvatureResidualNormalizationConstant_pos (Azeta Aresidual : ℝ) :
    0 < curvatureResidualNormalizationConstant Azeta Aresidual := by
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem QuantitativeCurvatureSplitOutput.normalized_residual {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    {prep : IntrinsicBoundedSplitPreprocessing n Φ C}
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    {parentRadius Mmain Azeta Aresidual : ℝ}
    (data : QuantitativeCurvatureSplitOutput prep cutoff
      parentRadius Mmain Azeta Aresidual)
    (hAzeta : 0 ≤ Azeta) (hAresidual : 0 ≤ Aresidual) :
    NormalizedNonnegativeC6
      (normalizedCurvatureResidual data.zeta data.residual Azeta Aresidual) := by
  change NormalizedNonnegativeC6 (fun x ↦
    (max 1 (64 * (64 * Azeta * Azeta) * Aresidual))⁻¹ *
      (data.zeta x ^ 2 * data.residual x))
  exact normalized_cutoffResidual data.residual_nonnegative data.zeta_contDiff
    data.residual_contDiff data.zeta_compactSupport hAzeta hAresidual
    data.zeta_global_jets data.residual_global_jets

/-- Explicit jet constant produced by normalize, recurse, lift, halve, and undo the frame. -/
def curvatureResidualAtomConstant
    (Acut Cp Cchild Azeta Aresidual : ℝ) : ℝ :=
  256 * (Real.sqrt (1 / 2 : ℝ) *
    (1024 * (16 * Acut) * Cp *
      (Real.sqrt (curvatureResidualNormalizationConstant Azeta Aresidual) * Cchild)))

theorem curvatureResidualAtomConstant_nonnegative
    {Acut Cp Cchild Azeta Aresidual : ℝ}
    (hAcut : 0 ≤ Acut) (hCp : 0 ≤ Cp) (hCchild : 0 ≤ Cchild) :
    0 ≤ curvatureResidualAtomConstant Acut Cp Cchild Azeta Aresidual := by
  unfold curvatureResidualAtomConstant
  positivity

/-- The entire residual path: normalize, invoke the lower-dimensional atoms, lift through the
normal interval partition, divide by the doubled-curvature factor, and undo the selected frame. -/
theorem exists_curvatureCutoffResidualAtoms {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    {prep : IntrinsicBoundedSplitPreprocessing n Φ C}
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    {parentRadius Mmain Azeta Aresidual A parentA Acut Cchild Cp : ℝ}
    {Bchild Bp : ℕ}
    (data : QuantitativeCurvatureSplitOutput prep cutoff
      parentRadius Mmain Azeta Aresidual)
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA)
    (hAcut : 0 ≤ Acut) (hCchild : 0 ≤ Cchild) (hCp : 0 ≤ Cp)
    (hAzeta : 0 ≤ Azeta) (hAresidual : 0 ≤ Aresidual)
    (hcutoffSmooth : ContDiff ℝ 4 cutoff)
    (hcutoffCompact : HasCompactSupport cutoff)
    (hcutoffBound : ∀ q, q ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ q cutoff x‖ ≤ Acut)
    (hchildren : ∀ w : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 w →
      Nonempty (EuclideanAtomFamily w (8 * A)
        (curvatureChildRadiusCap A parentA) Cchild Bchild))
    (hpartitions : ∀ r : ℝ, 0 < r →
      Nonempty (ScaledIntervalSquarePartition r (8 * A) Cp Bp)) :
    Nonempty (EuclideanAtomFamily
      (curvatureCutoffResidual prep cutoff data.zeta data.residual)
      A (4 * curvatureChildRadiusCap A parentA)
      (curvatureResidualAtomConstant Acut Cp Cchild Azeta Aresidual)
      (Bchild * Bp)) := by
  classical
  let childCap := curvatureChildRadiusCap A parentA
  let K := curvatureResidualNormalizationConstant Azeta Aresidual
  let normalized := normalizedCurvatureResidual data.zeta data.residual Azeta Aresidual
  have hK : 0 < K := curvatureResidualNormalizationConstant_pos _ _
  have hnormalized : NormalizedNonnegativeC6 normalized := by
    simpa [normalized] using data.normalized_residual hAzeta hAresidual
  obtain ⟨child₀⟩ := hchildren normalized hnormalized
  let childScaled₀ := child₀.constScale K hK.le
  have hchildTarget : (fun y ↦ K * normalized y) =
      (fun y ↦ data.zeta y ^ 2 * data.residual y) := by
    funext y
    dsimp [normalized, normalizedCurvatureResidual, K]
    rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  let childScaled := childScaled₀.congrTarget hchildTarget
  have hchildDilation : (8 : ℝ) * A = 2 * (4 * A) := by ring
  let child : EuclideanAtomFamily
      (fun y ↦ data.zeta y ^ 2 * data.residual y)
      (2 * (4 * A)) childCap (Real.sqrt K * Cchild) Bchild := by
    rw [← hchildDilation]
    exact childScaled
  have hpartitionSelector : ∀ r : ℝ, 0 < r →
      Nonempty (ScaledIntervalSquarePartition r (2 * (4 * A)) Cp Bp) := by
    intro r hr
    rw [← hchildDilation]
    exact hpartitions r hr
  let partitions : AtomwiseIntervalSquarePartitions child (2 * (4 * A)) Cp Bp :=
    AtomwiseIntervalSquarePartitions.ofSelector child hpartitionSelector
  have hchildCapOne : childCap ≤ 1 := by
    simpa [childCap] using curvatureChildRadiusCap_le_one hA hparentA
  have hparentScaled : ∀ i, i ∈ child.active → ∀ q, q ≤ 4 →
      ∀ z : ℝ × (Fin n → ℝ),
      ‖iteratedFDeriv ℝ q (curvatureParentCutoffPullback prep cutoff) z‖ *
          child.radius i ^ q ≤ 16 * Acut := by
    intro i hi q hq z
    exact curvatureParentCutoffPullback_scaled_le prep hcutoffSmooth hAcut
      hcutoffBound (child.radius_pos i hi).le
      ((child.radius_le_cap i hi).trans hchildCapOne) hq z
  let lifted := child.liftThroughNormalPartition partitions
    (curvatureParentCutoffPullback prep cutoff)
    (mul_nonneg (Real.sqrt_nonneg K) hCchild)
    hCp (by positivity : 0 ≤ 16 * Acut)
    (curvatureParentCutoffPullback_contDiff prep hcutoffSmooth)
    (curvatureParentCutoffPullback_compactSupport prep hcutoffCompact)
    hparentScaled
  let halved := lifted.constScale (1 / 2 : ℝ) (by norm_num)
  let Q := canonicalToUnitDirectionFrame prep.direction prep.direction_norm
  have hcanonicalTarget :
      (fun x ↦ (1 / 2 : ℝ) *
        ((curvatureParentCutoffPullback prep cutoff (finSuccSplitIsometry n x)) ^ 2 *
          ((fun y ↦ data.zeta y ^ 2 * data.residual y)
            (finSuccSplitIsometry n x).2))) =
      (fun x ↦ curvatureCutoffResidual prep cutoff data.zeta data.residual (Q x)) := by
    funext x
    have hcoordinates : curvatureSplitCoordinates prep (Q x) =
        finSuccSplitIsometry n x := by
      simp [curvatureSplitCoordinates, Q, canonicalToUnitDirectionFrame]
    rw [curvatureCutoffResidual, hcoordinates]
    simp [curvatureParentCutoffPullback, Q, canonicalToUnitDirectionFrame]
    ring
  let canonical := halved.congrTarget hcanonicalTarget
  let transported := canonical.fromUnitDirectionCoordinates
    prep.direction prep.direction_norm
    (by positivity)
  have hcap : 2 * (2 * childCap) = 4 * curvatureChildRadiusCap A parentA := by
    simp [childCap]
    ring
  have hconstant :
      256 * (Real.sqrt (1 / 2 : ℝ) *
        (1024 * (16 * Acut) * Cp * (Real.sqrt K * Cchild))) =
      curvatureResidualAtomConstant Acut Cp Cchild Azeta Aresidual := by
    rfl
  exact ⟨by
    rw [← hcap, ← hconstant]
    exact transported⟩

/-- Full local curvature-branch assembly from the narrowly quantitative analytic output.
The main square is added only after the residual atoms have been transported back to ambient
coordinates, so its natural `2 * parentRadius` support does not pay the frame condition number. -/
theorem exists_localizedCurvatureSplitAtomFamily {n : ℕ}
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    {prep : IntrinsicBoundedSplitPreprocessing n Φ C}
    {cutoff : (Fin (n + 1) → ℝ) → ℝ}
    {parentRadius Mmain Azeta Aresidual A parentA Acut Cchild Cp
      parentDilation : ℝ}
    {Bchild Bp : ℕ}
    (data : QuantitativeCurvatureSplitOutput prep cutoff
      parentRadius Mmain Azeta Aresidual)
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA)
    (hparentRadius : 0 < parentRadius)
    (hparentRadiusLower : parentA⁻¹ ≤ parentRadius)
    (hparentRadiusHalf : parentRadius ≤ 1 / 2)
    (hparentDilation : 4 * A ≤ parentDilation)
    (hMmain : 0 ≤ Mmain) (hAcut : 0 ≤ Acut)
    (hCchild : 0 ≤ Cchild) (hCp : 0 ≤ Cp)
    (hAzeta : 0 ≤ Azeta) (hAresidual : 0 ≤ Aresidual)
    (hcutoffSmooth : ContDiff ℝ 4 cutoff)
    (hcutoffCompact : HasCompactSupport cutoff)
    (hcutoffSupport : Function.support cutoff ⊆
      Metric.ball 0 (2 * parentRadius))
    (hcutoffBound : ∀ q, q ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ q cutoff x‖ ≤ Acut)
    (hchildren : ∀ w : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 w →
      Nonempty (EuclideanAtomFamily w (8 * A)
        (curvatureChildRadiusCap A parentA) Cchild Bchild))
    (hpartitions : ∀ r : ℝ, 0 < r →
      Nonempty (ScaledIntervalSquarePartition r (8 * A) Cp Bp)) :
    Nonempty (LocalizedEuclideanAtomFamily
      (fun x ↦ cutoff x ^ 2 * Φ x)
      A 1
      (max Mmain (curvatureResidualAtomConstant
        Acut Cp Cchild Azeta Aresidual))
      (1 + Bchild * Bp) 0 parentRadius parentDilation) := by
  obtain ⟨residualAtoms⟩ := exists_curvatureCutoffResidualAtoms
    data hA hparentA hAcut hCchild hCp hAzeta hAresidual
    hcutoffSmooth hcutoffCompact hcutoffBound hchildren hpartitions
  have hresidualSupport :
      Function.support (curvatureCutoffResidual prep cutoff data.zeta data.residual) ⊆
        Metric.ball (0 : Fin (n + 1) → ℝ) (2 * parentRadius) :=
    (support_curvatureCutoffResidual_subset prep cutoff data.zeta data.residual).trans
      hcutoffSupport
  have hmargin :
      (A + 1) * (4 * curvatureChildRadiusCap A parentA) +
          2 * parentRadius ≤ parentDilation * parentRadius :=
    curvatureResidual_localization_margin hA hparentA
      hparentRadiusLower hparentDilation
  let residualLocalizedSmall := residualAtoms.localizeOfTargetSupport
    (zero_le_one.trans hA) hresidualSupport hmargin
  have hresidualCap : 4 * curvatureChildRadiusCap A parentA ≤ 1 :=
    four_mul_curvatureChildRadiusCap_le_one hA hparentA
  let residualLocalized := residualLocalizedSmall.increaseRadiusCap hresidualCap
  have hmainRadius : 0 < 2 * parentRadius := by positivity
  have hmainRadiusCap : 2 * parentRadius ≤ 1 := by nlinarith
  have hmainLocal :
      Metric.ball (0 : Fin (n + 1) → ℝ) (A * (2 * parentRadius)) ⊆
        Metric.ball 0 (parentDilation * parentRadius) :=
    curvatureMain_ball_localization hparentRadius (by linarith)
  let main : LocalizedEuclideanAtomFamily
      (fun x ↦ curvatureMainRoot prep cutoff data.root x ^ 2)
      A 1 Mmain 1 0 parentRadius parentDilation :=
    singleLocalizedEuclideanAtomFamily hmainRadius hmainRadiusCap hMmain
      (curvatureMainRoot_contDiff prep hcutoffSmooth data.root_contDiff)
      (curvatureMainRoot_compactSupport prep data.root hcutoffCompact)
      ((support_curvatureMainRoot_subset prep cutoff data.root).trans hcutoffSupport)
      (fun _ ↦ rfl) data.main_scaled_jets hmainLocal
  let combined := main.add residualLocalized
  have htarget :
      (fun x ↦ curvatureMainRoot prep cutoff data.root x ^ 2 +
        curvatureCutoffResidual prep cutoff data.zeta data.residual x) =
      (fun x ↦ cutoff x ^ 2 * Φ x) := by
    funext x
    exact data.target_identity x
  exact ⟨combined.congrTarget htarget⟩

/-- Fine-cover specialization of the full local curvature assembly.  All cutoff estimates and
the lower/upper bounds on the intrinsic parent-radius ratio are discharged from the cover API. -/
theorem exists_localizedFineCoverCurvatureSplitAtomFamily {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ}
    {parentDilation sigma parentA : ℝ} {parentB : ℕ}
    (cover : FineQuantitativeScaleCover
      u parentDilation sigma parentA parentB)
    {i : ℕ} (hi : i ∈ cover.active)
    {Φ : (Fin (n + 1) → ℝ) → ℝ} {C : ℝ}
    (prep : IntrinsicBoundedSplitPreprocessing n Φ C)
    {Mmain Azeta Aresidual A Cchild Cp : ℝ} {Bchild Bp : ℕ}
    (data : QuantitativeCurvatureSplitOutput prep (cover.intrinsicCutoff i)
      (cover.radius i / nonnegativeJetScale u (cover.center i))
      Mmain Azeta Aresidual)
    (hA : 1 ≤ A) (hparentA : 1 ≤ parentA)
    (hsigma : sigma ≤ 1 / 2) (hparentDilation : 4 * A ≤ parentDilation)
    (hMmain : 0 ≤ Mmain) (hCchild : 0 ≤ Cchild) (hCp : 0 ≤ Cp)
    (hAzeta : 0 ≤ Azeta) (hAresidual : 0 ≤ Aresidual)
    (hchildren : ∀ w : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 w →
      Nonempty (EuclideanAtomFamily w (8 * A)
        (curvatureChildRadiusCap A parentA) Cchild Bchild))
    (hpartitions : ∀ r : ℝ, 0 < r →
      Nonempty (ScaledIntervalSquarePartition r (8 * A) Cp Bp)) :
    Nonempty (LocalizedEuclideanAtomFamily
      (fun x ↦ cover.intrinsicCutoff i x ^ 2 * Φ x)
      A 1
      (max Mmain (curvatureResidualAtomConstant
        (parentA ^ 7) Cp Cchild Azeta Aresidual))
      (1 + Bchild * Bp) 0
      (cover.radius i / nonnegativeJetScale u (cover.center i))
      parentDilation) := by
  let R := nonnegativeJetScale u (cover.center i)
  let q := cover.radius i / R
  have hq : 0 < q := by
    simpa [q, R] using cover.radiusRatio_pos hi
  have hparentApos : 0 < parentA := lt_of_lt_of_le zero_lt_one hparentA
  have hqLower : parentA⁻¹ ≤ q := by
    simpa [q, R] using cover.inv_le_radiusRatio hi hparentApos
  have hR : 0 < R := (cover.radius_pos i hi).trans_le
    (cover.radius_comparable i hi).1
  have hqSigma : q ≤ sigma := by
    dsimp [q]
    rw [div_le_iff₀ hR]
    exact cover.radius_le_fine i hi
  have hqHalf : q ≤ 1 / 2 := hqSigma.trans hsigma
  have hsupport : Function.support (cover.intrinsicCutoff i) ⊆
      Metric.ball (0 : Fin (n + 1) → ℝ) (2 * q) := by
    have hbase := cover.intrinsicCutoff_support_subset_radius hi
    have hradiusEq : cover.intrinsicCutoffRadius i = 2 * q := by
      dsimp [FineQuantitativeScaleCover.intrinsicCutoffRadius, q, R]
      ring
    rw [hradiusEq] at hbase
    exact hbase
  have hAcut : 0 ≤ parentA ^ 7 := pow_nonneg (zero_le_one.trans hparentA) 7
  have hcutoffBound : ∀ j, j ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ j (cover.intrinsicCutoff i) x‖ ≤ parentA ^ 7 := by
    intro j hj x
    exact cover.intrinsicCutoff_uniform_deriv_bound hparentA hi x j (hj.trans (by norm_num))
  simpa [q, R] using exists_localizedCurvatureSplitAtomFamily
    data hA hparentA hq hqLower hqHalf hparentDilation hMmain hAcut
    hCchild hCp hAzeta hAresidual
    ((cover.intrinsicCutoff_contDiff i).of_le (by norm_num))
    (cover.intrinsicCutoff_compactSupport hi) hsupport hcutoffBound
    hchildren hpartitions
end QuarticConvergence
end OptimalConvergenceRates
end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ExplicitSplitRootJetBounds
section
/-
  Quantitative calculus for the explicit root in the positive-curvature split.

  The key point is to regard

    sqrt (positiveIdentityRegularization a (raw z))

  as one fixed globally smooth scalar outer function composed with `raw`.  This avoids
  differentiating `Real.sqrt` on a moving positive range.
-/



open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- The regularized-positive-square-root jet estimate from the positive-value branch, specialized
to the product coordinates used by the curvature split.  The constant is independent of the
tangential dimension. -/
theorem exists_uniform_regularizedPositiveSqrt_prod_deriv_bound (a M : ℝ)
    (ha : 0 < a) (hM : 1 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {Phi : (ℝ × (Fin n → ℝ)) → ℝ}, ContDiff ℝ 4 Phi →
        ∀ x : ℝ × (Fin n → ℝ),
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
    ‖iteratedFDeriv ℝ j (outer ∘ Phi) x‖ ≤
        (j.factorial : ℝ) * K * M ^ j := hcomp
    _ ≤ (Nat.factorial 4 : ℝ) * K * M ^ 4 := by gcongr
    _ = A := rfl

/-- Uniform four-jet bound for the explicit Taylor root once the displacement and the raw Taylor
coefficient have common four-jet bounds.  This is the generic last step needed after quantitative
implicit-function and integral-remainder estimates have bounded those two inputs.

The coefficient is regularized *before* taking its square root.  Consequently the theorem needs
no pointwise lower-bound hypothesis on `raw`; positivity is built into the fixed outer function. -/
theorem exists_uniform_explicitSplitRoot_deriv_bound
    (a Mdisplacement Mraw : ℝ) (ha : 0 < a)
    (hMdisplacement : 1 ≤ Mdisplacement) (hMraw : 1 ≤ Mraw) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ}
        {displacement raw : (ℝ × (Fin n → ℝ)) → ℝ},
        ContDiff ℝ 4 displacement → ContDiff ℝ 4 raw →
        ∀ x : ℝ × (Fin n → ℝ),
          (∀ q, q ≤ 4 →
            ‖iteratedFDeriv ℝ q displacement x‖ ≤ Mdisplacement) →
          (∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q raw x‖ ≤ Mraw) →
          ∀ j, j ≤ 4 →
            ‖iteratedFDeriv ℝ j
              (fun z ↦ displacement z *
                Real.sqrt (positiveIdentityRegularization a (raw z))) x‖ ≤ A := by
  obtain ⟨Asqrt, hAsqrt, hsqrt⟩ :=
    exists_uniform_regularizedPositiveSqrt_prod_deriv_bound a Mraw ha hMraw
  let A : ℝ := 16 * Mdisplacement * Asqrt
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro n displacement raw hdisplacement hraw x hdisplacementBound hrawBound j hj
  have hsqrtSmooth : ContDiff ℝ 4 (regularizedPositiveSqrt a raw) :=
    regularizedPositiveSqrt_contDiff ha hraw
  have hproduct := norm_iteratedFDeriv_mul_le hdisplacement hsqrtSmooth x
    (by exact_mod_cast hj)
  have hsum :
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i displacement x‖ *
            ‖iteratedFDeriv ℝ (j - i) (regularizedPositiveSqrt a raw) x‖ ≤
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * Mdisplacement * Asqrt := by
    apply Finset.sum_le_sum
    intro i hi
    have hiJ : i ≤ j := Finset.mem_range_succ_iff.mp hi
    have hsubJ : j - i ≤ j := Nat.sub_le j i
    gcongr
    · exact hdisplacementBound i (hiJ.trans hj)
    · exact hsqrt hraw x hrawBound (j - i) (hsubJ.trans hj)
  have hchoose :
      (∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * Mdisplacement * Asqrt) =
        (2 : ℝ) ^ j * Mdisplacement * Asqrt := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    norm_cast
    rw [Nat.sum_range_choose]
  have hpow : (2 : ℝ) ^ j ≤ 16 := by
    interval_cases j <;> norm_num
  change ‖iteratedFDeriv ℝ j
    (fun z ↦ displacement z * regularizedPositiveSqrt a raw z) x‖ ≤ A
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i displacement x‖ *
            ‖iteratedFDeriv ℝ (j - i) (regularizedPositiveSqrt a raw) x‖ := hproduct
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * Mdisplacement * Asqrt := hsum
    _ = (2 : ℝ) ^ j * Mdisplacement * Asqrt := hchoose
    _ ≤ 16 * Mdisplacement * Asqrt := by gcongr
    _ = A := rfl

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ParametricIntegralJetBounds
section
/-
  Quantitative differentiation under a fixed compact parameter integral.
-/


open Set
open Filter
open MeasureTheory

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence


variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The derivative in the finite-dimensional parameter, leaving the integration variable fixed. -/
def parameterFDeriv (g : (D × ℝ) → F) (p : D × ℝ) : D →L[ℝ] F :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ D ℝ)

omit [FiniteDimensional ℝ D] [CompleteSpace F] in
theorem parameterFDeriv_contDiff {m : ℕ} {g : (D × ℝ) → F}
    (hg : ContDiff ℝ (m + 1) g) :
    ContDiff ℝ m (parameterFDeriv g) := by
  let inl : D →L[ℝ] (D × ℝ) := ContinuousLinearMap.inl ℝ D ℝ
  let precompose : (((D × ℝ) →L[ℝ] F) →L[ℝ] (D →L[ℝ] F)) :=
    (ContinuousLinearMap.compL ℝ D (D × ℝ) F).flip inl
  exact precompose.contDiff.comp
    (hg.fderiv_right (m := m) (by norm_num))

omit [FiniteDimensional ℝ D] [CompleteSpace F] in
theorem parameterFDeriv_eq_fderiv_section {g : (D × ℝ) → F}
    (hg : ContDiff ℝ 1 g) (x : D) (t : ℝ) :
    parameterFDeriv g (x, t) = fderiv ℝ (fun y : D ↦ g (y, t)) x := by
  let inl : D →L[ℝ] (D × ℝ) := ContinuousLinearMap.inl ℝ D ℝ
  have hembed : HasFDerivAt (fun y : D ↦ (y, t)) inl x := by
    fun_prop
  have hchain := (hg.differentiable (by norm_num) (x, t)).hasFDerivAt.comp x hembed
  simpa [parameterFDeriv, inl, Function.comp_def] using hchain.fderiv.symm

omit [CompleteSpace F] in
/-- Differentiation under the fixed compact integral, with the derivative expressed by
`parameterFDeriv`. -/
theorem hasFDerivAt_setIntegral_Icc {g : (D × ℝ) → F}
    (hg : ContDiff ℝ 1 g) (x₀ : D) :
    HasFDerivAt
      (fun x : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, g (x, t))
      (∫ t in Set.Icc (0 : ℝ) 1, parameterFDeriv g (x₀, t)) x₀ := by
  let F₀ : D → ℝ → F := fun x t ↦ g (x, t)
  let F' : D → ℝ → D →L[ℝ] F := fun x t ↦ parameterFDeriv g (x, t)
  have hF'cont : Continuous (Function.uncurry F') := by
    exact (parameterFDeriv_contDiff (m := 0) hg).continuous
  have hcompact : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hF'cont.norm.continuousOn
  have hbound : ∀ x ∈ Metric.closedBall x₀ 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖F' x t‖ ≤ C := by
    intro x hx t ht
    apply hC
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F₀) (F' := F') (x₀ := x₀)
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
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
  · refine Filter.Eventually.of_forall fun t x hx ↦ ?_
    simpa [F₀, F', parameterFDeriv, Function.comp_def] using
      (hg.differentiable (by norm_num) (x, t)).hasFDerivAt.comp x
        (show HasFDerivAt (fun y : D ↦ (y, t))
            (ContinuousLinearMap.inl ℝ D ℝ) x by fun_prop)

/-- A unit-length fixed parameter integral does not enlarge a uniform bound on any iterated
parameter derivative.  This is the quantitative companion to `contDiff_setIntegral_Icc`. -/
theorem norm_iteratedFDeriv_setIntegral_Icc_le (m : ℕ)
    {g : (D × ℝ) → F} (hg : ContDiff ℝ m g) (x : D) {M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ m (fun y : D ↦ g (y, t)) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ m
      (fun y : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, g (y, t)) x‖ ≤ M := by
  induction m generalizing F g with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
        (G := F) (C := M) (f := fun t : ℝ ↦ g (x, t))
        (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simpa [norm_iteratedFDeriv_zero] using hbound t ht)
      calc
        _ ≤ |M| := by
          simpa [abs_of_nonneg hM, Measure.restrict_apply_univ,
            Real.volume_real_Icc_of_le zero_le_one] using hnorm
        _ = M := abs_of_nonneg hM
  | succ m ih =>
      let dg : (D × ℝ) → (D →L[ℝ] F) := parameterFDeriv g
      have hgSucc : ContDiff ℝ (m + 1) g := by
        simpa [Nat.succ_eq_add_one] using hg
      have hdg : ContDiff ℝ m dg := parameterFDeriv_contDiff hgSucc
      have hfirst : fderiv ℝ
          (fun y : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, g (y, t)) =
          fun y : D ↦ ∫ t in Set.Icc (0 : ℝ) 1, dg (y, t) := by
        funext y
        exact (hasFDerivAt_setIntegral_Icc
          (hgSucc.of_le (by norm_num)) y).fderiv
      rw [← norm_iteratedFDeriv_fderiv (n := m), hfirst]
      apply ih hdg
      intro t ht
      have heq : (fun y : D ↦ dg (y, t)) =
          fderiv ℝ (fun y : D ↦ g (y, t)) := by
        funext y
        exact parameterFDeriv_eq_fderiv_section
          (hgSucc.of_le (by norm_num)) y t
      rw [heq, norm_iteratedFDeriv_fderiv]
      simpa [Nat.succ_eq_add_one] using hbound t ht

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.RawSquareCoefficientJetBounds
section
/-
  Quantitative bounds for the integral Taylor coefficient in the one-normal-coordinate split.
-/




open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- The affine normal segment from the minimizing graph to the point `z`, at parameter `s`. -/
def localSquareCoefficientPath {n : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) (s : ℝ)
    (z : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (graph.graph z.2 + s * (z.1 - graph.graph z.2), z.2)

theorem localSquareCoefficientPath_contDiff {n : ℕ}
    {input : NormalizedLocalSplitInput n} (graph : MinimizingGraphData input) (s : ℝ) :
    ContDiff ℝ 4 (localSquareCoefficientPath graph s) := by
  have hgraph : ContDiff ℝ 4 graph.graph := graph.graph_contDiff.of_le (by norm_num)
  unfold localSquareCoefficientPath
  fun_prop

/-- Applying the two fixed unit normal vectors loses no norm: a `j`-jet of the normal Hessian
is bounded by the ambient `(j+2)`-jet. -/
theorem norm_iteratedFDeriv_localNormalSecondDerivative_le {n j : ℕ}
    (input : NormalizedLocalSplitInput n) (z : ℝ × (Fin n → ℝ)) (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (localNormalSecondDerivative input) z‖ ≤
      ‖iteratedFDeriv ℝ (j + 2) input.function z‖ := by
  let e : ℝ × (Fin n → ℝ) := splitNormalDirection n
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun w ↦ fderiv ℝ input.function w e
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  have hDN : ContDiff ℝ 4 (fderiv ℝ N) :=
    hN.fderiv_right (m := 4) (by norm_num)
  have hfirst := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ N) (c := e) (x := z) (n := j)
    hDN.contDiffAt (by exact_mod_cast hj)
  have hDF : ContDiff ℝ 5 (fderiv ℝ input.function) :=
    input.contDiff.fderiv_right (m := 5) (by norm_num)
  have hsecond := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ input.function) (c := e) (x := z) (n := j + 1)
    hDF.contDiffAt (by exact_mod_cast (Nat.add_le_add_right hj 1))
  calc
    ‖iteratedFDeriv ℝ j (localNormalSecondDerivative input) z‖ ≤
        ‖e‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ N) z‖ := by
      change ‖iteratedFDeriv ℝ j
          (fun y ↦ fderiv ℝ N y e) z‖ ≤ _
      simpa [N, e] using hfirst
    _ = ‖iteratedFDeriv ℝ (j + 1) N z‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      simp [e, splitNormalDirection, Prod.norm_def]
    _ ≤ ‖e‖ * ‖iteratedFDeriv ℝ (j + 1) (fderiv ℝ input.function) z‖ :=
      hsecond
    _ = ‖iteratedFDeriv ℝ (j + 2) input.function z‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      simp [e, splitNormalDirection, Prod.norm_def]

/-- Coarse dimension-independent bound for the raw integral coefficient.  The two hypotheses are
exactly the inputs needed by the higher chain rule: ambient normal-Hessian jets along the segment
and jets of the segment map itself. -/
theorem norm_iteratedFDeriv_localRawSquareCoefficientFn_le
    {n j : ℕ} (input : NormalizedLocalSplitInput n)
    (graph : MinimizingGraphData input) (z : ℝ × (Fin n → ℝ))
    {MH D : ℝ} (hMH : 0 ≤ MH) (hD : 1 ≤ D) (hj : j ≤ 4)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q, q ≤ 4 →
      ‖iteratedFDeriv ℝ q (localNormalSecondDerivative input)
        (localSquareCoefficientPath graph s z)‖ ≤ MH)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q, 1 ≤ q → q ≤ 4 →
      ‖iteratedFDeriv ℝ q (localSquareCoefficientPath graph s) z‖ ≤ D ^ q) :
    ‖iteratedFDeriv ℝ j (localRawSquareCoefficientFn input graph) z‖ ≤
      (Nat.factorial 4 : ℝ) * MH * D ^ 4 := by
  let B : ℝ := (Nat.factorial 4 : ℝ) * MH * D ^ 4
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hintegrand : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j
        (fun w ↦ localRawSquareCoefficientIntegrand input graph (w, s)) z‖ ≤ B := by
    intro s hs
    let path := localSquareCoefficientPath graph s
    have hcompSmooth : ContDiff ℝ 4
        (localNormalSecondDerivative input ∘ path) :=
      (localNormalSecondDerivative_contDiff input).comp
        (localSquareCoefficientPath_contDiff graph s)
    have hcomp := norm_iteratedFDeriv_comp_le
      (localNormalSecondDerivative_contDiff input)
      (localSquareCoefficientPath_contDiff graph s)
      (by exact_mod_cast hj) z (C := MH) (D := D)
      (fun q hq ↦ hH s hs q (hq.trans hj))
      (fun q hqOne hq ↦ hpath s hs q hqOne (hq.trans hj))
    have hsAbs : |1 - s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hfactorial : (j.factorial : ℝ) ≤ (Nat.factorial 4 : ℝ) := by
      exact_mod_cast Nat.factorial_le hj
    have hpower : D ^ j ≤ D ^ 4 := pow_le_pow_right₀ hD hj
    have hscale :
        ‖iteratedFDeriv ℝ j
          (fun w ↦ localRawSquareCoefficientIntegrand input graph (w, s)) z‖ =
          |1 - s| *
            ‖iteratedFDeriv ℝ j
              (localNormalSecondDerivative input ∘ path) z‖ := by
      have heq : (fun w ↦ localRawSquareCoefficientIntegrand input graph (w, s)) =
          (1 - s) • (localNormalSecondDerivative input ∘ path) := by
        funext w
        simp [localRawSquareCoefficientIntegrand, localSquareCoefficientPath,
          path, smul_eq_mul]
      rw [heq,
        iteratedFDeriv_const_smul_apply
          (i := j) (a := 1 - s) ((hcompSmooth.of_le (by exact_mod_cast hj)).contDiffAt),
        norm_smul, Real.norm_eq_abs]
    rw [hscale]
    calc
      |1 - s| * ‖iteratedFDeriv ℝ j
          (localNormalSecondDerivative input ∘ path) z‖ ≤
          1 * ((j.factorial : ℝ) * MH * D ^ j) := by gcongr
      _ = (j.factorial : ℝ) * MH * D ^ j := one_mul _
      _ ≤ (Nat.factorial 4 : ℝ) * MH * D ^ 4 := by gcongr
      _ = B := rfl
  have hIntegral := norm_iteratedFDeriv_setIntegral_Icc_le j
    ((localRawSquareCoefficientIntegrand_contDiff input graph).of_le
      (by exact_mod_cast hj)) z hB hintegrand
  change ‖iteratedFDeriv ℝ j
      (fun y ↦ ∫ t in Set.Icc (0 : ℝ) 1,
        localRawSquareCoefficientIntegrand input graph (y, t)) z‖ ≤ _
  simpa [B] using hIntegral

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ImplicitGraphJetBounds
section
/-
  Quantitative jet bootstrapping for the one-dimensional implicit graph used by the
  positive-curvature split.

  The main device is the exact identity

    DX = -(\partial_tt F \circ G)⁻¹ • (\partial_ty F \circ G),

  with `G y = (X y, y)`.  Strict normal curvature makes the reciprocal harmless.  We
  implement it by a fixed globally smooth positive regularization, so ordinary global
  `ContDiff` composition bounds apply without introducing a punctured-domain calculus.
-/



open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A globally smooth reciprocal which agrees with `x⁻¹` for `x ≥ a`. -/
def regularizedPositiveReciprocal (a x : ℝ) : ℝ :=
  (positiveIdentityRegularization a x)⁻¹

theorem regularizedPositiveReciprocal_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 4 (regularizedPositiveReciprocal a) := by
  exact (positiveIdentityRegularization_contDiff a).inv
    (fun x ↦ ne_of_gt (positiveIdentityRegularization_pos ha))

theorem regularizedPositiveReciprocal_eq_inv {a x : ℝ} (ha : 0 < a)
    (hax : a ≤ x) : regularizedPositiveReciprocal a x = x⁻¹ := by
  rw [regularizedPositiveReciprocal, positiveIdentityRegularization_eq_self ha hax]

/-- On a bounded interval the fixed regularized reciprocal has one common four-jet bound. -/
theorem exists_regularizedPositiveReciprocal_scalar_deriv_bound (a B : ℝ)
    (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, |t| ≤ B → ∀ j, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (regularizedPositiveReciprocal a) t‖ ≤ K := by
  have houter : ContDiff ℝ 4 (regularizedPositiveReciprocal a) :=
    regularizedPositiveReciprocal_contDiff ha
  have hbound (j : ℕ) (hj : j ≤ 4) :
      ∃ K : ℝ, ∀ t ∈ Set.Icc (-B) B,
        ‖iteratedFDeriv ℝ j (regularizedPositiveReciprocal a) t‖ ≤ K :=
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

/-- The graph embedding `y ↦ (X(y),y)`. -/
def implicitGraphLift {n : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) (y : Fin n → ℝ) : ℝ × (Fin n → ℝ) :=
  (graph.graph y, y)

/-- The normal Hessian coefficient `∂_tt F`. -/
def implicitGraphNormalCurvatureField {n : ℕ} (input : NormalizedLocalSplitInput n)
    (z : ℝ × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ input.function w (splitNormalDirection n)) z
    (splitNormalDirection n)

/-- The mixed normal-tangential Hessian coefficient `∂_ty F`. -/
def implicitGraphNormalTangentialField {n : ℕ} (input : NormalizedLocalSplitInput n)
    (z : ℝ × (Fin n → ℝ)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ (fun w ↦ fderiv ℝ input.function w (splitNormalDirection n)) z).comp
    (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))

/-- Exact first-derivative identity for the minimizing graph, in a form suited to repeated
quantitative differentiation. -/
theorem MinimizingGraphData.fderiv_eq_regularizedReciprocal_smul_tangential
    {n : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) :
    fderiv ℝ graph.graph = fun y ↦
      (-regularizedPositiveReciprocal (1 / 8)
        (implicitGraphNormalCurvatureField input (implicitGraphLift graph y))) •
          implicitGraphNormalTangentialField input (implicitGraphLift graph y) := by
  funext y
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun z ↦
    fderiv ℝ input.function z (splitNormalDirection n)
  let G : (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) := fun w ↦ (graph.graph w, w)
  let T : (Fin n → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
    ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  have hG : ContDiff ℝ 5 G := graph.graph_contDiff.prodMk contDiff_id
  have hGderiv : fderiv ℝ G y =
      (fderiv ℝ graph.graph y).prod
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    simpa [G, fderiv_fun_id] using
      (graph.graph_contDiff.differentiable (by norm_num) y).fderiv_prodMk differentiableAt_id
  have hstationary : N ∘ G = fun _ ↦ 0 := by
    funext w
    exact graph.first_derivative_zero w
  have hstationaryDeriv :
      (fderiv ℝ N (G y)).comp (fderiv ℝ G y) = 0 := by
    have h := congrArg (fun f ↦ fderiv ℝ f y) hstationary
    change fderiv ℝ (N ∘ G) y = fderiv ℝ (fun _ ↦ (0 : ℝ)) y at h
    rw [fderiv_comp y (hN.differentiable (by norm_num) (G y))
      (hG.differentiable (by norm_num) y)] at h
    simpa using h
  have hcurvature : (1 / 4 : ℝ) ≤
      implicitGraphNormalCurvatureField input (implicitGraphLift graph y) := by
    exact input.normal_curvature (graph.graph y, y) (graph.graph_point_mem y)
  have hreg : regularizedPositiveReciprocal (1 / 8)
      (implicitGraphNormalCurvatureField input (implicitGraphLift graph y)) =
        (implicitGraphNormalCurvatureField input (implicitGraphLift graph y))⁻¹ := by
    apply regularizedPositiveReciprocal_eq_inv (by norm_num)
    linarith
  ext v
  have hzero : fderiv ℝ N (G y) (fderiv ℝ graph.graph y v, v) = 0 := by
    have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L v) hstationaryDeriv
    rw [hGderiv] at happ
    simpa using happ
  have hdecomp : (fderiv ℝ graph.graph y v, v) =
      (fderiv ℝ graph.graph y v) • splitNormalDirection n + T v := by
    ext <;> simp [splitNormalDirection, T]
  rw [hdecomp, map_add, map_smul] at hzero
  have hcurvatureNe :
      implicitGraphNormalCurvatureField input (implicitGraphLift graph y) = 0 -> False :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hcurvature)
  change fderiv ℝ graph.graph y v =
    (-regularizedPositiveReciprocal (1 / 8)
      (implicitGraphNormalCurvatureField input (implicitGraphLift graph y))) *
        implicitGraphNormalTangentialField input (implicitGraphLift graph y) v
  rw [hreg]
  have heq : implicitGraphNormalCurvatureField input (implicitGraphLift graph y) *
      fderiv ℝ graph.graph y v =
        -implicitGraphNormalTangentialField input (implicitGraphLift graph y) v := by
    simpa [implicitGraphNormalCurvatureField, implicitGraphNormalTangentialField,
      implicitGraphLift, N, G, T, mul_comm] using eq_neg_of_add_eq_zero_left hzero
  calc
    fderiv ℝ graph.graph y v =
        (implicitGraphNormalCurvatureField input (implicitGraphLift graph y))⁻¹ *
          (implicitGraphNormalCurvatureField input (implicitGraphLift graph y) *
            fderiv ℝ graph.graph y v) := by field_simp
    _ = (implicitGraphNormalCurvatureField input (implicitGraphLift graph y))⁻¹ *
        (-implicitGraphNormalTangentialField input (implicitGraphLift graph y) v) := by rw [heq]
    _ = (-(implicitGraphNormalCurvatureField input (implicitGraphLift graph y))⁻¹) *
        implicitGraphNormalTangentialField input (implicitGraphLift graph y) v := by ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ImplicitGraphJetRecurrence
section
/-
  Quantitative composition estimates supporting the implicit-graph jet recurrence.
-/


open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

theorem implicitGraphNormalCurvatureField_contDiff {n : ℕ}
    (input : NormalizedLocalSplitInput n) :
    ContDiff ℝ 4 (implicitGraphNormalCurvatureField input) := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun z ↦
    fderiv ℝ input.function z (splitNormalDirection n)
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  exact (hN.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const

theorem implicitGraphNormalTangentialField_contDiff {n : ℕ}
    (input : NormalizedLocalSplitInput n) :
    ContDiff ℝ 4 (implicitGraphNormalTangentialField input) := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun z ↦
    fderiv ℝ input.function z (splitNormalDirection n)
  let T : (Fin n → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
    ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)
  let precompose :
      (((ℝ × (Fin n → ℝ)) →L[ℝ] ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ)) ℝ).flip T
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  exact precompose.contDiff.comp (hN.fderiv_right (m := 4) (by norm_num))

/-- Slicing two unit normal/tangential directions out of the ambient derivative does not
increase its norm. -/
theorem norm_iteratedFDeriv_implicitGraphNormalCurvatureField_le
    {n q : ℕ} (input : NormalizedLocalSplitInput n) (hq : q ≤ 4)
    (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ q (implicitGraphNormalCurvatureField input) z‖ ≤
      ‖iteratedFDeriv ℝ (q + 2) input.function z‖ := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun w ↦
    fderiv ℝ input.function w (splitNormalDirection n)
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  have houter := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ N) (c := splitNormalDirection n) (x := z) (n := q)
    ((hN.fderiv_right (m := 4) (by norm_num)).contDiffAt)
    (by exact_mod_cast hq)
  have hinner := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ input.function) (c := splitNormalDirection n) (x := z) (n := q + 1)
    ((input.contDiff.fderiv_right (m := 5) (by norm_num)).contDiffAt)
    (by exact_mod_cast Nat.succ_le_succ hq)
  calc
    ‖iteratedFDeriv ℝ q (implicitGraphNormalCurvatureField input) z‖ ≤
        ‖splitNormalDirection n‖ * ‖iteratedFDeriv ℝ q (fderiv ℝ N) z‖ := by
      change ‖iteratedFDeriv ℝ q
          (fun y ↦ fderiv ℝ N y (splitNormalDirection n)) z‖ ≤ _
      simpa [N] using houter
    _ = ‖iteratedFDeriv ℝ (q + 1) N z‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      simp [splitNormalDirection, Prod.norm_def]
    _ ≤ ‖splitNormalDirection n‖ *
        ‖iteratedFDeriv ℝ (q + 1) (fderiv ℝ input.function) z‖ := by
      simpa [N] using hinner
    _ = ‖iteratedFDeriv ℝ (q + 2) input.function z‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      simp [splitNormalDirection, Prod.norm_def]

/-- The mixed normal-tangential field is another norm-one slice of the ambient Hessian. -/
theorem norm_iteratedFDeriv_implicitGraphNormalTangentialField_le
    {n q : ℕ} (input : NormalizedLocalSplitInput n) (hq : q ≤ 4)
    (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ q (implicitGraphNormalTangentialField input) z‖ ≤
      ‖iteratedFDeriv ℝ (q + 2) input.function z‖ := by
  let N : (ℝ × (Fin n → ℝ)) → ℝ := fun w ↦
    fderiv ℝ input.function w (splitNormalDirection n)
  let T : (Fin n → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
    ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)
  let precompose :
      (((ℝ × (Fin n → ℝ)) →L[ℝ] ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ)) ℝ).flip T
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖((0 : ℝ), v)‖ ≤ 1 * ‖v‖
    simp [Prod.norm_def]
  have hprecompose : ‖precompose‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    change ‖L.comp T‖ ≤ 1 * ‖L‖
    exact (ContinuousLinearMap.opNorm_comp_le L T).trans (by
      calc
        ‖L‖ * ‖T‖ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg L)
        _ = 1 * ‖L‖ := by ring)
  have hN : ContDiff ℝ 5 N := by
    exact (input.contDiff.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
  have hp := precompose.norm_iteratedFDeriv_comp_left (x := z)
    ((hN.fderiv_right (m := 4) (by norm_num)).contDiffAt)
    (by exact_mod_cast hq)
  have hinner := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ input.function) (c := splitNormalDirection n) (x := z) (n := q + 1)
    ((input.contDiff.fderiv_right (m := 5) (by norm_num)).contDiffAt)
    (by exact_mod_cast Nat.succ_le_succ hq)
  calc
    ‖iteratedFDeriv ℝ q (implicitGraphNormalTangentialField input) z‖ ≤
        ‖precompose‖ * ‖iteratedFDeriv ℝ q (fderiv ℝ N) z‖ := by
      change ‖iteratedFDeriv ℝ q (precompose ∘ fderiv ℝ N) z‖ ≤ _
      simpa [precompose, T] using hp
    _ ≤ ‖iteratedFDeriv ℝ q (fderiv ℝ N) z‖ := by
      calc
        _ ≤ 1 * ‖iteratedFDeriv ℝ q (fderiv ℝ N) z‖ :=
          mul_le_mul_of_nonneg_right hprecompose (norm_nonneg _)
        _ = _ := one_mul _
    _ = ‖iteratedFDeriv ℝ (q + 1) N z‖ := by
      rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖splitNormalDirection n‖ *
        ‖iteratedFDeriv ℝ (q + 1) (fderiv ℝ input.function) z‖ := by
      simpa [N] using hinner
    _ = ‖iteratedFDeriv ℝ (q + 2) input.function z‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      simp [splitNormalDirection, Prod.norm_def]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ImplicitGraphCompositionBounds
section
/-
  Composition bounds for the normal Hessian fields along an implicit minimizing graph.
-/


noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

private theorem norm_multilinear_prod_le_max
    {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ContinuousMultilinearMap ℝ E F) (g : ContinuousMultilinearMap ℝ E G) :
    ‖f.prod g‖ ≤ max ‖f‖ ‖g‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (le_trans (norm_nonneg f) (le_max_left _ _))
  intro m
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  apply max_le
  · exact (f.le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (le_max_left ‖f‖ ‖g‖) (by positivity))
  · exact (g.le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (le_max_right ‖f‖ ‖g‖) (by positivity))

private theorem norm_iteratedFDeriv_id_le_one
    {n q : ℕ} (y : Fin n → ℝ) (hqOne : 1 ≤ q) (hq : q ≤ 5) :
    ‖iteratedFDeriv ℝ q (fun w : Fin n → ℝ ↦ w) y‖ ≤ 1 := by
  have hfd : fderiv ℝ (fun w : Fin n → ℝ ↦ w) =
      fun _ ↦ ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    funext w
    rw [fderiv_fun_id]
  interval_cases q
  · rw [norm_iteratedFDeriv_one, hfd]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), hfd, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  · rw [← norm_iteratedFDeriv_fderiv (n := 2), hfd, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  · rw [← norm_iteratedFDeriv_fderiv (n := 3), hfd, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  · rw [← norm_iteratedFDeriv_fderiv (n := 4), hfd, iteratedFDeriv_const_of_ne (by norm_num)]
    simp

theorem implicitGraphLift_contDiff {n : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) :
    ContDiff ℝ 5 (implicitGraphLift graph) :=
  graph.graph_contDiff.prodMk contDiff_id

/-- A common jet bound for the graph yields the power-form jet bound for its product lift
required by the higher chain rule. -/
theorem norm_iteratedFDeriv_implicitGraphLift_le
    {n q : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) (y : Fin n → ℝ) {B : ℝ}
    (hB : 1 ≤ B)
    (hgraph : ∀ k, 1 ≤ k → k ≤ q →
      ‖iteratedFDeriv ℝ k graph.graph y‖ ≤ B)
    (hqOne : 1 ≤ q) (hq : q ≤ 5) :
    ‖iteratedFDeriv ℝ q (implicitGraphLift graph) y‖ ≤ B ^ q := by
  change ‖iteratedFDeriv ℝ q (fun w ↦ (graph.graph w, w)) y‖ ≤ B ^ q
  have hprod := iteratedFDeriv_prodMk (x := y) (i := q)
    graph.graph_contDiff.contDiffAt contDiff_id.contDiffAt
      (by exact_mod_cast hq)
  change iteratedFDeriv ℝ q (fun w ↦ (graph.graph w, w)) y = _ at hprod
  rw [hprod]
  calc
    ‖(iteratedFDeriv ℝ q graph.graph y).prod
        (iteratedFDeriv ℝ q (fun w : Fin n → ℝ ↦ w) y)‖ ≤
        max ‖iteratedFDeriv ℝ q graph.graph y‖
          ‖iteratedFDeriv ℝ q (fun w : Fin n → ℝ ↦ w) y‖ :=
      norm_multilinear_prod_le_max _ _
    _ ≤ B := max_le (hgraph q hqOne le_rfl)
      ((norm_iteratedFDeriv_id_le_one y hqOne hq).trans hB)
    _ = B ^ 1 := by ring
    _ ≤ B ^ q := pow_le_pow_right₀ hB hqOne

-- The lower bound on M is retained for the common chain-rule interface.
set_option linter.unusedVariables false in
/-- Quantitative chain-rule bound for the normal curvature along the graph. -/
theorem norm_iteratedFDeriv_normalCurvature_comp_graph_le
    {n q : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) (y : Fin n → ℝ) {M B : ℝ}
    (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hambient : ∀ k, k ≤ 6 →
      ‖iteratedFDeriv ℝ k input.function (implicitGraphLift graph y)‖ ≤ M)
    (hgraph : ∀ k, 1 ≤ k → k ≤ q →
      ‖iteratedFDeriv ℝ k graph.graph y‖ ≤ B)
    (hq : q ≤ 4) :
    ‖iteratedFDeriv ℝ q
      (fun w ↦ implicitGraphNormalCurvatureField input (implicitGraphLift graph w)) y‖ ≤
        q.factorial * M * B ^ q := by
  have hcomp := norm_iteratedFDeriv_comp_le (N := 4)
    (implicitGraphNormalCurvatureField_contDiff input)
    ((implicitGraphLift_contDiff graph).of_le (by norm_num)) (by exact_mod_cast hq) y
    (C := M) (D := B)
    (fun i hi ↦
      (norm_iteratedFDeriv_implicitGraphNormalCurvatureField_le input
        (by omega : i ≤ 4) (implicitGraphLift graph y)).trans
          (hambient (i + 2) (by omega)))
    (fun i hiOne hi ↦
      norm_iteratedFDeriv_implicitGraphLift_le graph y hB
        (fun k hkOne hki ↦ hgraph k hkOne (hki.trans hi)) hiOne
        ((hi.trans hq).trans (by norm_num : 4 ≤ 5)))
  have hfunctions :
      (fun w ↦ implicitGraphNormalCurvatureField input (implicitGraphLift graph w)) =
        implicitGraphNormalCurvatureField input ∘ implicitGraphLift graph := by
    rfl
  rw [hfunctions]
  exact hcomp

-- The lower bound on M is retained for the common chain-rule interface.
set_option linter.unusedVariables false in
/-- Quantitative chain-rule bound for the mixed normal-tangential Hessian along the graph. -/
theorem norm_iteratedFDeriv_normalTangential_comp_graph_le
    {n q : ℕ} {input : NormalizedLocalSplitInput n}
    (graph : MinimizingGraphData input) (y : Fin n → ℝ) {M B : ℝ}
    (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hambient : ∀ k, k ≤ 6 →
      ‖iteratedFDeriv ℝ k input.function (implicitGraphLift graph y)‖ ≤ M)
    (hgraph : ∀ k, 1 ≤ k → k ≤ q →
      ‖iteratedFDeriv ℝ k graph.graph y‖ ≤ B)
    (hq : q ≤ 4) :
    ‖iteratedFDeriv ℝ q
      (fun w ↦ implicitGraphNormalTangentialField input (implicitGraphLift graph w)) y‖ ≤
        q.factorial * M * B ^ q := by
  have hcomp := norm_iteratedFDeriv_comp_le (N := 4)
    (implicitGraphNormalTangentialField_contDiff input)
    ((implicitGraphLift_contDiff graph).of_le (by norm_num)) (by exact_mod_cast hq) y
    (C := M) (D := B)
    (fun i hi ↦
      (norm_iteratedFDeriv_implicitGraphNormalTangentialField_le input
        (by omega : i ≤ 4) (implicitGraphLift graph y)).trans
          (hambient (i + 2) (by omega)))
    (fun i hiOne hi ↦
      norm_iteratedFDeriv_implicitGraphLift_le graph y hB
        (fun k hkOne hki ↦ hgraph k hkOne (hki.trans hi)) hiOne
        ((hi.trans hq).trans (by norm_num : 4 ≤ 5)))
  have hfunctions :
      (fun w ↦ implicitGraphNormalTangentialField input (implicitGraphLift graph w)) =
        implicitGraphNormalTangentialField input ∘ implicitGraphLift graph := by
    rfl
  rw [hfunctions]
  exact hcomp

end QuarticConvergence
end OptimalConvergenceRates

end
end
