-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G24
import BGHPort.G21
import BGHPort.G23
import OptimalConvergenceRates.BasicNotions.BoxCones
import OptimalConvergenceRates.BasicNotions.SOSVector
import BGHPort.G16
import Mathlib.Topology.Algebra.Polynomial

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.FilteredRootHessian
section
/-
  Root-count-free square-function estimates for rotation Hessians of the
  retained roots and their normalized Boolean filters.

  The basic rotation Hessian below is the exact second derivative obtained
  by applying two ambient coordinate-rotation vector fields.  Keeping the
  correction term is essential: the vector field itself depends on the
  evaluation point.
-/






open MvPolynomial Finset Set Filter
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


/-- The linear coordinate-rotation vector field `x_i e_j - x_j e_i`. -/
def coordinateRotationVector {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Pi.single j (x i) - Pi.single i (x j)

set_option maxHeartbeats 400000 in
-- This Pi-space sup-norm estimate needs extra elaboration time after the full analysis imports.
/-- Elaborating the Pi-space sup-norm triangle estimate needs a larger local
heartbeat budget after the project-wide analysis imports. -/
theorem coordinateRotationVector_norm_le_two_mul {n : ℕ}
    (i j : Fin n) (x : Fin n → ℝ) :
    ‖coordinateRotationVector i j x‖ ≤ 2 * ‖x‖ := by
  have hsingle (k : Fin n) (r : ℝ) :
      ‖(Pi.single k r : Fin n → ℝ)‖ = |r| := by
    simpa only [Real.norm_eq_abs] using
      (Pi.norm_single (G := fun _ : Fin n ↦ ℝ) (i := k) r)
  unfold coordinateRotationVector
  calc
    ‖(Pi.single j (x i) : Fin n → ℝ) - Pi.single i (x j)‖ ≤
        ‖(Pi.single j (x i) : Fin n → ℝ)‖ +
          ‖(Pi.single i (x j) : Fin n → ℝ)‖ := norm_sub_le _ _
    _ = |x i| + |x j| := by rw [hsingle, hsingle]
    _ ≤ ‖x‖ + ‖x‖ := by
      exact add_le_add
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
    _ = 2 * ‖x‖ := by ring

/-- The coordinate-rotation vector field as a continuous linear map. -/
def coordinateRotationCLM {n : ℕ} (i j : Fin n) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ((ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) j).comp
      (ContinuousLinearMap.proj i)) -
    ((ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.proj j))

@[simp] theorem coordinateRotationCLM_apply {n : ℕ} (i j : Fin n)
    (x : Fin n → ℝ) :
    coordinateRotationCLM i j x = coordinateRotationVector i j x := by
  rfl

/-- Applying two coordinate-rotation vector fields to a smooth ambient
function.  The second summand is the derivative of the inner vector field. -/
def rotationHessianValue {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i j a b : Fin n) (x : Fin n → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 f x
      ![coordinateRotationVector i j x, coordinateRotationVector a b x] +
    fderiv ℝ f x
      (coordinateRotationVector a b (coordinateRotationVector i j x))

/-- Mixed differentiation of a fixed directional derivative is evaluation of
the second iterated Fréchet derivative in the ordered pair of directions. -/
theorem fderiv_directionalFDeriv_mixed_eq_iteratedFDeriv_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v =
      iteratedFDeriv ℝ 2 f x ![v, w] := by
  have hfirst : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hf.differentiable_iteratedFDeriv (by norm_num)).differentiableAt
  rw [show (fun y ↦ fderiv ℝ f y w) =
      (fun y ↦ iteratedFDeriv ℝ 1 f y (fun _ ↦ w)) by
        funext y
        simp [iteratedFDeriv_one_apply]]
  rw [fderiv_continuousMultilinear_apply_const hfirst (fun _ : Fin 1 ↦ w)]
  calc
    ((fderiv ℝ (iteratedFDeriv ℝ 1 f) x).flipMultilinear
        (fun _ ↦ w)) v =
        iteratedFDeriv ℝ 2 f x (fun q ↦ if q = 0 then v else w) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    _ = iteratedFDeriv ℝ 2 f x ![v, w] := by
      apply congrArg (iteratedFDeriv ℝ 2 f x)
      funext q
      fin_cases q <;> rfl

/-- The derivative of a variable directional derivative along a second
coordinate-rotation field is exactly `rotationHessianValue`. -/
theorem fderiv_coordinateRotationValue_eq_rotationHessianValue
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j a b : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (coordinateRotationVector a b y)) x
        (coordinateRotationVector i j x) =
      rotationHessianValue f i j a b x := by
  have hcGlobal : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp hf).2.2
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hcGlobal.differentiable (by norm_num)).differentiableAt
  have hu : DifferentiableAt ℝ
      (fun y ↦ coordinateRotationVector a b y) x := by
    simpa only [← coordinateRotationCLM_apply] using
      (coordinateRotationCLM a b).differentiableAt
  rw [fderiv_clm_apply hc hu]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  have huDeriv :
      fderiv ℝ (fun y ↦ coordinateRotationVector a b y) x =
        coordinateRotationCLM a b := by
    rw [show (fun y ↦ coordinateRotationVector a b y) =
      (coordinateRotationCLM a b : (Fin n → ℝ) → (Fin n → ℝ)) by
        funext y
        exact (coordinateRotationCLM_apply a b y).symm]
    exact ContinuousLinearMap.fderiv (coordinateRotationCLM a b)
  rw [huDeriv, coordinateRotationCLM_apply]
  have hfixed :
      (fderiv ℝ (fderiv ℝ f) x) (coordinateRotationVector i j x)
          (coordinateRotationVector a b x) =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (coordinateRotationVector a b x)) x
          (coordinateRotationVector i j x) := by
    rw [fderiv_clm_apply hc (differentiableAt_const
      (c := coordinateRotationVector a b x))]
    simp
  rw [hfixed, fderiv_directionalFDeriv_mixed_eq_iteratedFDeriv_two hf]
  unfold rotationHessianValue
  ring

/-- Rotation Hessians of C2 functions are continuous. -/
theorem continuous_rotationHessianValue
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j a b : Fin n) :
    Continuous (rotationHessianValue f i j a b) := by
  let g : (Fin n → ℝ) → ℝ := fun y ↦
    fderiv ℝ f y (coordinateRotationVector a b y)
  have hvab : ContDiff ℝ 1 (fun y ↦ coordinateRotationVector a b y) := by
    simpa only [← coordinateRotationCLM_apply] using
      (coordinateRotationCLM a b).contDiff
  have hvij : Continuous (fun y ↦ coordinateRotationVector i j y) := by
    simpa only [← coordinateRotationCLM_apply] using
      (coordinateRotationCLM i j).continuous
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hg : ContDiff ℝ 1 g := hdf.clm_apply hvab
  have hright : Continuous (fun x ↦
      fderiv ℝ g x (coordinateRotationVector i j x)) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply hvij
  apply hright.congr
  intro x
  exact fderiv_coordinateRotationValue_eq_rotationHessianValue
    hf i j a b x

/-- For polynomial evaluation the analytic rotation Hessian is exactly the
ordered pair of algebraic rotation derivatives. -/
theorem rotationHessianValue_mvPolynomial_eval
    {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (i j a b : Fin n)
    (x : Fin n → ℝ) :
    rotationHessianValue (fun y ↦ MvPolynomial.eval y P) i j a b x =
      MvPolynomial.eval x (rotationDeriv i j (rotationDeriv a b P)) := by
  let f : (Fin n → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y P
  have hf : ContDiff ℝ 2 f := mvPolynomial_eval_contDiff P 2
  have hfield : (fun y ↦ fderiv ℝ f y (coordinateRotationVector a b y)) =
      (fun y ↦ MvPolynomial.eval y (rotationDeriv a b P)) := by
    funext y
    rw [(hasFDerivAt_mvPolynomial_eval P y).fderiv,
      mvPolynomialEvalFDeriv_eq_directionalDeriv]
    exact directionalDeriv_coordinateRotation P y a b
  calc
    rotationHessianValue f i j a b x =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (coordinateRotationVector a b y)) x
          (coordinateRotationVector i j x) :=
      (fderiv_coordinateRotationValue_eq_rotationHessianValue hf i j a b x).symm
    _ = fderiv ℝ (fun y ↦ MvPolynomial.eval y (rotationDeriv a b P)) x
          (coordinateRotationVector i j x) := by rw [hfield]
    _ = directionalDeriv (rotationDeriv a b P) x
          (coordinateRotationVector i j x) := by
      rw [(hasFDerivAt_mvPolynomial_eval (rotationDeriv a b P) x).fderiv]
      exact mvPolynomialEvalFDeriv_eq_directionalDeriv _ _ _
    _ = MvPolynomial.eval x (rotationDeriv i j (rotationDeriv a b P)) :=
      directionalDeriv_coordinateRotation (rotationDeriv a b P) x i j

/-- The scaled first-jet estimate loses no inverse power because every
retained radius is at most one. -/
theorem finiteRetainedRootRegularity_fderiv_norm_le_jetBound
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    {atoms : FiniteRetainedRootData n C k F}
    (regular : FiniteRetainedRootRegularity atoms) (nu : Fin atoms.N)
    (x : Fin n → ℝ) :
    ‖fderiv ℝ (atoms.root nu) x‖ ≤ regular.jetBound := by
  have hr : 0 < atoms.radius nu := atoms.radius_pos nu
  have hscaled := regular.scaled_jet nu 1 (by omega) x
  rw [norm_iteratedFDeriv_one, pow_one] at hscaled
  have hcancel :
      ‖fderiv ℝ (atoms.root nu) x‖ ≤
        regular.jetBound * atoms.radius nu := by
    apply le_of_mul_le_mul_right _ hr
    calc
      ‖fderiv ℝ (atoms.root nu) x‖ * atoms.radius nu ≤
          regular.jetBound * atoms.radius nu ^ 2 := hscaled
      _ = (regular.jetBound * atoms.radius nu) * atoms.radius nu := by ring
  exact hcancel.trans
    (mul_le_of_le_one_right regular.jetBound_nonneg (atoms.radius_upper nu))

/-- The second scaled jet is uniformly bounded by the declared jet constant. -/
theorem finiteRetainedRootRegularity_iteratedFDeriv_two_norm_le_jetBound
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    {atoms : FiniteRetainedRootData n C k F}
    (regular : FiniteRetainedRootRegularity atoms) (nu : Fin atoms.N)
    (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ 2 (atoms.root nu) x‖ ≤ regular.jetBound := by
  have hrsq : 0 < atoms.radius nu ^ 2 := sq_pos_of_pos (atoms.radius_pos nu)
  apply le_of_mul_le_mul_right _ hrsq
  exact regular.scaled_jet nu 2 (by omega) x

/-- A retained atom has uniformly bounded rotation Hessian on the unit
ball.  The constant comes from two rotation-vector norms and the derivative
of the inner rotation field. -/
theorem finiteRetainedRootRegularity_abs_rotationHessianValue_le_eight
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    {atoms : FiniteRetainedRootData n C k F}
    (regular : FiniteRetainedRootRegularity atoms) (nu : Fin atoms.N)
    (i j a b : Fin n) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) :
    |rotationHessianValue (atoms.root nu) i j a b x| ≤
      8 * regular.jetBound := by
  let vij := coordinateRotationVector i j x
  let vab := coordinateRotationVector a b x
  let corr := coordinateRotationVector a b vij
  have hvij : ‖vij‖ ≤ 2 := by
    exact (coordinateRotationVector_norm_le_two_mul i j x).trans (by nlinarith)
  have hvab : ‖vab‖ ≤ 2 := by
    exact (coordinateRotationVector_norm_le_two_mul a b x).trans (by nlinarith)
  have hcorr : ‖corr‖ ≤ 4 := by
    exact (coordinateRotationVector_norm_le_two_mul a b vij).trans (by nlinarith)
  have htwoNorm := finiteRetainedRootRegularity_iteratedFDeriv_two_norm_le_jetBound regular nu x
  have honeNorm := finiteRetainedRootRegularity_fderiv_norm_le_jetBound regular nu x
  have htwoApply :
      ‖iteratedFDeriv ℝ 2 (atoms.root nu) x ![vij, vab]‖ ≤
        4 * regular.jetBound := by
    calc
      ‖iteratedFDeriv ℝ 2 (atoms.root nu) x ![vij, vab]‖ ≤
          ‖iteratedFDeriv ℝ 2 (atoms.root nu) x‖ *
            ∏ q, ‖![vij, vab] q‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 (atoms.root nu) x‖ * (‖vij‖ * ‖vab‖) := by
        simp [Fin.prod_univ_succ]
      _ ≤ regular.jetBound * (2 * 2) := by gcongr; exact regular.jetBound_nonneg
      _ = 4 * regular.jetBound := by ring
  have honeApply :
      ‖fderiv ℝ (atoms.root nu) x corr‖ ≤ 4 * regular.jetBound := by
    calc
      ‖fderiv ℝ (atoms.root nu) x corr‖ ≤
          ‖fderiv ℝ (atoms.root nu) x‖ * ‖corr‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ regular.jetBound * 4 := by gcongr; exact regular.jetBound_nonneg
      _ = 4 * regular.jetBound := by ring
  rw [← Real.norm_eq_abs]
  change ‖iteratedFDeriv ℝ 2 (atoms.root nu) x ![vij, vab] +
    fderiv ℝ (atoms.root nu) x corr‖ ≤ 8 * regular.jetBound
  calc
    _ ≤ ‖iteratedFDeriv ℝ 2 (atoms.root nu) x ![vij, vab]‖ +
        ‖fderiv ℝ (atoms.root nu) x corr‖ := norm_add_le _ _
    _ ≤ 4 * regular.jetBound + 4 * regular.jetBound := add_le_add htwoApply honeApply
    _ = 8 * regular.jetBound := by ring

/-- A tangent derivative vanishes strictly outside a spherical support cap. -/
theorem tangent_fderiv_eq_zero_of_sphere_support_unit
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (center : sphereSet n) (r : ℝ)
    (hsupp : ∀ y (hy : y ∈ sphereSet n), f y ≠ 0 →
      (⟨y, hy⟩ : sphereSet n) ∈ sphereChordalCap center r)
    (x u : Fin n → ℝ)
    (hx : ∑ q, x q ^ 2 = 1) (hu : ∑ q, u q ^ 2 = 1)
    (horth : ∑ q, u q * x q = 0)
    (hout : ¬ sphereChordalSq x center.1 ≤ r ^ 2) :
    fderiv ℝ f x u = 0 := by
  let gamma : ℝ → (Fin n → ℝ) := fun t q ↦
    t * u q + Real.sqrt (1 - t ^ 2) * x q
  have hgamma : HasDerivAt gamma u 0 := by
    simpa [gamma] using hasDerivAt_greatCirclePath_zero x u
  have hgamma0 : gamma 0 = x := by
    funext q
    simp [gamma]
  have hchord : Continuous (fun t ↦ sphereChordalSq (gamma t) center.1) := by
    unfold sphereChordalSq gamma
    fun_prop
  have hfar0 : r ^ 2 < sphereChordalSq (gamma 0) center.1 := by
    rw [hgamma0]
    exact lt_of_not_ge hout
  have hfar : ∀ᶠ t in nhds 0,
      r ^ 2 < sphereChordalSq (gamma t) center.1 :=
    (isOpen_lt continuous_const hchord).mem_nhds hfar0
  have hsmall : ∀ᶠ t in nhds 0, t ∈ Set.Ioo (-1 : ℝ) 1 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hzero : (fun t ↦ f (gamma t)) =ᶠ[nhds 0] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hfar, hsmall] with t htfar ht
    have hmem : gamma t ∈ sphereSet n :=
      sphereGreatCirclePoint_mem u x hu hx horth t ht.1.le ht.2.le
    by_contra hne
    exact (not_le_of_gt htfar) (hsupp (gamma t) hmem hne)
  have hcomp : HasDerivAt (fun t ↦ f (gamma t)) (fderiv ℝ f x u) 0 := by
    have hfo : HasFDerivAt f (fderiv ℝ f x) (gamma 0) := by
      simpa [hgamma0] using (hf x).hasFDerivAt
    exact hfo.comp_hasDerivAt 0 hgamma
  calc
    fderiv ℝ f x u = deriv (fun t ↦ f (gamma t)) 0 := hcomp.deriv.symm
    _ = deriv (fun _ ↦ (0 : ℝ)) 0 := hzero.deriv_eq
    _ = 0 := deriv_const 0 0

/-- The preceding support lemma for an arbitrary tangent vector. -/
theorem tangent_fderiv_eq_zero_of_sphere_support
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (center : sphereSet n) (r : ℝ)
    (hsupp : ∀ y (hy : y ∈ sphereSet n), f y ≠ 0 →
      (⟨y, hy⟩ : sphereSet n) ∈ sphereChordalCap center r)
    (x v : Fin n → ℝ)
    (hx : ∑ q, x q ^ 2 = 1)
    (horth : ∑ q, v q * x q = 0)
    (hout : ¬ sphereChordalSq x center.1 ≤ r ^ 2) :
    fderiv ℝ f x v = 0 := by
  let q : ℝ := ∑ p, v p ^ 2
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun p _ ↦ sq_nonneg (v p)
  by_cases hq : q = 0
  · have hv : v = 0 := by
      funext p
      have hp : v p ^ 2 ≤ q :=
        Finset.single_le_sum (fun l _ ↦ sq_nonneg (v l)) (Finset.mem_univ p)
      rw [hq] at hp
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (v p)]
    rw [hv]
    simp
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    let c : ℝ := Real.sqrt q
    let u : Fin n → ℝ := c⁻¹ • v
    have hcpos : 0 < c := Real.sqrt_pos.2 hqpos
    have hcne : c ≠ 0 := hcpos.ne'
    have hcu : c • u = v := by
      ext p
      simp [u, hcne]
    have hu : ∑ p, u p ^ 2 = 1 := by
      calc
        ∑ p, u p ^ 2 = c⁻¹ ^ 2 * q := by
          simp only [u, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _hp
          ring
        _ = 1 := by
          rw [show q = c ^ 2 by exact (Real.sq_sqrt hq0).symm]
          field_simp
    have huorth : ∑ p, u p * x p = 0 := by
      calc
        ∑ p, u p * x p = c⁻¹ * ∑ p, v p * x p := by
          simp only [u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _hp
          ring
        _ = 0 := by rw [horth, mul_zero]
    have hunit := tangent_fderiv_eq_zero_of_sphere_support_unit
      hf center r hsupp x u hx hu huorth hout
    rw [← hcu, map_smul, hunit, smul_zero]

/-- Coordinate-rotation vectors are tangent to every Euclidean sphere. -/
theorem coordinateRotationVector_orth {n : ℕ} (i j : Fin n)
    (x : Fin n → ℝ) :
    ∑ q, coordinateRotationVector i j x q * x q = 0 := by
  simp only [coordinateRotationVector, Pi.sub_apply, Pi.single_apply]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp
  ring

/-- A rotation Hessian inherits the spherical cap support of the original
function.  This is the tangent-support bridge needed for overlap counting. -/
theorem rotationHessianValue_eq_zero_of_sphere_support
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (center : sphereSet n) (r : ℝ)
    (hsupp : ∀ y (hy : y ∈ sphereSet n), f y ≠ 0 →
      (⟨y, hy⟩ : sphereSet n) ∈ sphereChordalCap center r)
    (i j a b : Fin n) (x : Fin n → ℝ)
    (hx : x ∈ sphereSet n)
    (hout : ¬ sphereChordalSq x center.1 ≤ r ^ 2) :
    rotationHessianValue f i j a b x = 0 := by
  let g : (Fin n → ℝ) → ℝ := fun y ↦
    fderiv ℝ f y (coordinateRotationVector a b y)
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdv : Differentiable ℝ (fun y ↦ coordinateRotationVector a b y) := by
    simpa only [← coordinateRotationCLM_apply] using
      (coordinateRotationCLM a b).differentiable
  have hg : Differentiable ℝ g := hdf.clm_apply hdv
  have hgsupp : ∀ y (hy : y ∈ sphereSet n), g y ≠ 0 →
      (⟨y, hy⟩ : sphereSet n) ∈ sphereChordalCap center r := by
    intro y hy hgne
    by_contra hnot
    apply hgne
    apply tangent_fderiv_eq_zero_of_sphere_support
      (hf.differentiable (by norm_num)) center r hsupp y
      (coordinateRotationVector a b y) (by
        simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
          Set.mem_setOf_eq] using hy)
      (coordinateRotationVector_orth a b y)
    simpa only [sphereChordalCap, Set.mem_setOf_eq] using hnot
  rw [← fderiv_coordinateRotationValue_eq_rotationHessianValue hf]
  exact tangent_fderiv_eq_zero_of_sphere_support hg center r hgsupp x
    (coordinateRotationVector i j x) (by
      simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
        Set.mem_setOf_eq] using hx)
    (coordinateRotationVector_orth i j x) hout

/-- The overlap budget gives a root-count-free square bound for the rotation
Hessians of all atoms whose supporting caps contain the evaluation point. -/
theorem FiniteControlledRootData.sum_rotationHessianValue_sq_le
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) (i j a b : Fin n)
    (x : sphereSet n) :
    ∑ nu ∈ Finset.univ.filter (fun nu ↦
        sphereChordalSq x.1 (data.atoms.center nu).1 ≤
          data.atoms.radius nu ^ 2),
      rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 ≤
        16 * C := by
  let s : Finset (Fin data.atoms.N) := Finset.univ.filter (fun nu ↦
    sphereChordalSq x.1 (data.atoms.center nu).1 ≤
      data.atoms.radius nu ^ 2)
  have heach (nu : Fin data.atoms.N) :
      rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 ≤
        64 * data.regular.jetBound ^ 2 := by
    have habs := finiteRetainedRootRegularity_abs_rotationHessianValue_le_eight
      data.regular nu i j a b x.1 (norm_coe_sphereSet_le_one x)
    calc
      rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 =
          |rotationHessianValue (data.atoms.root nu) i j a b x.1| ^ 2 := by
        rw [sq_abs]
      _ ≤ (8 * data.regular.jetBound) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 64 * data.regular.jetBound ^ 2 := by ring
  have hcard : (s.card : ℝ) ≤ data.atoms.overlapBound := by
    exact_mod_cast data.atoms.cap_overlap_card x.1 x.2
  change ∑ nu ∈ s,
      rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 ≤ 16 * C
  calc
    _ ≤ ∑ _nu ∈ s, 64 * data.regular.jetBound ^ 2 := by
      exact Finset.sum_le_sum fun nu _hnu ↦ heach nu
    _ = (s.card : ℝ) * (64 * data.regular.jetBound ^ 2) := by
      simp
    _ ≤ (data.atoms.overlapBound : ℝ) *
        (64 * data.regular.jetBound ^ 2) := by
      exact mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = 64 * ((data.atoms.overlapBound : ℝ) *
        data.regular.jetBound ^ 2) := by ring
    _ ≤ 64 * (C / 4) := by
      exact mul_le_mul_of_nonneg_left data.overlap_jetBound_sq_le (by norm_num)
    _ = 16 * C := by ring

/-- The actual (unmasked) atom rotation Hessians satisfy the same root-count-free
square bound: tangential support makes every off-cap term vanish. -/
theorem FiniteControlledRootData.sum_all_rotationHessianValue_sq_le
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) (i j a b : Fin n)
    (x : sphereSet n) :
    ∑ nu, rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 ≤
      16 * C := by
  rw [show (∑ nu, rotationHessianValue
        (data.atoms.root nu) i j a b x.1 ^ 2) =
      ∑ nu ∈ Finset.univ.filter (fun nu ↦
        sphereChordalSq x.1 (data.atoms.center nu).1 ≤
          data.atoms.radius nu ^ 2),
        rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro nu _hnu
    by_cases hcap : sphereChordalSq x.1 (data.atoms.center nu).1 ≤
        data.atoms.radius nu ^ 2
    · simp [hcap]
    · have hz := rotationHessianValue_eq_zero_of_sphere_support
        ((data.regular.root_contDiff nu).of_le (by norm_num))
        (data.atoms.center nu) (data.atoms.radius nu)
        (data.atoms.supported nu) i j a b x.1 x.2 hcap
      simp [hcap, hz]]
  exact data.sum_rotationHessianValue_sq_le i j a b x

/-- Positivity of the normalized kernel transports the genuine all-root
Hessian square bound through the Boolean filter, still without a root-count
factor. -/
theorem FiniteControlledRootData.booleanFilteredRotationHessian_squareFunction_le
    {n : ℕ} (hn : 2 ≤ n) {C : ℝ} {k : ℕ}
    {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) (i j a b : Fin n)
    (x : sphereSet n) :
    ∑ nu, (booleanFilteredFunctionValue (n + 3) k data.atoms.base
      (fun y ↦ rotationHessianValue (data.atoms.root nu) i j a b y.1)
      x.1) ^ 2 ≤ 144 * C := by
  let hessian : Fin data.atoms.N → sphereSet n → ℝ := fun nu y ↦
    rotationHessianValue (data.atoms.root nu) i j a b y.1
  have hhessian : ∀ nu, Continuous (hessian nu) := by
    intro nu
    exact (continuous_rotationHessianValue
      ((data.regular.root_contDiff nu).of_le (by norm_num)) i j a b).comp
        continuous_subtype_val
  have hcoeff : ∀ nu, ZonalKernelCoeffIntegrable (n + 3) k (hessian nu) := by
    intro nu
    exact zonalKernelCoeffIntegrable_of_continuous (by omega) (n + 3) k
      (hessian nu) (hhessian nu) (zonalKernelCoeffContinuous (n + 3) k)
  have hC : 0 ≤ C := by
    have hleft : 0 ≤ (data.atoms.overlapBound : ℝ) *
        data.regular.jetBound ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    nlinarith [data.overlap_jetBound_sq_le]
  have hfiltered := booleanFilteredFunction_squareFunction_le_nine
    hn (n + 3) k data.atoms.base hessian hhessian hcoeff (16 * C)
      (mul_nonneg (by norm_num) hC)
      (fun y ↦ data.sum_all_rotationHessianValue_sq_le i j a b y) x
  simpa only [hessian] using hfiltered.trans_eq (by ring)

/-- A total-family formulation of the same estimate, with the Hessian set to
zero off the atom cap.  This is often the most convenient square-function
input while the tangential support lemma is kept separate. -/
def FiniteControlledRootData.capMaskedRotationHessian
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) (i j a b : Fin n)
    (nu : Fin data.atoms.N) (x : sphereSet n) : ℝ :=
  if sphereChordalSq x.1 (data.atoms.center nu).1 ≤
      data.atoms.radius nu ^ 2 then
    rotationHessianValue (data.atoms.root nu) i j a b x.1
  else 0

theorem FiniteControlledRootData.sum_capMaskedRotationHessian_sq_le
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F) (i j a b : Fin n)
    (x : sphereSet n) :
    ∑ nu, (data.capMaskedRotationHessian i j a b nu x) ^ 2 ≤ 16 * C := by
  rw [show (∑ nu, (data.capMaskedRotationHessian i j a b nu x) ^ 2) =
      ∑ nu ∈ Finset.univ.filter (fun nu ↦
        sphereChordalSq x.1 (data.atoms.center nu).1 ≤
          data.atoms.radius nu ^ 2),
        rotationHessianValue (data.atoms.root nu) i j a b x.1 ^ 2 by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro nu _hnu
    by_cases hcap : sphereChordalSq x.1 (data.atoms.center nu).1 ≤
        data.atoms.radius nu ^ 2 <;>
      simp [FiniteControlledRootData.capMaskedRotationHessian, hcap]]
  exact data.sum_rotationHessianValue_sq_le i j a b x

/-- The two algebraic circle rotations of a restricted controlled polynomial
are exactly its ambient analytic rotation Hessian at the scaled sphere point. -/
theorem FiniteControlledRootData.eval_two_circleRotationDeriv_eq_rotationHessianValue
    {n : ℕ} {C : ℝ} {k : ℕ} {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (nu : Fin data.atoms.N) (i j : Fin n) (z : CubeCircleVar n → ℝ) :
    MvPolynomial.eval z
        (circleRotationDeriv i (circleRotationDeriv j
          (data.productCirclePolynomial nu))) =
      rotationHessianValue
        (fun y ↦ MvPolynomial.eval y (data.filter.polynomial nu))
        (cubeSphereFirst n i) (cubeSphereSecond n i)
        (cubeSphereFirst n j) (cubeSphereSecond n j)
        (productCircleSpherePoint n z) := by
  rw [FiniteControlledRootData.productCirclePolynomial,
    circleRotationDeriv_two_productCircleSubstitution,
    eval_productCircleSubstitution]
  exact (rotationHessianValue_mvPolynomial_eval
    (data.filter.polynomial nu)
    (cubeSphereFirst n i) (cubeSphereSecond n i)
    (cubeSphereFirst n j) (cubeSphereSecond n j)
    (productCircleSpherePoint n z)).symm

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.FilterRotationEquivariance
section
/-
  Finite rotation equivariance of the normalized zonal and Boolean filters.

  A rotation is represented as a product of two axial reflections.  This
  derives the required covariance from the repository's existing reflection
  theorem, without a new change-of-variables or differentiation-under-the-
  integral argument.
-/



open MvPolynomial Finset Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The sphere rotation obtained by reflecting first through `b`, then
through `a`. -/
def sphereTwoReflectionRotation {n : ℕ}
    (a b : sphereSet n) (z : sphereSet n) : sphereSet n :=
  sphereAxialReflection a (sphereAxialReflection b z)

@[simp] theorem sphereTwoReflectionRotation_coe {n : ℕ}
    (a b z : sphereSet n) :
    (sphereTwoReflectionRotation a b z).1 =
      sphereForwardRotationCLM a b z.1 := by
  simp [sphereTwoReflectionRotation, sphereForwardRotationCLM,
    sphereAxialReflectionCoordinateCLM_apply]

/-- The normalized zonal operator is equivariant under every rotation written
as a product of two axial reflections. -/
theorem normalizedFunctionZonalKernelValue_sphereTwoReflectionRotation
    {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (v : sphereSet n → ℝ) (a b z : sphereSet n) :
    normalizedFunctionZonalKernelValue p k base v
        (sphereTwoReflectionRotation a b z).1 =
      normalizedFunctionZonalKernelValue p k base
        (fun y ↦ v (sphereTwoReflectionRotation a b y)) z.1 := by
  unfold sphereTwoReflectionRotation
  rw [normalizedFunctionZonalKernelValue_sphereAxialReflection
    p k base v a (sphereAxialReflection b z)]
  rw [normalizedFunctionZonalKernelValue_sphereAxialReflection
    p k base (fun y ↦ v (sphereAxialReflection a y)) b z]

/-- The Boolean filter `2K-K²` inherits the same finite rotation
equivariance. -/
theorem booleanFilteredFunctionValue_sphereTwoReflectionRotation
    {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (v : sphereSet n → ℝ) (a b z : sphereSet n) :
    booleanFilteredFunctionValue p k base v
        (sphereTwoReflectionRotation a b z).1 =
      booleanFilteredFunctionValue p k base
        (fun y ↦ v (sphereTwoReflectionRotation a b y)) z.1 := by
  unfold booleanFilteredFunctionValue
  rw [normalizedFunctionZonalKernelValue_sphereTwoReflectionRotation
    p k base v a b z]
  rw [normalizedFunctionZonalKernelValue_sphereTwoReflectionRotation
    p k base
      (fun y ↦ normalizedFunctionZonalKernelValue p k base v y.1) a b z]
  have hfun :
      (fun y ↦ normalizedFunctionZonalKernelValue p k base v
        (sphereTwoReflectionRotation a b y).1) =
      (fun y ↦ normalizedFunctionZonalKernelValue p k base
        (fun z ↦ v (sphereTwoReflectionRotation a b z)) y.1) := by
    funext y
    exact normalizedFunctionZonalKernelValue_sphereTwoReflectionRotation
      p k base v a b y
  rw [hfun]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.CoordinateRotationFlow
section
/-
  Coordinate-plane rotations as products of two axial reflections.

  This supplies an exact one-parameter flow for differentiating the finite
  rotation equivariance of the normalized Boolean filter.  The orientation
  agrees with `coordinateRotationVector i j x = x_i e_j - x_j e_i`.
-/



open MvPolynomial Finset Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- The `i`-th coordinate unit vector, regarded as a sphere point. -/
def coordinateAxis {n : ℕ} (i : Fin n) : sphereSet n :=
  ⟨Pi.single i 1, by
    simp [sphereSet, sphereQuadratic, Pi.single_apply]⟩

@[simp] theorem coordinateAxis_apply {n : ℕ} (i q : Fin n) :
    (coordinateAxis i).1 q = if q = i then 1 else 0 := by
  simp only [coordinateAxis, Pi.single_apply]

/-- The unit axis making angle `t / 2` with the `i`-axis in the oriented
`(i,j)` coordinate plane. -/
def coordinateHalfAngleAxis {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (t : ℝ) : sphereSet n :=
  ⟨fun q ↦ if q = i then Real.cos (t / 2)
      else if q = j then Real.sin (t / 2) else 0, by
    simp only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_setOf_eq]
    calc
      (∑ q : Fin n,
          (if q = i then Real.cos (t / 2)
            else if q = j then Real.sin (t / 2) else 0) ^ 2) =
          ∑ q : Fin n,
            ((if q = i then Real.cos (t / 2) ^ 2 else 0) +
              if q = j then Real.sin (t / 2) ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro q _hq
        by_cases hqi : q = i
        · subst q
          simp [hij]
        · by_cases hqj : q = j <;> simp [hqi, hqj, hij.symm]
      _ = Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 := by
        rw [Finset.sum_add_distrib]
        simp
      _ = 1 := Real.cos_sq_add_sin_sq (t / 2)⟩

@[simp] theorem coordinateHalfAngleAxis_apply {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (q : Fin n) :
    (coordinateHalfAngleAxis i j hij t).1 q =
      if q = i then Real.cos (t / 2)
      else if q = j then Real.sin (t / 2) else 0 := rfl

/-- The oriented rotation through angle `t` in the `(i,j)` plane, represented
as the product of the half-angle axial reflection and the `i`-axis
reflection. -/
def coordinateRotationFlow {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (t : ℝ) (x : sphereSet n) : sphereSet n :=
  sphereTwoReflectionRotation
    (coordinateHalfAngleAxis i j hij t) (coordinateAxis i) x

theorem coordinateRotationFlow_eq_sphereTwoReflectionRotation {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (x : sphereSet n) :
    coordinateRotationFlow i j hij t x =
      sphereTwoReflectionRotation
        (coordinateHalfAngleAxis i j hij t) (coordinateAxis i) x := rfl

/-- Coordinate formula for the rotation flow. -/
@[simp] theorem coordinateRotationFlow_apply {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (x : sphereSet n)
    (q : Fin n) :
    (coordinateRotationFlow i j hij t x).1 q =
      if q = i then Real.cos t * x.1 i - Real.sin t * x.1 j
      else if q = j then Real.sin t * x.1 i + Real.cos t * x.1 j
      else x.1 q := by
  classical
  let c : ℝ := Real.cos (t / 2)
  let s : ℝ := Real.sin (t / 2)
  have hfirst (r : Fin n) :
      (sphereAxialReflection (coordinateAxis i) x).1 r =
        if r = i then x.1 i else -x.1 r := by
    change sphereAxialReflectionRaw (coordinateAxis i).1 x.1 r = _
    unfold sphereAxialReflectionRaw
    have hdot : (∑ a, x.1 a * (coordinateAxis i).1 a) = x.1 i := by
      simp [coordinateAxis, Pi.single_apply]
    rw [hdot]
    by_cases hri : r = i
    · subst r
      simp [coordinateAxis]
      ring
    · simp [coordinateAxis, hri]
  have hdot :
      (∑ r, (sphereAxialReflection (coordinateAxis i) x).1 r *
        (coordinateHalfAngleAxis i j hij t).1 r) =
        x.1 i * c - x.1 j * s := by
    simp_rw [hfirst, coordinateHalfAngleAxis_apply]
    calc
      (∑ r : Fin n,
          (if r = i then x.1 i else -x.1 r) *
            (if r = i then Real.cos (t / 2)
              else if r = j then Real.sin (t / 2) else 0)) =
          (∑ r : Fin n, if r = i then x.1 i * Real.cos (t / 2) else 0) +
            ∑ r : Fin n, if r = j then -x.1 j * Real.sin (t / 2) else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _hr
        by_cases hri : r = i
        · subst r
          simp [hij]
        · by_cases hrj : r = j
          · subst r
            simp [hij.symm]
          · simp [hri, hrj]
      _ = x.1 i * c - x.1 j * s := by
        simp [c, s]
        ring
  change 2 * (∑ r,
      (sphereAxialReflection (coordinateAxis i) x).1 r *
        (coordinateHalfAngleAxis i j hij t).1 r) *
      (coordinateHalfAngleAxis i j hij t).1 q -
        (sphereAxialReflection (coordinateAxis i) x).1 q = _
  rw [hdot, hfirst, coordinateHalfAngleAxis_apply]
  dsimp only [c, s]
  have ht : t = 2 * (t / 2) := by ring
  have hcos : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    calc
      Real.cos t = Real.cos (2 * (t / 2)) := congrArg Real.cos ht
      _ = _ := Real.cos_two_mul' (t / 2)
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    calc
      Real.sin t = Real.sin (2 * (t / 2)) := congrArg Real.sin ht
      _ = _ := Real.sin_two_mul (t / 2)
  by_cases hqi : q = i
  · subst q
    simp only [if_pos]
    rw [hcos, hsin]
    have hunit := Real.sin_sq_add_cos_sq (t / 2)
    linear_combination (x.1 i) * hunit
  · by_cases hqj : q = j
    · subst q
      simp only [if_neg hij.symm, if_pos]
      rw [hcos, hsin]
      have hunit := Real.sin_sq_add_cos_sq (t / 2)
      linear_combination -(x.1 j) * hunit
    · simp [hqi, hqj]

@[simp] theorem coordinateRotationFlow_zero {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    coordinateRotationFlow i j hij 0 x = x := by
  apply Subtype.ext
  funext q
  have hji : j ≠ i := hij.symm
  by_cases hqi : q = i
  · simp [coordinateRotationFlow_apply, hqi]
  · by_cases hqj : q = j <;> simp [coordinateRotationFlow_apply, hqi, hqj, hji]

/-- The coordinate rotation is an additive one-parameter flow. -/
theorem coordinateRotationFlow_add {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (s t : ℝ) (x : sphereSet n) :
    coordinateRotationFlow i j hij (s + t) x =
      coordinateRotationFlow i j hij s
        (coordinateRotationFlow i j hij t x) := by
  apply Subtype.ext
  funext q
  have hji : j ≠ i := hij.symm
  by_cases hqi : q = i
  · subst q
    simp [coordinateRotationFlow_apply, hji, Real.sin_add, Real.cos_add]
    ring
  · by_cases hqj : q = j
    · subst q
      simp [coordinateRotationFlow_apply, hji, Real.sin_add, Real.cos_add]
      ring
    · simp [coordinateRotationFlow_apply, hqi, hqj]

theorem coordinateRotationFlow_neg {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (x : sphereSet n) :
    coordinateRotationFlow i j hij (-t)
        (coordinateRotationFlow i j hij t x) = x := by
  rw [← coordinateRotationFlow_add]
  simp

/-- The velocity at zero is the coordinate-rotation vector field used by
`rotationHessianValue`. -/
theorem hasDerivAt_coordinateRotationFlow_zero {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    HasDerivAt (fun t ↦ (coordinateRotationFlow i j hij t x).1)
      (coordinateRotationVector i j x.1) 0 := by
  rw [hasDerivAt_pi]
  intro q
  by_cases hqi : q = i
  · subst q
    simp only [coordinateRotationFlow_apply, if_pos]
    convert! ((Real.hasDerivAt_cos 0).mul_const (x.1 i)).sub
      ((Real.hasDerivAt_sin 0).mul_const (x.1 j)) using 1
    all_goals simp [coordinateRotationVector, hij]
  · by_cases hqj : q = j
    · subst q
      simp only [coordinateRotationFlow_apply, if_neg hij.symm, if_pos]
      convert! ((Real.hasDerivAt_sin 0).mul_const (x.1 i)).add
        ((Real.hasDerivAt_cos 0).mul_const (x.1 j)) using 1
      all_goals simp [coordinateRotationVector, hij]
    · simp only [coordinateRotationFlow_apply, if_neg hqi, if_neg hqj]
      convert hasDerivAt_const (x := (0 : ℝ)) (x.1 q) using 1
      simp [coordinateRotationVector, hqi, hqj]

/-- The velocity formula at an arbitrary time. -/
theorem hasDerivAt_coordinateRotationFlow {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ (coordinateRotationFlow i j hij t x).1)
      (coordinateRotationVector i j
        (coordinateRotationFlow i j hij t₀ x).1) t₀ := by
  rw [hasDerivAt_pi]
  intro q
  by_cases hqi : q = i
  · subst q
    simp only [coordinateRotationFlow_apply, if_pos]
    convert! ((Real.hasDerivAt_cos t₀).mul_const (x.1 i)).sub
      ((Real.hasDerivAt_sin t₀).mul_const (x.1 j)) using 1
    all_goals
      simp [coordinateRotationVector, hij, hij.symm]
      ring
  · by_cases hqj : q = j
    · subst q
      simp only [coordinateRotationFlow_apply, if_neg hij.symm, if_pos]
      convert! ((Real.hasDerivAt_sin t₀).mul_const (x.1 i)).add
        ((Real.hasDerivAt_cos t₀).mul_const (x.1 j)) using 1
      all_goals
        simp [coordinateRotationVector, hij.symm]
        ring
    · simp only [coordinateRotationFlow_apply, if_neg hqi, if_neg hqj]
      convert hasDerivAt_const (x := t₀) (x.1 q) using 1
      simp [coordinateRotationVector, hqi, hqj]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.FilteredRootHessianCommutation
section
/-
  Exact infinitesimal rotation commutation for the normalized Boolean filter.

  The proof differentiates the already established finite rotation
  equivariance.  Differentiation under the normalized kernel integral is
  justified by compactness of the sphere and the continuous first derivative
  of the source function.
-/



open MvPolynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- First derivative along the coordinate-rotation vector field. -/
def coordinateRotationValue {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (coordinateRotationVector i j x)

/-- A continuously differentiable function has a continuous coordinate
rotation derivative. -/
theorem continuous_coordinateRotationValue {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i j : Fin n) :
    Continuous (coordinateRotationValue f i j) := by
  unfold coordinateRotationValue
  exact (hf.continuous_fderiv (by norm_num)).clm_apply
    (by
      simpa only [← coordinateRotationCLM_apply] using!
        (coordinateRotationCLM i j).continuous)

/-- At a fixed angle, the coordinate rotation is continuous in its sphere
argument. -/
theorem continuous_coordinateRotationFlow_right {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    Continuous (coordinateRotationFlow i j hij t) := by
  rw [continuous_induced_rng]
  change Continuous (fun x ↦ (coordinateRotationFlow i j hij t x).1)
  convert (sphereForwardRotationCLM
      (coordinateHalfAngleAxis i j hij t) (coordinateAxis i)).continuous.comp
        continuous_subtype_val using 1
  funext x
  exact sphereTwoReflectionRotation_coe
    (coordinateHalfAngleAxis i j hij t) (coordinateAxis i) x

/-- Chain rule along the coordinate-rotation flow. -/
theorem hasDerivAt_comp_coordinateRotationFlow {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) (t : ℝ) :
    HasDerivAt (fun s ↦ f (coordinateRotationFlow i j hij s x).1)
      (coordinateRotationValue f i j
        (coordinateRotationFlow i j hij t x).1) t := by
  unfold coordinateRotationValue
  simpa only [Function.comp_apply] using!
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coordinateRotationFlow i j hij x t))

/-- Differentiation under one fixed normalized-kernel row along a coordinate
rotation.  Compactness supplies a uniform integrable majorant. -/
theorem hasDerivAt_integralSection_sourceRotation {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base x : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i j : Fin n) (hij : i ≠ j) :
    HasDerivAt
      (fun t ↦ ∫ y : sphereSet n,
        normalizedZonalKernelSection p k base x y *
          f (coordinateRotationFlow i j hij t y).1
        ∂normalizedSphereMeasure n)
      (∫ y : sphereSet n,
        normalizedZonalKernelSection p k base x y *
          coordinateRotationValue f i j y.1
        ∂normalizedSphereMeasure n) 0 := by
  letI : CompactSpace (sphereSet n) :=
    isCompact_iff_compactSpace.mp sphereSet_compact
  letI : IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n (by omega)
  let row : sphereSet n → ℝ := fun y ↦
    normalizedZonalKernelSection p k base x y
  let v : sphereSet n → ℝ := fun y ↦ coordinateRotationValue f i j y.1
  have hrow : Continuous row :=
    continuous_normalizedZonalKernelSection_right p k base x
  have hv : Continuous v :=
    (continuous_coordinateRotationValue hf i j).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  let F : ℝ → sphereSet n → ℝ := fun t y ↦
    row y * f (coordinateRotationFlow i j hij t y).1
  let F' : ℝ → sphereSet n → ℝ := fun t y ↦
    row y * v (coordinateRotationFlow i j hij t y)
  let bound : sphereSet n → ℝ := fun y ↦ ‖row y‖ * M
  have hFcont (t : ℝ) : Continuous (F t) := by
    exact hrow.mul (hf.continuous.comp
      (continuous_subtype_val.comp
        (continuous_coordinateRotationFlow_right i j hij t)))
  have hF'cont (t : ℝ) : Continuous (F' t) := by
    exact hrow.mul (hv.comp (continuous_coordinateRotationFlow_right i j hij t))
  have hboundcont : Continuous bound := hrow.norm.mul continuous_const
  have continuous_integrable {g : sphereSet n → ℝ} (hg : Continuous g) :
      Integrable g (normalizedSphereMeasure n) :=
    hg.integrable_of_hasCompactSupport
      ((isCompact_univ : IsCompact (Set.univ : Set (sphereSet n))).of_isClosed_subset
        (isClosed_tsupport g) (Set.subset_univ _))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := normalizedSphereMeasure n) (F := F) (F' := F') (bound := bound)
    (s := Set.univ) (x₀ := (0 : ℝ)) univ_mem
    (Filter.Eventually.of_forall fun t ↦ (hFcont t).aestronglyMeasurable)
    (continuous_integrable (hFcont 0))
    ((hF'cont 0).aestronglyMeasurable)
    (by
      filter_upwards [] with y
      intro t _ht
      dsimp only [F', bound]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hM (coordinateRotationFlow i j hij t y) (Set.mem_univ _))
        (norm_nonneg _))
    (continuous_integrable hboundcont)
    (by
      filter_upwards [] with y
      intro t _ht
      dsimp only [F, F']
      exact (hasDerivAt_comp_coordinateRotationFlow hf i j hij y t).const_mul
        (row y))
  simpa only [F, F', v, coordinateRotationFlow_zero] using hdiff.2

/-- The normalized zonal operator commutes infinitesimally with a coordinate
rotation of a continuously differentiable source. -/
theorem hasDerivAt_normalizedFunctionZonalKernelValue_rotation {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    HasDerivAt
      (fun t ↦ normalizedFunctionZonalKernelValue p k base
        (fun y ↦ f y.1) (coordinateRotationFlow i j hij t x).1)
      (normalizedFunctionZonalKernelValue p k base
        (fun y ↦ coordinateRotationValue f i j y.1) x.1) 0 := by
  have hint := hasDerivAt_integralSection_sourceRotation
    hn p k base x hf i j hij
  rw [← normalizedFunctionZonalKernelValue_eq_integral_section
    p k base x (fun y ↦ coordinateRotationValue f i j y.1)] at hint
  apply hint.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t ↦ by
    change normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1)
      (coordinateRotationFlow i j hij t x).1 =
        ∫ y : sphereSet n, normalizedZonalKernelSection p k base x y *
          f (coordinateRotationFlow i j hij t y).1 ∂normalizedSphereMeasure n
    rw [coordinateRotationFlow_eq_sphereTwoReflectionRotation,
      normalizedFunctionZonalKernelValue_sphereTwoReflectionRotation]
    exact normalizedFunctionZonalKernelValue_eq_integral_section p k base x
      (fun y ↦ f (coordinateRotationFlow i j hij t y).1)

/-- Evaluation of an ambient polynomial along the coordinate-rotation flow
has derivative given by the algebraic rotation derivation. -/
theorem hasDerivAt_eval_coordinateRotationFlow {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (i j : Fin n) (hij : i ≠ j)
    (x : sphereSet n) :
    HasDerivAt
      (fun t ↦ MvPolynomial.eval
        (coordinateRotationFlow i j hij t x).1 P)
      (MvPolynomial.eval x.1 (rotationDeriv i j P)) 0 := by
  have hchain := (hasFDerivAt_mvPolynomial_eval P
      (coordinateRotationFlow i j hij 0 x).1).comp_hasDerivAt 0
    (hasDerivAt_coordinateRotationFlow_zero i j hij x)
  convert! hchain using 1
  all_goals try rfl
  rw [mvPolynomialEvalFDeriv_eq_directionalDeriv]
  simpa only [coordinateRotationFlow_zero, coordinateRotationVector] using
    (directionalDeriv_coordinateRotation P x.1 i j).symm

/-- Pointwise polynomial form of exact first-order normalized-filter
commutation on the sphere. -/
theorem eval_rotationDeriv_normalizedFunctionZonalKernelPolynomial {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    MvPolynomial.eval x.1 (rotationDeriv i j
      (normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1))) =
      normalizedFunctionZonalKernelValue p k base
        (fun y ↦ coordinateRotationValue f i j y.1) x.1 := by
  let q := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  have hpoly := hasDerivAt_eval_coordinateRotationFlow q i j hij x
  have hvalue := hasDerivAt_normalizedFunctionZonalKernelValue_rotation
    hn p k base hf i j hij x
  have hpoly' := hvalue.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      exact eval_normalizedFunctionZonalKernelPolynomial p k base
        (fun y ↦ f y.1) hcoeff
        (coordinateRotationFlow i j hij t x).1)
  exact hpoly.unique hpoly'

/-- Coordinate rotation of polynomial evaluation agrees with the algebraic
rotation derivation. -/
theorem coordinateRotationValue_mvPolynomial_eval {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    coordinateRotationValue (fun y ↦ MvPolynomial.eval y P) i j x =
      MvPolynomial.eval x (rotationDeriv i j P) := by
  unfold coordinateRotationValue
  rw [(hasFDerivAt_mvPolynomial_eval P x).fderiv,
    mvPolynomialEvalFDeriv_eq_directionalDeriv]
  exact directionalDeriv_coordinateRotation P x i j

/-- The pointwise Boolean filter commutes infinitesimally with coordinate
rotation. -/
theorem hasDerivAt_booleanFilteredFunctionValue_rotation {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    HasDerivAt
      (fun t ↦ booleanFilteredFunctionValue p k base (fun y ↦ f y.1)
        (coordinateRotationFlow i j hij t x).1)
      (booleanFilteredFunctionValue p k base
        (fun y ↦ coordinateRotationValue f i j y.1) x.1) 0 := by
  let q := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
  let rot : sphereSet n → ℝ := fun y ↦ coordinateRotationValue f i j y.1
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  have hfirst := hasDerivAt_normalizedFunctionZonalKernelValue_rotation
    hn p k base hf i j hij x
  have hq : ContDiff ℝ 1 (fun z ↦ MvPolynomial.eval z q) :=
    mvPolynomial_eval_contDiff q 1
  have hsecond := hasDerivAt_normalizedFunctionZonalKernelValue_rotation
    hn p k base hq i j hij x
  have hsource :
      (fun y : sphereSet n ↦ coordinateRotationValue
        (fun z ↦ MvPolynomial.eval z q) i j y.1) =
      (fun y : sphereSet n ↦ normalizedFunctionZonalKernelValue p k base rot y.1) := by
    funext y
    rw [coordinateRotationValue_mvPolynomial_eval]
    exact eval_rotationDeriv_normalizedFunctionZonalKernelPolynomial
      hn p k base hf i j hij y
  rw [hsource] at hsecond
  have hsecond' : HasDerivAt
      (fun t ↦ normalizedFunctionZonalKernelValue p k base
        (fun y ↦ normalizedFunctionZonalKernelValue p k base
          (fun z ↦ f z.1) y.1)
        (coordinateRotationFlow i j hij t x).1)
      (normalizedFunctionZonalKernelValue p k base
        (fun y ↦ normalizedFunctionZonalKernelValue p k base rot y.1) x.1) 0 := by
    apply hsecond.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t ↦ by
      apply congrArg (fun w ↦ normalizedFunctionZonalKernelValue p k base w
        (coordinateRotationFlow i j hij t x).1)
      funext y
      exact (eval_normalizedFunctionZonalKernelPolynomial p k base
        (fun z ↦ f z.1) hcoeff y.1).symm
  simpa only [booleanFilteredFunctionValue, rot] using!
    (hfirst.add hfirst).sub hsecond'

/-- Exact Boolean-filter/rotation commutation in the stored polynomial
representation, evaluated at a sphere point. -/
theorem eval_rotationDeriv_booleanFilteredFunctionPolynomial {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    MvPolynomial.eval x.1 (rotationDeriv i j
      (booleanFilteredFunctionPolynomial p k base (fun y ↦ f y.1))) =
      booleanFilteredFunctionValue p k base
        (fun y ↦ coordinateRotationValue f i j y.1) x.1 := by
  let q := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
  let B := booleanFilteredFunctionPolynomial p k base (fun y ↦ f y.1)
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  have hqcont : Continuous (fun y : sphereSet n ↦ MvPolynomial.eval y.1 q) :=
    (mvPolynomial_eval_contDiff q 0).continuous.comp continuous_subtype_val
  have hqcoeff : ZonalKernelCoeffIntegrable p k
      (fun y : sphereSet n ↦ MvPolynomial.eval y.1 q) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hqcont
      (zonalKernelCoeffContinuous p k)
  have hpoly := hasDerivAt_eval_coordinateRotationFlow B i j hij x
  have hvalue := hasDerivAt_booleanFilteredFunctionValue_rotation
    hn p k base hf i j hij x
  have hpoly' := hvalue.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      exact eval_booleanFilteredFunctionPolynomial p k base
        (fun y ↦ f y.1) hcoeff hqcoeff
        (coordinateRotationFlow i j hij t x).1)
  exact hpoly.unique hpoly'

/-- Polynomial tangential derivatives agree at the sphere whenever the two
polynomials agree on the sphere. -/
theorem eval_rotationDeriv_eq_of_eq_on_sphere {n : ℕ}
    (P Q : MvPolynomial (Fin n) ℝ)
    (hPQ : ∀ z : sphereSet n,
      MvPolynomial.eval z.1 P = MvPolynomial.eval z.1 Q)
    (i j : Fin n) (hij : i ≠ j) (x : sphereSet n) :
    MvPolynomial.eval x.1 (rotationDeriv i j P) =
      MvPolynomial.eval x.1 (rotationDeriv i j Q) := by
  have hP := hasDerivAt_eval_coordinateRotationFlow P i j hij x
  have hQ := hasDerivAt_eval_coordinateRotationFlow Q i j hij x
  have hP' := hQ.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦
      hPQ (coordinateRotationFlow i j hij t x))
  exact hP.unique hP'

/-- Automatic evaluation theorem for a Boolean polynomial whose source is
continuously differentiable. -/
theorem eval_booleanFilteredFunctionPolynomial_of_contDiff {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (x : Fin n → ℝ) :
    MvPolynomial.eval x
        (booleanFilteredFunctionPolynomial p k base (fun y ↦ f y.1)) =
      booleanFilteredFunctionValue p k base (fun y ↦ f y.1) x := by
  let q := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  have hqcont : Continuous (fun y : sphereSet n ↦ MvPolynomial.eval y.1 q) :=
    (mvPolynomial_eval_contDiff q 0).continuous.comp continuous_subtype_val
  have hqcoeff : ZonalKernelCoeffIntegrable p k
      (fun y : sphereSet n ↦ MvPolynomial.eval y.1 q) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hqcont
      (zonalKernelCoeffContinuous p k)
  exact eval_booleanFilteredFunctionPolynomial p k base
    (fun y ↦ f y.1) hcoeff hqcoeff x

/-- The first coordinate-rotation derivative of a C2 function is C1. -/
theorem contDiff_coordinateRotationValue {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin n) :
    ContDiff ℝ 1 (coordinateRotationValue f a b) := by
  unfold coordinateRotationValue
  have hv : ContDiff ℝ 1 (fun y ↦ coordinateRotationVector a b y) := by
    simpa only [← coordinateRotationCLM_apply] using!
      (coordinateRotationCLM a b).contDiff
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply hv

/-- Iterating `coordinateRotationValue` gives the genuine rotation Hessian,
including the derivative of the inner rotation vector field. -/
theorem coordinateRotationValue_coordinateRotationValue {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j a b : Fin n) (x : Fin n → ℝ) :
    coordinateRotationValue (coordinateRotationValue f a b) i j x =
      rotationHessianValue f i j a b x := by
  exact fderiv_coordinateRotationValue_eq_rotationHessianValue
    hf i j a b x

/-- Exact mixed-rotation/Boolean-filter commutation on the sphere. -/
theorem eval_two_rotationDeriv_booleanFilteredFunctionPolynomial {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b)
    (x : sphereSet n) :
    MvPolynomial.eval x.1
        (rotationDeriv i j (rotationDeriv a b
          (booleanFilteredFunctionPolynomial p k base (fun y ↦ f y.1)))) =
      booleanFilteredFunctionValue p k base
        (fun y ↦ rotationHessianValue f i j a b y.1) x.1 := by
  let g : (Fin n → ℝ) → ℝ := coordinateRotationValue f a b
  let Bf := booleanFilteredFunctionPolynomial p k base (fun y ↦ f y.1)
  let Bg := booleanFilteredFunctionPolynomial p k base (fun y ↦ g y.1)
  have hg : ContDiff ℝ 1 g := contDiff_coordinateRotationValue hf a b
  have hsphere : ∀ z : sphereSet n,
      MvPolynomial.eval z.1 (rotationDeriv a b Bf) =
        MvPolynomial.eval z.1 Bg := by
    intro z
    calc
      MvPolynomial.eval z.1 (rotationDeriv a b Bf) =
          booleanFilteredFunctionValue p k base
            (fun y ↦ coordinateRotationValue f a b y.1) z.1 :=
        eval_rotationDeriv_booleanFilteredFunctionPolynomial
          hn p k base (hf.of_le (by norm_num)) a b hab z
      _ = booleanFilteredFunctionValue p k base (fun y ↦ g y.1) z.1 := rfl
      _ = MvPolynomial.eval z.1 Bg :=
        (eval_booleanFilteredFunctionPolynomial_of_contDiff
          hn p k base hg z.1).symm
  calc
    MvPolynomial.eval x.1 (rotationDeriv i j (rotationDeriv a b Bf)) =
        MvPolynomial.eval x.1 (rotationDeriv i j Bg) :=
      eval_rotationDeriv_eq_of_eq_on_sphere
        (rotationDeriv a b Bf) Bg hsphere i j hij x
    _ = booleanFilteredFunctionValue p k base
        (fun y ↦ coordinateRotationValue g i j y.1) x.1 :=
      eval_rotationDeriv_booleanFilteredFunctionPolynomial
        hn p k base hg i j hij x
    _ = booleanFilteredFunctionValue p k base
        (fun y ↦ rotationHessianValue f i j a b y.1) x.1 := by
      apply congrArg (fun w ↦ booleanFilteredFunctionValue p k base w x.1)
      funext y
      exact coordinateRotationValue_coordinateRotationValue hf i j a b y.1

/-- For every stored controlled root, the two rotations of its filtered
polynomial are exactly the Boolean filter of the original root Hessian. -/
theorem FiniteControlledRootData.eval_two_rotationDeriv_filterPolynomial
    {n : ℕ} (hn : 2 ≤ n) {C : ℝ} {k : ℕ}
    {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F)
    (nu : Fin data.atoms.N) (i j a b : Fin n)
    (hij : i ≠ j) (hab : a ≠ b) (x : sphereSet n) :
    MvPolynomial.eval x.1
        (rotationDeriv i j (rotationDeriv a b
          (data.filter.polynomial nu))) =
      booleanFilteredFunctionValue (n + 3) k data.atoms.base
        (fun y ↦ rotationHessianValue
          (data.atoms.root nu) i j a b y.1) x.1 := by
  rw [data.filter.polynomial_eq_booleanFilter nu]
  exact eval_two_rotationDeriv_booleanFilteredFunctionPolynomial
    hn (n + 3) k data.atoms.base
      ((data.regular.root_contDiff nu).of_le (by norm_num))
      i j a b hij hab x

/-- Root-count-free square estimate for the actual twice-rotated filtered
polynomials stored in controlled data. -/
theorem FiniteControlledRootData.sum_eval_two_rotationDeriv_filterPolynomial_sq_le
    {n : ℕ} (hn : 2 ≤ n) {C : ℝ} {k : ℕ}
    {F : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData n C k F)
    (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b)
    (x : sphereSet n) :
    ∑ nu, (MvPolynomial.eval x.1
      (rotationDeriv i j (rotationDeriv a b
        (data.filter.polynomial nu)))) ^ 2 ≤ 144 * C := by
  calc
    ∑ nu, (MvPolynomial.eval x.1
        (rotationDeriv i j (rotationDeriv a b
          (data.filter.polynomial nu)))) ^ 2 =
        ∑ nu, (booleanFilteredFunctionValue (n + 3) k data.atoms.base
          (fun y ↦ rotationHessianValue
            (data.atoms.root nu) i j a b y.1) x.1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro nu _hnu
      rw [data.eval_two_rotationDeriv_filterPolynomial
        hn nu i j a b hij hab x]
    _ ≤ 144 * C :=
      data.booleanFilteredRotationHessian_squareFunction_le hn i j a b x

/-- The preceding square estimate transported to the product of circles. -/
theorem FiniteControlledRootData.sum_eval_two_circleRotationDeriv_sq_le
    {n : ℕ} (hn : 0 < n) {C : ℝ} {k : ℕ}
    {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (i j : Fin n) {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n) :
    ∑ nu, (MvPolynomial.eval z
      (circleRotationDeriv i (circleRotationDeriv j
        (data.productCirclePolynomial nu)))) ^ 2 ≤ 144 * C := by
  let x : sphereSet (2 * n + 1) :=
    ⟨productCircleSpherePoint n z, productCircleSpherePoint_mem_sphere hn hz⟩
  have hambient := data.sum_eval_two_rotationDeriv_filterPolynomial_sq_le
    (by omega : 2 ≤ 2 * n + 1)
    (cubeSphereFirst n i) (cubeSphereSecond n i)
    (cubeSphereFirst n j) (cubeSphereSecond n j)
    (cubeSphereFirst_ne_second n i) (cubeSphereFirst_ne_second n j) x
  simpa only [FiniteControlledRootData.productCirclePolynomial,
    circleRotationDeriv_two_productCircleSubstitution,
    eval_productCircleSubstitution] using hambient

/-- Angular form of the root-count-free twice-rotated circle estimate. -/
theorem FiniteControlledRootData.sum_eval_two_circleRotationDeriv_angle_sq_le
    {n : ℕ} (hn : 0 < n) {C : ℝ} {k : ℕ}
    {F : MvPolynomial (Fin (2 * n + 1)) ℝ}
    (data : FiniteControlledRootData (2 * n + 1) C k F)
    (i j : Fin n) (theta : Fin n → ℝ) :
    ∑ nu, (MvPolynomial.eval (cosineSineCirclePoint theta)
      (circleRotationDeriv i (circleRotationDeriv j
        (data.productCirclePolynomial nu)))) ^ 2 ≤ 144 * C :=
  data.sum_eval_two_circleRotationDeriv_sq_le hn i j
    (cosineSineCirclePoint_mem theta)

end QuarticConvergence
end OptimalConvergenceRates

end
end

