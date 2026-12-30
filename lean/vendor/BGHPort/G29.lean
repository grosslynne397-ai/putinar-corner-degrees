-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G20
import BGHPort.G26
import BGHPort.G11
import BGHPort.G17
import BGHPort.G27
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import BGHPort.G28
import BGHPort.G24
import BGHPort.G25

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarSphereRepair
section
/-
  Bounded-positivity adapter from degree-linear sphere repair to an SOS
  certificate for a polynomial bounded away from zero on the sphere.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

variable {n A D : ℕ}

/-! ## The scalar interval estimate -/

/-- The scalar inequality behind the repair. On the interval from L/2 to
7L/2, subtracting 2L/3 from t - t^2/(4L) leaves an error of absolute value
at most L/3. -/
theorem abs_putinarSphereRepair_scalar_le
    {t L : ℝ} (hL : 0 < L) (hlo : L / 2 ≤ t) (hhi : t ≤ 7 * L / 2) :
    |t - t ^ 2 / (4 * L) - 2 * L / 3| ≤ L / 3 := by
  have hden : 0 < 4 * L := mul_pos (by norm_num) hL
  have hform :
      t - t ^ 2 / (4 * L) = (4 * L * t - t ^ 2) / (4 * L) := by
    field_simp
  have hprod : 0 ≤ (t - L / 2) * (7 * L / 2 - t) :=
    mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hlower : L / 3 ≤ t - t ^ 2 / (4 * L) := by
    rw [hform, le_div_iff₀ hden]
    nlinarith [sq_nonneg L]
  have hupper : t - t ^ 2 / (4 * L) ≤ L := by
    rw [hform, div_le_iff₀ hden]
    nlinarith [sq_nonneg (t - 2 * L)]
  rw [abs_le]
  constructor <;> nlinarith


/-! ## Polynomial repair pieces -/

/-- The concave quadratic transform R = P - P^2/(4L). -/
def putinarSphereRepairR
    (P : MvPolynomial (Fin n) ℝ) (L : ℝ) : MvPolynomial (Fin n) ℝ :=
  P - MvPolynomial.C (1 / (4 * L)) * P ^ 2

/-- The centered residual W = R - 2L/3. -/
def putinarSphereRepairW
    (P : MvPolynomial (Fin n) ℝ) (L : ℝ) : MvPolynomial (Fin n) ℝ :=
  putinarSphereRepairR P L - MvPolynomial.C (2 * L / 3)

/-- Evaluation of the quadratic transform. -/
theorem eval_putinarSphereRepairR
    (P : MvPolynomial (Fin n) ℝ) (L : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (putinarSphereRepairR P L) =
      MvPolynomial.eval x P - MvPolynomial.eval x P ^ 2 / (4 * L) := by
  simp [putinarSphereRepairR, div_eq_mul_inv]
  ring

/-- Evaluation of the centered residual. -/
theorem eval_putinarSphereRepairW
    (P : MvPolynomial (Fin n) ℝ) (L : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (putinarSphereRepairW P L) =
      MvPolynomial.eval x P - MvPolynomial.eval x P ^ 2 / (4 * L) -
        2 * L / 3 := by
  rw [putinarSphereRepairW, map_sub, eval_putinarSphereRepairR]
  simp

/-- The interval hypothesis bounds the centered residual in sphere sup norm. -/
theorem sphereSupNorm_putinarSphereRepairW_le
    (hn : 0 < n) {P : MvPolynomial (Fin n) ℝ} {L : ℝ} (hL : 0 < L)
    (hP : ∀ x ∈ sphereSet n,
      L / 2 ≤ MvPolynomial.eval x P ∧
        MvPolynomial.eval x P ≤ 7 * L / 2) :
    sphereSupNorm (putinarSphereRepairW P L) ≤ L / 3 := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  rw [eval_putinarSphereRepairW]
  exact abs_putinarSphereRepair_scalar_le hL (hP x hx).1 (hP x hx).2

/-- The quadratic transform has total degree at most twice that of the input bound. -/
theorem putinarSphereRepairR_totalDegree_le
    {P : MvPolynomial (Fin n) ℝ} {L : ℝ} (hPdeg : P.totalDegree ≤ D) :
    (putinarSphereRepairR P L).totalDegree ≤ 2 * D := by
  unfold putinarSphereRepairR
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · omega
  · calc
      (MvPolynomial.C (1 / (4 * L)) * P ^ 2).totalDegree ≤
          (MvPolynomial.C (1 / (4 * L))).totalDegree +
            (P ^ 2).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 2 * P.totalDegree := by
        exact Nat.add_le_add (by rw [MvPolynomial.totalDegree_C])
          (MvPolynomial.totalDegree_pow P 2)
      _ ≤ 2 * D := by omega

/-- Centering by a constant does not exceed the twice-input degree bound. -/
theorem putinarSphereRepairW_totalDegree_le
    {P : MvPolynomial (Fin n) ℝ} {L : ℝ} (hPdeg : P.totalDegree ≤ D) :
    (putinarSphereRepairW P L).totalDegree ≤ 2 * D := by
  unfold putinarSphereRepairW
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (putinarSphereRepairR_totalDegree_le hPdeg) (by simp))


/-! ## Bounded positivity from a supplied repair -/

/-- A degree-linear repair converts a polynomial bounded between L/2 and
7L/2 on the sphere into a sphere SOS certificate. The order is a bound on
the square-root degrees, following the repository definition of SphereSOSMod. -/
theorem sphereSOSMod_of_bounded_positive_of_degreeLinearRepair
    (hn : 0 < n) (hA : 1 ≤ A) (hD : 1 ≤ D)
    {P : MvPolynomial (Fin n) ℝ} {L : ℝ}
    (hPdeg : P.totalDegree ≤ D) (hL : 0 < L)
    (hP : ∀ x ∈ sphereSet n,
      L / 2 ≤ MvPolynomial.eval x P ∧
        MvPolynomial.eval x P ≤ 7 * L / 2)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    SphereSOSMod P (2 * A * D) := by
  let R := putinarSphereRepairR P L
  let W := putinarSphereRepairW P L
  have hWdeg : W.totalDegree ≤ 2 * D := by
    simpa only [W] using putinarSphereRepairW_totalDegree_le hPdeg
  have hWnorm : sphereSupNorm W ≤ L / 3 := by
    simpa only [W] using sphereSupNorm_putinarSphereRepairW_le hn hL hP
  have hrepairW0 :
      SphereSOSMod (W + MvPolynomial.C (2 * sphereSupNorm W)) (A * (2 * D)) :=
    hrepair (2 * D) W (by omega) hWdeg
  have hrepairW :
      SphereSOSMod (W + MvPolynomial.C (2 * sphereSupNorm W)) (2 * A * D) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hrepairW0
  have hextra : 0 ≤ 2 * L / 3 - 2 * sphereSupNorm W := by
    nlinarith
  have hextraCert :
      SphereSOSMod
        (MvPolynomial.C (2 * L / 3 - 2 * sphereSupNorm W) :
          MvPolynomial (Fin n) ℝ)
        (2 * A * D) :=
    sphereSOSMod_const hextra
  have hRcert : SphereSOSMod R (2 * A * D) := by
    have hsum := hrepairW.add hextraCert
    convert hsum using 1
    dsimp [W, R, putinarSphereRepairW]
    simp only [map_sub]
    ring
  have hcoefficient : 0 ≤ 1 / (4 * L) := by
    exact (one_div_pos.mpr (mul_pos (by norm_num) hL)).le
  have hsquare0 :
      SphereSOSMod
        (MvPolynomial.C (1 / (4 * L)) * P ^ 2 :
          MvPolynomial (Fin n) ℝ)
        P.totalDegree := by
    have hconstant :
        SphereSOSMod
          (MvPolynomial.C (1 / (4 * L)) : MvPolynomial (Fin n) ℝ)
          0 :=
      sphereSOSMod_const hcoefficient
    simpa using hconstant.mul_sq P
  have hfactor : 1 ≤ 2 * A := hA.trans (by omega)
  have hDorder : D ≤ 2 * A * D := by
    simpa only [one_mul, Nat.mul_assoc] using Nat.mul_le_mul_right D hfactor
  have hsquare :
      SphereSOSMod
        (MvPolynomial.C (1 / (4 * L)) * P ^ 2 :
          MvPolynomial (Fin n) ℝ)
        (2 * A * D) :=
    hsquare0.mono (hPdeg.trans hDorder)
  have hsum := hRcert.add hsquare
  convert hsum using 1
  dsimp [R, putinarSphereRepairR]
  ring


/-! ## Concrete dimension-only repair constant -/

/-- In every ambient dimension at least three, the concrete polynomial-kernel
repair supplies a dimension-only natural constant A for the bounded-positivity
certificate. -/
theorem exists_dimensionConstant_boundedPositiveSphereSOSMod
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (D : ℕ) (P : MvPolynomial (Fin n) ℝ) (L : ℝ),
        1 ≤ D →
        P.totalDegree ≤ D →
        0 < L →
        (∀ x ∈ sphereSet n,
          L / 2 ≤ MvPolynomial.eval x P ∧
            MvPolynomial.eval x P ≤ 7 * L / 2) →
        SphereSOSMod P (2 * A * D) := by
  obtain ⟨A, hA, hK⟩ := spherePolynomialKernelRepair hn
  have hrepair : HasDegreeLinearRepair (n := n) A :=
    hasDegreeLinearRepair_of_spherePolynomialKernels (by omega)
      (sphereRestrictionKernelPrincipal_of_three_le hn) hK
  refine ⟨A, hA, ?_⟩
  intro D P L hD hPdeg hL hP
  exact sphereSOSMod_of_bounded_positive_of_degreeLinearRepair
    (by omega) hA hD hPdeg hL hP hrepair

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SchmudgenDescent
section
/-
  Descent of sphere SOS certificates through the cube sphere lift to the
  canonical box preordering.
-/




open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


variable {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}

/-- Summing the parity preorderings of several roots can be regrouped by the
box-generator set. -/
theorem sum_circleParityPreorderingPolynomial {N : ℕ}
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ) :
    ∑ j : Fin N, circleParityPreorderingPolynomial (P j) =
      ∑ J ∈ Finset.univ.powerset,
        (∑ j : Fin N, (circleParityComponent (P j) J) ^ 2) *
          BoxSemialgebraicGeneratorProd J := by
  classical
  calc
    ∑ j : Fin N, circleParityPreorderingPolynomial (P j) =
        ∑ j : Fin N, ∑ J ∈ Finset.univ.powerset,
          (circleParityComponent (P j) J) ^ 2 *
            BoxSemialgebraicGeneratorProd J := by
      rfl
    _ = ∑ J ∈ Finset.univ.powerset, ∑ j : Fin N,
          (circleParityComponent (P j) J) ^ 2 *
            BoxSemialgebraicGeneratorProd J := by
      rw [Finset.sum_comm]
    _ = ∑ J ∈ Finset.univ.powerset,
        (∑ j : Fin N, (circleParityComponent (P j) J) ^ 2) *
          BoxSemialgebraicGeneratorProd J := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [Finset.sum_mul]

/-- A sphere SOS certificate for the polynomial cube lift descends to a
Schmüdgen certificate. The output order is `2*k` because the sphere convention
bounds root degree by `k`, whereas the repository's box convention bounds the
total degree of each complete weighted square term. -/
theorem sphereSOSMod_cubeSphereLift_to_boxPreordering
    (hn : 0 < n)
    (hcert : SphereSOSMod (cubeSphereLift n p) k) :
    p ∈ BoxPreordering n (2 * k) := by
  classical
  obtain ⟨N, q, relationMultiplier, hdecomp, hdegree⟩ := hcert
  let P : Fin N → MvPolynomial (CubeCircleVar n) ℝ :=
    fun j ↦ productCircleSubstitution n (q j)
  let root : Finset (Fin n) → Fin N → MvPolynomial (Fin n) ℝ :=
    fun J j ↦ circleParityComponent (P j) J
  have hrootDegree (J : Finset (Fin n)) (j : Fin N) :
      root J j = 0 ∨ (root J j).totalDegree + J.card ≤ k := by
    rcases circleParityComponent_eq_zero_or_totalDegree_add_card_le (P j) J with
      hzero | hweighted
    · exact Or.inl hzero
    · exact Or.inr <| hweighted.trans <|
        (productCircleSubstitution_totalDegree_le n (q j)).trans (hdegree j)
  have hpointwise :
      p = ∑ j : Fin N, circleParityPreorderingPolynomial (P j) := by
    apply sub_eq_zero.mp
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_openCube 1 zero_lt_one
    intro x hx
    have hxclosed : ∀ i, |x i| ≤ 1 := fun i ↦ (hx i).le
    have hscaled :
        (2 : ℝ) ^ n * MvPolynomial.eval x p =
          (2 : ℝ) ^ n *
            MvPolynomial.eval x
              (∑ j : Fin N, circleParityPreorderingPolynomial (P j)) := by
      calc
        (2 : ℝ) ^ n * MvPolynomial.eval x p =
            ∑ eps : Fin n → Bool, MvPolynomial.eval x p := by
          simp
        _ = ∑ eps : Fin n → Bool, ∑ j : Fin N,
              (MvPolynomial.eval (signedCirclePoint x eps) (P j)) ^ 2 := by
          apply Fintype.sum_congr
          intro eps
          have hz := signedCirclePoint_mem_productCircle x eps hxclosed
          calc
            MvPolynomial.eval x p =
                MvPolynomial.eval (signedCirclePoint x eps)
                  (productCircleSubstitution n (cubeSphereLift n p)) :=
              (eval_productCircleSubstitution_cubeSphereLift hn hz p).symm
            _ = MvPolynomial.eval (signedCirclePoint x eps)
                  (productCircleSubstitution n
                    ((∑ j : Fin N, (q j) ^ 2) +
                      sphereRelation (2 * n + 1) * relationMultiplier)) := by
              rw [hdecomp]
            _ = ∑ j : Fin N,
                (MvPolynomial.eval (signedCirclePoint x eps) (P j)) ^ 2 := by
              simp only [map_add, map_sum, map_pow, map_mul,
                eval_productCircleSubstitution_sphereRelation hn hz,
                zero_mul, add_zero, P]
        _ = ∑ j : Fin N, ∑ eps : Fin n → Bool,
              (MvPolynomial.eval (signedCirclePoint x eps) (P j)) ^ 2 := by
          rw [Finset.sum_comm]
        _ = ∑ j : Fin N, (2 : ℝ) ^ n *
              MvPolynomial.eval x (circleParityPreorderingPolynomial (P j)) := by
          apply Fintype.sum_congr
          intro j
          exact sum_signedCircle_eval_sq (P j) x hxclosed
        _ = (2 : ℝ) ^ n *
            MvPolynomial.eval x
              (∑ j : Fin N, circleParityPreorderingPolynomial (P j)) := by
          rw [map_sum, Finset.mul_sum]
    have hpowpos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    simp only [map_sub]
    nlinarith
  refine boxPreordering_of_weightedRoots (p := p) (k := k)
    (fun _J ↦ N) root ?_ hrootDegree
  exact hpointwise.trans (sum_circleParityPreorderingPolynomial P)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarScaledDescent
section
/-
  Scaling adapter for the sphere-to-cube descent used by Putinar repair.
-/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


variable {n r k : ℕ} {p : MvPolynomial (Fin n) ℝ}

/-- Scaling a canonical box-preordering certificate back by `c⁻¹` gives a
certificate using the generators `c² - X_i²`, without increasing canonical
total certificate degree. -/
theorem polyScale_inv_mem_ScaledBoxPreordering
    (c : ℝ) (hc : c ≠ 0) (hp : p ∈ BoxPreordering n r) :
    polyScale c⁻¹ p ∈ ScaledBoxPreordering c n r := by
  obtain ⟨τ, hτsos, hτdegree, hτsum⟩ := hp
  let σ : Finset (Fin n) → MvPolynomial (Fin n) ℝ := fun J ↦
    MvPolynomial.C (c⁻¹ ^ (2 * J.card)) * polyScale c⁻¹ (τ J)
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro J
    dsimp only [σ]
    apply IsSOS_nonneg_scale (polyScale_IsSOS c⁻¹ (hτsos J))
    exact (even_two_mul J.card).pow_nonneg (c⁻¹)
  · intro J
    have hterm :
        σ J * ScaledBoxGeneratorProd c J =
          polyScale c⁻¹ (τ J * BoxSemialgebraicGeneratorProd J) := by
      rw [map_mul, polyScale_inv_generatorProd c hc J]
      dsimp only [σ]
      ring
    rw [hterm]
    exact (polyScale_totalDegree_le c⁻¹ _).trans (hτdegree J)
  · rw [hτsum, map_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [map_mul, polyScale_inv_generatorProd c hc J]
    dsimp only [σ]
    ring

/-- A sphere certificate for the lift of the dilated polynomial descends to
the preordering of the enlarged-cube generators `c² - X_i²`.

The order remains `2*k`, matching the repository's total-degree convention.
-/
theorem sphereSOSMod_cubeSphereLift_polyScale_to_ScaledBoxPreordering
    (hn : 0 < n) (c : ℝ) (hc : c ≠ 0)
    (hcert : SphereSOSMod (cubeSphereLift n (polyScale c p)) k) :
    p ∈ ScaledBoxPreordering c n (2 * k) := by
  have hcanonical : polyScale c p ∈ BoxPreordering n (2 * k) :=
    sphereSOSMod_cubeSphereLift_to_boxPreordering hn hcert
  have hscaled := polyScale_inv_mem_ScaledBoxPreordering c hc hcanonical
  rw [polyScale_inv c hc p] at hscaled
  exact hscaled

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarShiftedProducts
section
/-
  Exact elimination of the temporarily shifted cube generators.

  The proof follows the manuscript's Chebyshev split.  It uses the explicit
  localized-product certificates and the explicit SOS residuals; in
  particular, it never invokes a nonnegative-polynomial-to-SOS principle.
-/







open MvPolynomial Finset Polynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-! ## The leading scalar in the localized expansion -/

/-- The normalized correction contributed by localized products of
cardinality at least two. -/
def putinarShiftCorrectionRatio (t : ℝ) (I : Finset (Fin n)) : ℝ :=
  ∑ J ∈ I.powerset, if 2 ≤ J.card then t ^ J.card else 0

/-- The unnormalized correction in the expansion of
`∏ i∈I, (η + a_i)`. -/
def putinarShiftCorrection (k : ℕ) (η : ℝ) (I : Finset (Fin n)) : ℝ :=
  ∑ J ∈ I.powerset, if 2 ≤ J.card then
    η ^ (I.card - J.card) * putinarPairMu k ^ J.card
  else 0

/-- Grouping the normalized correction by subset cardinality. -/
theorem putinarShiftCorrectionRatio_eq_card_sum
    (t : ℝ) (I : Finset (Fin n)) :
    putinarShiftCorrectionRatio t I =
      ∑ j ∈ Finset.range (I.card + 1),
        (I.card.choose j : ℝ) * (if 2 ≤ j then t ^ j else 0) := by
  unfold putinarShiftCorrectionRatio
  simpa only [nsmul_eq_mul] using
    (Finset.sum_powerset_apply_card
      (α := ℝ) (fun j ↦ if 2 ≤ j then t ^ j else 0) (x := I))

/-- The finite binomial/geometric estimate used for the leading constant.
There is no appeal to an infinite-series value in the certificate proof. -/
theorem putinarShiftCorrectionRatio_le_half
    (I : Finset (Fin n)) {t : ℝ}
    (ht : 0 ≤ t) (hnt : (n : ℝ) * t ≤ 1 / 2) :
    putinarShiftCorrectionRatio t I ≤ 1 / 2 := by
  rw [putinarShiftCorrectionRatio_eq_card_sum]
  calc
    (∑ j ∈ Finset.range (I.card + 1),
        (I.card.choose j : ℝ) * (if 2 ≤ j then t ^ j else 0)) ≤
        ∑ j ∈ Finset.range (I.card + 1),
          if 2 ≤ j then (1 / 2 : ℝ) ^ j else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases htwo : 2 ≤ j
      · simp only [htwo, if_pos]
        have hchooseNat : I.card.choose j ≤ I.card ^ j :=
          Nat.choose_le_pow I.card j
        have hchoose : (I.card.choose j : ℝ) ≤ (I.card : ℝ) ^ j := by
          exact_mod_cast hchooseNat
        have hcardNat : I.card ≤ n := by
          simpa using Finset.card_le_univ I
        have hcard : (I.card : ℝ) ≤ n := by exact_mod_cast hcardNat
        have hcardt : (I.card : ℝ) * t ≤ (n : ℝ) * t :=
          mul_le_mul_of_nonneg_right hcard ht
        calc
          (I.card.choose j : ℝ) * t ^ j ≤
              (I.card : ℝ) ^ j * t ^ j :=
            mul_le_mul_of_nonneg_right hchoose (pow_nonneg ht j)
          _ = ((I.card : ℝ) * t) ^ j := by rw [mul_pow]
          _ ≤ ((n : ℝ) * t) ^ j :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hcardt j
          _ ≤ (1 / 2 : ℝ) ^ j :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hnt j
      · simp only [htwo, ite_false, mul_zero]
        exact le_rfl
    _ = ∑ j ∈ Finset.Ico 2 (I.card + 1), (1 / 2 : ℝ) ^ j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [Finset.mem_Ico, and_comm]
    _ ≤ (1 / 2 : ℝ) ^ 2 / (1 - 1 / 2) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 2 := by norm_num

/-- Factoring out `η^|I|` identifies the raw correction with its
dimensionless ratio. -/
theorem putinarShiftCorrection_eq_pow_mul_ratio
    (k : ℕ) {η : ℝ} (hη : η ≠ 0) (I : Finset (Fin n)) :
    putinarShiftCorrection k η I =
      η ^ I.card * putinarShiftCorrectionRatio (putinarPairMu k / η) I := by
  unfold putinarShiftCorrection putinarShiftCorrectionRatio
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
  have hcard : J.card ≤ I.card := Finset.card_le_card hJI
  by_cases htwo : 2 ≤ J.card
  · simp only [htwo, if_pos]
    rw [pow_sub₀ η hη hcard, div_pow]
    simp only [div_eq_mul_inv]
    ring
  · simp only [htwo, ite_false, mul_zero]

/-- Under the manuscript hypothesis `η ≥ 2nμ`, the leading scalar in
the shifted localized-factor expansion is nonnegative. -/
theorem putinarShiftLeadingConstant_nonneg
    (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (η : ℝ)
    (hη : 2 * (n : ℝ) * putinarPairMu k ≤ η)
    (I : Finset (Fin n)) :
    0 ≤ η ^ I.card - putinarShiftCorrection k η I := by
  have hμ : 0 < putinarPairMu k := by
    unfold putinarPairMu delta
    positivity
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hηpos : 0 < η :=
    (mul_pos (mul_pos (by norm_num) hnreal) hμ).trans_le hη
  have ht : 0 ≤ putinarPairMu k / η := div_nonneg hμ.le hηpos.le
  have hnt : (n : ℝ) * (putinarPairMu k / η) ≤ 1 / 2 := by
    rw [show (n : ℝ) * (putinarPairMu k / η) =
      ((n : ℝ) * putinarPairMu k) / η by ring]
    rw [div_le_iff₀ hηpos]
    nlinarith
  have hratio := putinarShiftCorrectionRatio_le_half I ht hnt
  rw [putinarShiftCorrection_eq_pow_mul_ratio k hηpos.ne' I]
  have hpow : 0 ≤ η ^ I.card := pow_nonneg hηpos.le _
  apply sub_nonneg.mpr
  calc
    η ^ I.card *
        putinarShiftCorrectionRatio (putinarPairMu k / η) I ≤
        η ^ I.card * (1 / 2) :=
      mul_le_mul_of_nonneg_left hratio hpow
    _ ≤ η ^ I.card := by nlinarith

/-! ## The shifted localized-factor product -/

/-- The localized product `A_J`. This local name avoids importing the
larger preordering-conversion module. -/
def putinarShiftFactorSetProduct (k : ℕ) (J : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ J, putinarPairFactor k i

/-- The product of the localized factors after adding the common shift. -/
def putinarShiftedFactorProduct (k : ℕ) (η : ℝ)
    (I : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ I, (MvPolynomial.C η + putinarPairFactor k i)

/-- Ordinary subset expansion of the shifted localized-factor product. -/
theorem putinarShiftedFactorProduct_eq_sum
    (k : ℕ) (η : ℝ) (I : Finset (Fin n)) :
    putinarShiftedFactorProduct k η I =
      ∑ J ∈ I.powerset,
        MvPolynomial.C (η ^ (I.card - J.card)) *
          putinarShiftFactorSetProduct k J := by
  unfold putinarShiftedFactorProduct
  simp_rw [add_comm]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro J hJ
  have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
  have hcard : (I \ J).card = I.card - J.card :=
    Finset.card_sdiff_of_subset hJI
  unfold putinarShiftFactorSetProduct
  rw [Finset.prod_const, hcard, MvPolynomial.C_pow]
  ring


/-- The augmented term packages the localized certificate
`A_J + μ^|J|` when `|J| ≥ 2`; singleton sets retain `A_J` itself. -/
def putinarShiftAugmentedTerm (k : ℕ) (η : ℝ)
    (I J : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (η ^ (I.card - J.card)) *
    (putinarShiftFactorSetProduct k J +
      if 2 ≤ J.card then MvPolynomial.C (putinarPairMu k ^ J.card) else 0)

/-- Exact manuscript expansion: the shifted localized-factor product is the
nonnegative leading constant plus the augmented terms over nonempty subsets. -/
theorem putinarShiftedFactorProduct_eq_leading_add_sum
    (k : ℕ) (η : ℝ) (I : Finset (Fin n)) :
    putinarShiftedFactorProduct k η I =
      MvPolynomial.C (η ^ I.card - putinarShiftCorrection k η I) +
        ∑ J ∈ I.powerset.erase ∅, putinarShiftAugmentedTerm k η I J := by
  have hempty : (∅ : Finset (Fin n)) ∈ I.powerset := by simp
  have haugmented :
      (∑ J ∈ I.powerset, putinarShiftAugmentedTerm k η I J) =
        putinarShiftedFactorProduct k η I +
          MvPolynomial.C (putinarShiftCorrection k η I) := by
    rw [putinarShiftedFactorProduct_eq_sum]
    unfold putinarShiftAugmentedTerm putinarShiftCorrection
    rw [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases htwo : 2 ≤ J.card
    · simp only [htwo, if_pos]
      rw [map_mul]
      ring
    · simp only [htwo, ite_false, map_zero, add_zero]
  have hemptyTerm :
      putinarShiftAugmentedTerm k η I ∅ = MvPolynomial.C (η ^ I.card) := by
    simp [putinarShiftAugmentedTerm, putinarShiftFactorSetProduct]
  have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem hempty
    (f := putinarShiftAugmentedTerm k η I)
  rw [hemptyTerm] at hsplit
  have hsplitErase :
      (∑ J ∈ I.powerset, putinarShiftAugmentedTerm k η I J) =
        MvPolynomial.C (η ^ I.card) +
          ∑ J ∈ I.powerset.erase ∅, putinarShiftAugmentedTerm k η I J := by
    simpa only [Finset.sdiff_singleton_eq_erase] using hsplit
  calc
    putinarShiftedFactorProduct k η I =
        (putinarShiftedFactorProduct k η I +
            MvPolynomial.C (putinarShiftCorrection k η I)) -
          MvPolynomial.C (putinarShiftCorrection k η I) := by ring
    _ = (∑ J ∈ I.powerset, putinarShiftAugmentedTerm k η I J) -
          MvPolynomial.C (putinarShiftCorrection k η I) := by rw [haugmented]
    _ = (MvPolynomial.C (η ^ I.card) +
          ∑ J ∈ I.powerset.erase ∅, putinarShiftAugmentedTerm k η I J) -
          MvPolynomial.C (putinarShiftCorrection k η I) := by rw [hsplitErase]
    _ = MvPolynomial.C (η ^ I.card - putinarShiftCorrection k η I) +
          ∑ J ∈ I.powerset.erase ∅, putinarShiftAugmentedTerm k η I J := by
      rw [map_sub]
      ring

/-! ## Canonical certificates for the localized core -/

/-- A finite sum of certificates at a common canonical order. -/
theorem boxQuadraticModule_sum_finset {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) {r : ℕ}
    (hf : ∀ i ∈ s, f i ∈ BoxQuadraticModule n r) :
    ∑ i ∈ s, f i ∈ BoxQuadraticModule n r := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_mem_BoxQuadraticModule]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact BoxQuadraticModule_add
        (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Each localized factor `a_i` is already one explicit generator times a
square, at canonical order `2k`. -/
theorem shiftedPutinarPairFactor_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    putinarPairFactor k i ∈ BoxQuadraticModule n (2 * k) := by
  have hdegree :
      (putinarPairQ k i ^ 2 * BoxSemialgebraicGenerator i).totalDegree ≤
        2 * k := by
    rw [mul_comm, ← putinarPairFactor_eq_generator_mul_q_sq k hk i]
    exact putinarPairFactor_totalDegree_le k hk i
  have hmem := sos_mul_boxSemialgebraicGenerator_mem_BoxQuadraticModule i
    (putinarPairQ k i ^ 2) (IsSOS_sq _) hdegree
  rw [putinarPairFactor_eq_generator_mul_q_sq k hk i]
  simpa only [mul_comm] using hmem


/-- Every nonempty augmented term has a certificate whose order is governed
by the ambient set `I`. -/
theorem putinarShiftAugmentedTerm_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) {η : ℝ} (hη : 0 ≤ η)
    (I J : Finset (Fin n)) (hJI : J ⊆ I) (hJne : J.Nonempty) :
    putinarShiftAugmentedTerm k η I J ∈
      BoxQuadraticModule n (4 * I.card * k) := by
  have hcard : J.card ≤ I.card := Finset.card_le_card hJI
  have hinner :
      putinarShiftFactorSetProduct k J +
          (if 2 ≤ J.card then MvPolynomial.C (putinarPairMu k ^ J.card) else 0) ∈
        BoxQuadraticModule n (4 * J.card * k) := by
    by_cases htwo : 2 ≤ J.card
    · simp only [htwo, if_pos]
      exact putinarLocalizedProduct_finset_mem_BoxQuadraticModule k hk J htwo
    · have hcardOne : J.card = 1 := by
        have hone : 1 ≤ J.card := Finset.one_le_card.mpr hJne
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcardOne
      have hmono := BoxQuadraticModule_mono
        (show 2 * k ≤ 4 * 1 * k by omega)
        (shiftedPutinarPairFactor_mem_BoxQuadraticModule k hk i)
      simpa only [putinarShiftFactorSetProduct, Finset.prod_singleton,
        Finset.card_singleton, mul_one, Nat.not_ofNat_le_one, ite_false,
        add_zero] using hmono
  have hinnerMono := BoxQuadraticModule_mono
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 hcard)) hinner
  unfold putinarShiftAugmentedTerm
  exact BoxQuadraticModule_nonneg_scale _ (pow_nonneg hη _) hinnerMono

/-- The core shifted product `∏(η+a_i)` belongs to the canonical quadratic
module at order `4|I|k`. -/
theorem putinarShiftedFactorProduct_mem_BoxQuadraticModule
    (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (η : ℝ)
    (hη : 2 * (n : ℝ) * putinarPairMu k ≤ η)
    (I : Finset (Fin n)) :
    putinarShiftedFactorProduct k η I ∈
      BoxQuadraticModule n (4 * I.card * k) := by
  have hμ : 0 < putinarPairMu k := by
    unfold putinarPairMu delta
    positivity
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hηpos : 0 < η :=
    (mul_pos (mul_pos (by norm_num) hnreal) hμ).trans_le hη
  have hleading :
      MvPolynomial.C (η ^ I.card - putinarShiftCorrection k η I) ∈
        BoxQuadraticModule n (4 * I.card * k) :=
    nonneg_const_mem_BoxQuadraticModule
      (putinarShiftLeadingConstant_nonneg hn k hk η hη I) n _
  have hsum :
      (∑ J ∈ I.powerset.erase ∅, putinarShiftAugmentedTerm k η I J) ∈
        BoxQuadraticModule n (4 * I.card * k) := by
    apply boxQuadraticModule_sum_finset
    intro J hJ
    have hmem := Finset.mem_erase.mp hJ
    exact putinarShiftAugmentedTerm_mem_BoxQuadraticModule k hk hηpos.le I J
      (Finset.mem_powerset.mp hmem.2) (Finset.nonempty_iff_ne_empty.mpr hmem.1)
  have hadd := BoxQuadraticModule_add hleading hsum
  rw [← putinarShiftedFactorProduct_eq_leading_add_sum k η I] at hadd
  exact hadd

/-! ## Restoring the SOS residuals -/

/-- Product of the SOS residuals in the Chebyshev split. -/
def putinarShiftResidualProduct (k : ℕ) (L : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ L, putinarSplitS k i

/-- A finite product of the residuals is SOS. -/
theorem putinarShiftResidualProduct_isSOS
    (k : ℕ) (hk : 1 ≤ k) (L : Finset (Fin n)) :
    IsSOS (putinarShiftResidualProduct k L) := by
  unfold putinarShiftResidualProduct
  apply IsSOS_finset_prod
  intro i hi
  exact putinarSplitS_isSOS k hk i

/-- The residual product has the expected additive degree bound. -/
theorem putinarShiftResidualProduct_totalDegree_le
    (k : ℕ) (hk : 1 ≤ k) (L : Finset (Fin n)) :
    (putinarShiftResidualProduct k L).totalDegree ≤ 2 * k * L.card := by
  unfold putinarShiftResidualProduct
  calc
    (∏ i ∈ L, putinarSplitS k i).totalDegree ≤
        ∑ i ∈ L, (putinarSplitS k i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd L _
    _ ≤ ∑ _i ∈ L, 2 * k := by
      apply Finset.sum_le_sum
      intro i hi
      exact putinarSplitS_totalDegree_le k hk i
    _ = 2 * k * L.card := by simp [Nat.mul_comm]

/-- Expanding the shifted cube generators using `g_i = a_i + s_i`. -/
theorem shiftedBoxGeneratorProduct_eq_sum_split
    (k : ℕ) (η : ℝ) (I : Finset (Fin n)) :
    (∏ i ∈ I, (BoxSemialgebraicGenerator i + MvPolynomial.C η)) =
      ∑ J ∈ I.powerset,
        putinarShiftedFactorProduct k η J *
          putinarShiftResidualProduct k (I \ J) := by
  have hsplit (i : Fin n) :
      BoxSemialgebraicGenerator i + MvPolynomial.C η =
        (MvPolynomial.C η + putinarPairFactor k i) + putinarSplitS k i := by
    rw [boxGenerator_eq_putinarSplitS_add_factor k i]
    ring
  simp_rw [hsplit]
  rw [Finset.prod_add]
  rfl

/-- The shifted product of any subset of cube generators has an explicit
canonical Putinar certificate.  Its order is linear in the dimension and in
the localization parameter. -/
theorem shiftedBoxGeneratorProduct_mem_BoxQuadraticModule
    (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (η : ℝ)
    (hη : 2 * (n : ℝ) * putinarPairMu k ≤ η)
    (I : Finset (Fin n)) :
    (∏ i ∈ I, (BoxSemialgebraicGenerator i + MvPolynomial.C η)) ∈
      BoxQuadraticModule n (4 * n * k) := by
  have hAtCard :
      (∏ i ∈ I, (BoxSemialgebraicGenerator i + MvPolynomial.C η)) ∈
        BoxQuadraticModule n (4 * I.card * k) := by
    rw [shiftedBoxGeneratorProduct_eq_sum_split k η I]
    apply boxQuadraticModule_sum_finset
    intro J hJ
    have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
    have hcore := putinarShiftedFactorProduct_mem_BoxQuadraticModule
      hn k hk η hη J
    have hresSOS := putinarShiftResidualProduct_isSOS k hk (I \ J)
    have hmul := BoxQuadraticModule_sos_mul hresSOS hcore
    have hresDegree := putinarShiftResidualProduct_totalDegree_le
      k hk (I \ J)
    have hcards : (I \ J).card + J.card = I.card :=
      Finset.card_sdiff_add_card_eq_card hJI
    have hcoeff : 4 * J.card + 2 * (I \ J).card ≤ 4 * I.card := by
      omega
    have hcoarse :
        4 * J.card * k + 2 * k * (I \ J).card ≤ 4 * I.card * k := by
      calc
        4 * J.card * k + 2 * k * (I \ J).card =
            (4 * J.card + 2 * (I \ J).card) * k := by ring
        _ ≤ (4 * I.card) * k := Nat.mul_le_mul_right k hcoeff
        _ = 4 * I.card * k := by ring
    have horder :
        4 * J.card * k + (putinarShiftResidualProduct k (I \ J)).totalDegree ≤
          4 * I.card * k :=
      (Nat.add_le_add_left hresDegree (4 * J.card * k)).trans hcoarse
    have hout := BoxQuadraticModule_mono horder hmul
    simpa only [mul_comm] using hout
  have hcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  exact BoxQuadraticModule_mono
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 hcard)) hAtCard

/-! ## Transfer of a complete scaled preordering witness -/

/-- A scaled generator is a cube generator shifted by `b² - 1`. -/
theorem scaledBoxGenerator_eq_shifted (b : ℝ) (i : Fin n) :
    ScaledBoxGenerator b i =
      BoxSemialgebraicGenerator i + MvPolynomial.C (b ^ 2 - 1) := by
  unfold ScaledBoxGenerator BoxSemialgebraicGenerator
  simp only [map_sub, map_one]
  ring

/-- Scaled box generators are nonzero polynomials, for every real scale. -/
theorem scaledBoxGenerator_ne_zero (b : ℝ) (i : Fin n) :
    ScaledBoxGenerator b i ≠ (0 : MvPolynomial (Fin n) ℝ) := by
  intro hzero
  have hzeroEval := congrArg
    (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℝ))) hzero
  have honeEval := congrArg
    (MvPolynomial.eval (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0)) hzero
  simp [ScaledBoxGenerator] at hzeroEval honeEval
  subst b
  norm_num at honeEval

/-- Consequently, every finite product of scaled generators is nonzero. -/
theorem scaledBoxGeneratorProd_ne_zero (b : ℝ) (J : Finset (Fin n)) :
    ScaledBoxGeneratorProd b J ≠ (0 : MvPolynomial (Fin n) ℝ) := by
  unfold ScaledBoxGeneratorProd
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ scaledBoxGenerator_ne_zero b i

/-- The scaled generator product is exactly the shifted product certified
above. -/
theorem scaledBoxGeneratorProd_eq_shifted (b : ℝ) (J : Finset (Fin n)) :
    ScaledBoxGeneratorProd b J =
      ∏ i ∈ J,
        (BoxSemialgebraicGenerator i + MvPolynomial.C (b ^ 2 - 1)) := by
  unfold ScaledBoxGeneratorProd
  apply Finset.prod_congr rfl
  intro i hi
  exact scaledBoxGenerator_eq_shifted b i

/-- If the right factor is nonzero, the degree of the left factor is bounded
by any bound on the degree of the complete product. -/
theorem totalDegree_left_le_of_mul_right_ne_zero
    {p q : MvPolynomial (Fin n) ℝ} {R : ℕ} (hq : q ≠ 0)
    (hdegree : (p * q).totalDegree ≤ R) :
    p.totalDegree ≤ R := by
  by_cases hp : p = 0
  · simp [hp]
  · have hmul := MvPolynomial.totalDegree_mul_of_isDomain hp hq
    rw [hmul] at hdegree
    omega

/-- Witness-level shifted-product transfer.  A certificate in the
`b`-scaled box preordering becomes a certificate in the ordinary box
quadratic module, with exactly the additive order loss `4 n k`. -/
theorem scaledBoxPreordering_mem_BoxQuadraticModule
    (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (b : ℝ)
    (hshift : 2 * (n : ℝ) * putinarPairMu k ≤ b ^ 2 - 1)
    {p : MvPolynomial (Fin n) ℝ} {R : ℕ}
    (hp : p ∈ ScaledBoxPreordering b n R) :
    p ∈ BoxQuadraticModule n (R + 4 * n * k) := by
  obtain ⟨σ, hσSOS, hdegree, hpEq⟩ := hp
  rw [hpEq]
  apply boxQuadraticModule_sum_finset
  intro J hJ
  have hprod : ScaledBoxGeneratorProd b J ∈
      BoxQuadraticModule n (4 * n * k) := by
    rw [scaledBoxGeneratorProd_eq_shifted b J]
    exact shiftedBoxGeneratorProduct_mem_BoxQuadraticModule
      hn k hk (b ^ 2 - 1) hshift J
  have hmul := BoxQuadraticModule_sos_mul (hσSOS J) hprod
  have hσdegree : (σ J).totalDegree ≤ R :=
    totalDegree_left_le_of_mul_right_ne_zero
      (scaledBoxGeneratorProd_ne_zero b J) (hdegree J)
  exact BoxQuadraticModule_mono (by omega) hmul

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarRepair
section
/-
  Degree-linear Putinar repair on the cube.

  The construction enlarges and lifts the shifted polynomial, repairs it on
  the sphere, descends to the enlarged-cube preordering, and eliminates the
  shifted generators using the explicit localized Chebyshev certificates.
-/






open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

variable {n D κ A : ℕ}

/-! ## Elementary parameter and zero-norm lemmas -/

/-- A polynomial whose cube sup norm is at most zero is identically zero. -/
theorem eq_zero_of_polySupNorm_le_zero
    (u : MvPolynomial (Fin n) ℝ) (hu : polySupNorm u ≤ 0) :
    u = 0 := by
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_openCube 1 zero_lt_one
  intro x hx
  have hxCube : x ∈ Hypercube n := by
    rw [Hypercube_mem_iff]
    intro i
    have hi := abs_lt.mp (hx i)
    exact ⟨hi.1.le, hi.2.le⟩
  exact abs_nonpos_iff.mp (polySupNorm_eval_le u 0 hu x hxCube)

/-- The final canonical total-degree coefficient obtained by composing the
sphere repair, descent, and shifted-generator elimination. -/
def putinarRepairOrderConstant (n A κ : ℕ) : ℕ :=
  4 * A * (2 * n + 1) + 4 * n * κ

theorem putinarRepairOrderConstant_one_le
    (n κ : ℕ) {A : ℕ} (hA : 1 ≤ A) :
    1 ≤ putinarRepairOrderConstant n A κ := by
  have hfirst : 0 < 4 * A * (2 * n + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  unfold putinarRepairOrderConstant
  omega

/-- A sufficiently large dimension-only localization multiplier makes the
Chebyshev correction fit inside the enlarged-cube generator shift. -/
theorem two_mul_n_mul_putinarPairMu_le_enlargementShift
    (hD : 1 ≤ D) (hκ1 : 1 ≤ κ)
    (hκsize : 6 * (n : ℝ) * constCChebyshev ≤ (κ : ℝ)) :
    2 * (n : ℝ) * putinarPairMu (κ * D) ≤
      putinarEnlargementShift D := by
  apply le_trans ?_ (putinarEnlargementShift_ge hD)
  have hκR : 0 < (κ : ℝ) := by exact_mod_cast (show 0 < κ by omega)
  have hκR1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1
  have hDR : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hκleSq : (κ : ℝ) ≤ (κ : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg κ) (sub_nonneg.mpr hκR1)]
  have hκsq :
      6 * (n : ℝ) * constCChebyshev ≤ (κ : ℝ) ^ 2 :=
    hκsize.trans hκleSq
  have hleftDen : 0 < ((κ : ℝ) * (D : ℝ)) ^ 2 :=
    sq_pos_of_pos (mul_pos hκR hDR)
  have hrightDen : 0 < 3 * constCChebyshev * (D : ℝ) ^ 2 :=
    mul_pos (mul_pos (by norm_num) constCChebyshev_pos) (sq_pos_of_pos hDR)
  unfold putinarPairMu delta
  rw [Nat.cast_mul]
  change
    2 * (n : ℝ) * (1 / (((κ : ℝ) * (D : ℝ)) ^ 2)) ≤
      1 / (3 * constCChebyshev * (D : ℝ) ^ 2)
  rw [show 2 * (n : ℝ) * (1 / (((κ : ℝ) * (D : ℝ)) ^ 2)) =
    (2 * (n : ℝ)) / (((κ : ℝ) * (D : ℝ)) ^ 2) by ring]
  apply (div_le_div_iff₀ hleftDen hrightDen).2
  calc
    (2 * (n : ℝ)) * (3 * constCChebyshev * (D : ℝ) ^ 2) =
        (6 * (n : ℝ) * constCChebyshev) * (D : ℝ) ^ 2 := by ring
    _ ≤ (κ : ℝ) ^ 2 * (D : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hκsq (sq_nonneg _)
    _ = 1 * ((κ : ℝ) * (D : ℝ)) ^ 2 := by ring


/-! ## Composition with a supplied sphere repair -/

/-- Positive-bound form of the full Putinar repair. The output order is the
repository canonical total certificate degree. -/
theorem add_two_bound_mem_BoxQuadraticModule_of_degreeLinearRepair_pos
    (hn : 0 < n) (hA : 1 ≤ A) (hκ1 : 1 ≤ κ)
    (hκsize : 6 * (n : ℝ) * constCChebyshev ≤ (κ : ℝ))
    (hrepair : HasDegreeLinearRepair (n := 2 * n + 1) A)
    {D : ℕ} (hD : 1 ≤ D) {u : MvPolynomial (Fin n) ℝ} {L : ℝ}
    (huDegree : u.totalDegree ≤ D) (hL : 0 < L)
    (huBound : polySupNorm u ≤ L) :
    u + MvPolynomial.C (2 * L) ∈
      BoxQuadraticModule n (putinarRepairOrderConstant n A κ * D) := by
  let q : MvPolynomial (Fin n) ℝ := u + MvPolynomial.C (2 * L)
  let b : ℝ := putinarEnlargementRadius D
  let E : ℕ := (2 * n + 1) * D
  let P : MvPolynomial (Fin (2 * n + 1)) ℝ :=
    cubeSphereLift n (polyScale b q)
  have hspos : 0 < 2 * n + 1 := by omega
  have hEpos : 0 < E :=
    Nat.mul_pos hspos (show 0 < D by omega)
  have hE : 1 ≤ E := hEpos
  have hPdeg : P.totalDegree ≤ E := by
    simpa only [P, E, b, q] using
      cubeSphereLift_polyScale_add_two_bound_totalDegree_le u D L huDegree
  have hPbounds :
      ∀ z ∈ sphereSet (2 * n + 1),
        L / 2 ≤ MvPolynomial.eval z P ∧
          MvPolynomial.eval z P ≤ 7 * L / 2 := by
    intro z hz
    simpa only [P, b, q] using
      cubeSphereLift_polyScale_add_two_bound_conditioned
        hn u D L hD huDegree huBound z hz
  have hsphere : SphereSOSMod P (2 * A * E) :=
    sphereSOSMod_of_bounded_positive_of_degreeLinearRepair
      hspos hA hE hPdeg hL hPbounds hrepair
  have hsphereExpanded :
      SphereSOSMod (cubeSphereLift n (polyScale b q)) (2 * A * E) := by
    simpa only [P] using hsphere
  have hscaled0 :
      q ∈ ScaledBoxPreordering b n (2 * (2 * A * E)) :=
    sphereSOSMod_cubeSphereLift_polyScale_to_ScaledBoxPreordering
      hn b (ne_of_gt (putinarEnlargementRadius_pos hD)) hsphereExpanded
  have hscaled : q ∈ ScaledBoxPreordering b n (4 * A * E) := by
    rw [show 4 * A * E = 2 * (2 * A * E) by ring]
    exact hscaled0
  have hkpos : 0 < κ * D :=
    Nat.mul_pos (show 0 < κ by omega) (show 0 < D by omega)
  have hk : 1 ≤ κ * D := hkpos
  have hshift :
      2 * (n : ℝ) * putinarPairMu (κ * D) ≤ b ^ 2 - 1 := by
    simpa only [b, putinarEnlargementShift] using
      two_mul_n_mul_putinarPairMu_le_enlargementShift
        (n := n) hD hκ1 hκsize
  have hbox :
      q ∈ BoxQuadraticModule n (4 * A * E + 4 * n * (κ * D)) :=
    scaledBoxPreordering_mem_BoxQuadraticModule
      hn (κ * D) hk b hshift hscaled
  have horder :
      4 * A * E + 4 * n * (κ * D) =
        putinarRepairOrderConstant n A κ * D := by
    dsimp [E, putinarRepairOrderConstant]
    ring
  rw [horder] at hbox
  simpa only [q] using hbox

/-- Full supplied-repair theorem, including the zero-bound case. -/
theorem add_two_bound_mem_BoxQuadraticModule_of_degreeLinearRepair
    (hn : 0 < n) (hA : 1 ≤ A) (hκ1 : 1 ≤ κ)
    (hκsize : 6 * (n : ℝ) * constCChebyshev ≤ (κ : ℝ))
    (hrepair : HasDegreeLinearRepair (n := 2 * n + 1) A)
    {D : ℕ} (hD : 1 ≤ D) {u : MvPolynomial (Fin n) ℝ} {L : ℝ}
    (huDegree : u.totalDegree ≤ D) (hL : 0 ≤ L)
    (huBound : polySupNorm u ≤ L) :
    u + MvPolynomial.C (2 * L) ∈
      BoxQuadraticModule n (putinarRepairOrderConstant n A κ * D) := by
  by_cases hLzero : L = 0
  · subst L
    have huZero : u = 0 :=
      eq_zero_of_polySupNorm_le_zero u huBound
    simpa [huZero] using
      zero_mem_BoxQuadraticModule n
        (putinarRepairOrderConstant n A κ * D)
  · exact add_two_bound_mem_BoxQuadraticModule_of_degreeLinearRepair_pos
      hn hA hκ1 hκsize hrepair hD huDegree
        (lt_of_le_of_ne hL (Ne.symm hLzero)) huBound


/-! ## Dimension-only public repair interface -/

/-- A canonical-order Putinar repair constant for the n-dimensional cube. -/
def HasPutinarDegreeLinearRepair (Aq : ℕ) : Prop :=
  ∀ (D : ℕ) (u : MvPolynomial (Fin n) ℝ) (L : ℝ),
    1 ≤ D →
    u.totalDegree ≤ D →
    0 ≤ L →
    polySupNorm u ≤ L →
    u + MvPolynomial.C (2 * L) ∈ BoxQuadraticModule n (Aq * D)

/-- The supplied sphere repair and localization multiplier give a cube
degree-linear repair with the explicit composed constant. -/
theorem hasPutinarDegreeLinearRepair_of_degreeLinearRepair
    (hn : 0 < n) (hA : 1 ≤ A) (hκ1 : 1 ≤ κ)
    (hκsize : 6 * (n : ℝ) * constCChebyshev ≤ (κ : ℝ))
    (hrepair : HasDegreeLinearRepair (n := 2 * n + 1) A) :
    HasPutinarDegreeLinearRepair (n := n)
      (putinarRepairOrderConstant n A κ) := by
  intro D u L hD huDegree hL huBound
  exact add_two_bound_mem_BoxQuadraticModule_of_degreeLinearRepair
    hn hA hκ1 hκsize hrepair hD huDegree hL huBound

/-- The concrete sphere polynomial kernels yield a dimension-only canonical
Putinar repair constant. -/
theorem exists_putinarDegreeLinearRepair (hn : 0 < n) :
    ∃ Aq : ℕ, 1 ≤ Aq ∧ HasPutinarDegreeLinearRepair (n := n) Aq := by
  have hs3 : 3 ≤ 2 * n + 1 := by omega
  have hspos : 0 < 2 * n + 1 := by omega
  obtain ⟨A, hA, hK⟩ := spherePolynomialKernelRepair hs3
  have hrepair : HasDegreeLinearRepair (n := 2 * n + 1) A :=
    hasDegreeLinearRepair_of_spherePolynomialKernels hspos
      (sphereRestrictionKernelPrincipal_of_three_le hs3) hK
  obtain ⟨κ, hκ⟩ :=
    exists_nat_gt (max (6 * (n : ℝ) * constCChebyshev) 1)
  have hκ1 : 1 ≤ κ := by
    have hκreal : (1 : ℝ) < κ := (le_max_right _ _).trans_lt hκ
    exact_mod_cast hκreal.le
  have hκsize :
      6 * (n : ℝ) * constCChebyshev ≤ (κ : ℝ) :=
    ((le_max_left _ _).trans_lt hκ).le
  refine ⟨putinarRepairOrderConstant n A κ,
    putinarRepairOrderConstant_one_le n κ hA, ?_⟩
  exact hasPutinarDegreeLinearRepair_of_degreeLinearRepair
    hn hA hκ1 hκsize hrepair


/-- Direct supplied-bound form of the dimension-only repair theorem. -/
theorem exists_putinarRepair (hn : 0 < n) :
    ∃ Aq : ℕ, 1 ≤ Aq ∧
      ∀ (D : ℕ) (u : MvPolynomial (Fin n) ℝ) (L : ℝ),
        1 ≤ D →
        u.totalDegree ≤ D →
        0 ≤ L →
        polySupNorm u ≤ L →
        u + MvPolynomial.C (2 * L) ∈ BoxQuadraticModule n (Aq * D) := by
  simpa only [HasPutinarDegreeLinearRepair] using
    exists_putinarDegreeLinearRepair hn

/-- Exact-sup-norm form of the manuscript repair statement. -/
theorem exists_putinarRepair_supNorm (hn : 0 < n) :
    ∃ Aq : ℕ, 1 ≤ Aq ∧
      ∀ (D : ℕ) (u : MvPolynomial (Fin n) ℝ),
        1 ≤ D →
        u.totalDegree ≤ D →
        u + MvPolynomial.C (2 * polySupNorm u) ∈
          BoxQuadraticModule n (Aq * D) := by
  obtain ⟨Aq, hAq, hrepair⟩ := exists_putinarDegreeLinearRepair hn
  refine ⟨Aq, hAq, ?_⟩
  intro D u hD huDegree
  exact hrepair D u (polySupNorm u) hD huDegree
    (polySupNorm_nonneg u) le_rfl

/-- Pointwise-bound form matching the manuscript statement. -/
theorem exists_putinarRepair_of_pointwiseBound (hn : 0 < n) :
    ∃ Aq : ℕ, 1 ≤ Aq ∧
      ∀ (D : ℕ) (u : MvPolynomial (Fin n) ℝ) (L : ℝ),
        1 ≤ D →
        u.totalDegree ≤ D →
        0 ≤ L →
        (∀ x ∈ Hypercube n, |MvPolynomial.eval x u| ≤ L) →
        u + MvPolynomial.C (2 * L) ∈ BoxQuadraticModule n (Aq * D) := by
  obtain ⟨Aq, hAq, hrepair⟩ := exists_putinarDegreeLinearRepair hn
  refine ⟨Aq, hAq, ?_⟩
  intro D u L hD huDegree hL huBound
  exact hrepair D u L hD huDegree hL
    (polySupNorm_le_of_bound u L huBound)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarApproximationAssembly
section
/-
  Last-mile assembly for quartic Putinar approximations.

  This file deliberately treats the existence of the approximant as an
  input.  It packages the two generic consequences needed by a future
  controlled-root approximation theorem: repair of the signed residual and
  the resulting finite Lasserre value with an O(m^-4) gap.
-/




open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n Aq B m d : ℕ}
variable {h f : MvPolynomial (Fin n) ℝ} {L : ℝ}

/-! ## Approximation input and degree bookkeeping -/

/-- Membership in the canonical truncated quadratic module bounds the total
degree of the represented polynomial.  Here the order is the repository's
total-certificate-degree order, not an SOS-root-degree order. -/
theorem totalDegree_le_of_mem_BoxQuadraticModule
    {p : MvPolynomial (Fin n) ℝ} {r : ℕ}
    (hp : p ∈ BoxQuadraticModule n r) :
    p.totalDegree ≤ r := by
  obtain ⟨σ₀, σ, _, _, hσ₀, hσ, hp⟩ := hp
  rw [hp]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le hσ₀
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ hσ i

/-- The exact approximation datum needed by the assembly argument at scale
`m`: a nonnegative target `h`, a quadratic-module approximant at order
`B * m`, and a cube-sup-norm residual of size at most `L / m^4`.

No existence statement is asserted here.  In particular, a future
controlled-root theorem can construct this record without changing any of
the downstream repair or hierarchy arguments. -/
structure HasQuarticBoxQMApproximationAt
    (h : MvPolynomial (Fin n) ℝ) (B m : ℕ) (L : ℝ) : Prop where
  nonnegative : IsNonnegOn h (Hypercube n)
  approximant_exists :
    ∃ b : MvPolynomial (Fin n) ℝ,
      b ∈ BoxQuadraticModule n (B * m) ∧
        polySupNorm (h - b) ≤ L / (m : ℝ) ^ 4

/-! ## Residual repair -/

/-- A quartic approximant plus the degree-linear Putinar repair yields a
certificate for `h` after adding twice the approximation error.  The output
order `(Aq * B) * m` is linear in the approximation scale and is expressed
in the canonical total-certificate-degree convention. -/
theorem quarticBoxQMApproximation_repaired_mem
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hDegree : h.totalDegree ≤ B * m)
    (happrox : HasQuarticBoxQMApproximationAt h B m L) :
    h + MvPolynomial.C (2 * (L / (m : ℝ) ^ 4)) ∈
      BoxQuadraticModule n ((Aq * B) * m) := by
  obtain ⟨b, hb, herror⟩ := happrox.approximant_exists
  have hBm : 1 ≤ B * m :=
    Nat.mul_pos (show 0 < B by omega) (show 0 < m by omega)
  have hbDegree : b.totalDegree ≤ B * m :=
    totalDegree_le_of_mem_BoxQuadraticModule hb
  have hresidualDegree : (h - b).totalDegree ≤ B * m :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le hDegree hbDegree)
  have herrorNonneg : 0 ≤ L / (m : ℝ) ^ 4 := by positivity
  have hresidual :
      (h - b) + MvPolynomial.C (2 * (L / (m : ℝ) ^ 4)) ∈
        BoxQuadraticModule n (Aq * (B * m)) :=
    hrepair (B * m) (h - b) (L / (m : ℝ) ^ 4)
      hBm hresidualDegree herrorNonneg herror
  have horder : B * m ≤ Aq * (B * m) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (B * m) hAq
  have hbLarge : b ∈ BoxQuadraticModule n (Aq * (B * m)) :=
    BoxQuadraticModule_mono horder hb
  have hadd := BoxQuadraticModule_add hresidual hbLarge
  have hpoly :
      ((h - b) + MvPolynomial.C (2 * (L / (m : ℝ) ^ 4))) + b =
        h + MvPolynomial.C (2 * (L / (m : ℝ) ^ 4)) := by
    ring
  rw [hpoly] at hadd
  simpa only [Nat.mul_assoc] using hadd

/-- Degree-threshold form: it is enough that `m` dominate an advertised
objective degree `d`; the factor `B ≥ 1` then supplies the degree hypothesis
needed by `quarticBoxQMApproximation_repaired_mem`. -/
theorem quarticBoxQMApproximation_repaired_mem_of_degree_le_scale
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hDegree : h.totalDegree ≤ d) (hdm : d ≤ m)
    (happrox : HasQuarticBoxQMApproximationAt h B m L) :
    h + MvPolynomial.C (2 * (L / (m : ℝ) ^ 4)) ∈
      BoxQuadraticModule n ((Aq * B) * m) := by
  apply quarticBoxQMApproximation_repaired_mem
    hAq hrepair hB hm hL ?_ happrox
  exact hDegree.trans <| hdm.trans <| by
    simpa only [one_mul] using Nat.mul_le_mul_right m hB

/-! ## Centering and the hierarchy gap -/

/-- Centered certificate form used directly as a feasible Lasserre value. -/
theorem centered_quarticBoxQMApproximation_feasible
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hfDegree : f.totalDegree ≤ d) (hdm : d ≤ m)
    (happrox : HasQuarticBoxQMApproximationAt
      (f - MvPolynomial.C (polyMin f)) B m L) :
    f - MvPolynomial.C (polyMin f - 2 * (L / (m : ℝ) ^ 4)) ∈
      BoxQuadraticModule n ((Aq * B) * m) := by
  have hcenterDegree :
      (f - MvPolynomial.C (polyMin f)).totalDegree ≤ d :=
    centerAtPolyMin_totalDegree_le_of_le hfDegree
  have hcert := quarticBoxQMApproximation_repaired_mem_of_degree_le_scale
    hAq hrepair hB hm hL hcenterDegree hdm happrox
  convert hcert using 1
  simp only [map_sub]
  ring

/-- Generic quartic hierarchy-gap assembly.  Once an approximation record is
available for the centered objective, the quadratic-module Lasserre bound at
the canonical order `(Aq * B) * m` is a finite real number, lies below the
true cube minimum, and has gap at most `2 * L / m^4`.

The theorem does not claim that the approximation record exists; that is the
remaining controlled-root approximation input. -/
theorem lasserre_bound_box_qm_gap_of_quarticApproximation
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hfDegree : f.totalDegree ≤ d) (hdm : d ≤ m)
    (happrox : HasQuarticBoxQMApproximationAt
      (f - MvPolynomial.C (polyMin f)) B m L) :
    ∃ ℓ : ℝ,
      lasserre_bound_box_qm f ((Aq * B) * m) = (ℓ : WithBot ℝ) ∧
        0 ≤ polyMin f - ℓ ∧
          polyMin f - ℓ ≤ 2 * L / (m : ℝ) ^ 4 := by
  have hfeasible := centered_quarticBoxQMApproximation_feasible
    hAq hrepair hB hm hL hfDegree hdm happrox
  obtain ⟨ℓ, hℓ⟩ :=
    exists_real_lasserre_bound_box_qm_of_feasible
      f ((Aq * B) * m) hfeasible
  have hlower := lasserre_bound_box_qm_ge_feasible
    f ((Aq * B) * m) hfeasible
  have hupper := lasserre_bound_box_qm_le_polyMin
    f ((Aq * B) * m)
  rw [hℓ, WithBot.coe_le_coe] at hlower hupper
  refine ⟨ℓ, hℓ, by linarith, ?_⟩
  have herrorForm :
      2 * L / (m : ℝ) ^ 4 = 2 * (L / (m : ℝ) ^ 4) := by
    ring
  rw [herrorForm]
  linarith

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarApproximationFromWeighted
section
/-
  Assembly of a quartic quadratic-module approximant from the same parity
  roots and their weighted multiplier estimates.

  This is the algebraic/finite-dimensional endpoint of the controlled-root
  analysis.  Its hypotheses deliberately retain the complete weighted
  multiplier `g_(I \ J) * tau_I`; no unweighted multiplier norm is used.
-/




open MvPolynomial Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n N Broot k : ℕ}

@[simp] theorem finiteCircleParityRootWitness_multiplier
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hdegree : ∀ ν, (P ν).totalDegree ≤ Broot * k)
    (I : Finset (Fin n)) :
    boxPreorderingRootMultiplier
        (finiteCircleParityRootWitness P hdegree) I =
      finiteCircleParityMultiplier P I := rfl

/-- Every root retained by the finite parity witness has degree at most the
common paired-polynomial degree budget. -/
theorem finiteCircleParityRootWitness_root_totalDegree_le
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hdegree : ∀ ν, (P ν).totalDegree ≤ Broot * k)
    (I : Finset (Fin n))
    (j : Fin ((finiteCircleParityRootWitness P hdegree).N I)) :
    ((finiteCircleParityRootWitness P hdegree).root I j).totalDegree ≤
      Broot * k := by
  change (circleParityComponent (P j) I).totalDegree ≤ Broot * k
  rcases circleParityComponent_eq_zero_or_totalDegree_add_card_le
      (P j) I with hzero | hweighted
  · rw [hzero]
    exact Nat.zero_le _
  · exact (Nat.le_add_right _ _).trans (hweighted.trans (hdegree j))

/-- Dimension/root-scale constant in the final error after adding the
explicit preordering-to-quadratic-module correction. -/
def putinarWeightedApproximationConstant
    (n Broot : ℕ) (A H : ℝ) : ℝ :=
  A + putinarCorrectionRateConstant n (Broot : ℝ) * H

theorem putinarWeightedApproximationConstant_nonneg
    (n Broot : ℕ) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    0 ≤ putinarWeightedApproximationConstant n Broot A H := by
  unfold putinarWeightedApproximationConstant
  exact add_nonneg hA
    (mul_nonneg (putinarCorrectionRateConstant_nonneg n (Nat.cast_nonneg _)) hH)

/-- Product-circle approximation plus the complete weighted parity estimates
produce a quartic quadratic-module approximant at canonical order linear in
the common root scale.

The output order coefficient is `2 * Broot + 4 * n`: the first summand is
the squared-root order and the second is the explicit localized-product
conversion cost. -/
theorem hasQuarticBoxQMApproximationAt_of_weightedParity
    (h : MvPolynomial (Fin n) ℝ)
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hk : 1 ≤ k)
    (hnonnegative : IsNonnegOn h (Hypercube n))
    (hdegree : ∀ ν, (P ν).totalDegree ≤ Broot * k)
    (A H : ℝ)
    (hcircle : ∀ (z : CubeCircleVar n → ℝ), z ∈ ProductCircle n →
      |MvPolynomial.eval (fun i ↦ z (i, false)) h -
        ∑ ν, (MvPolynomial.eval z (P ν)) ^ 2| ≤ A / (k : ℝ) ^ 4)
    (hweighted : ∀ (x : Fin n → ℝ), x ∈ Hypercube n →
      ∀ I ∈ Finset.univ.powerset, ∀ J ∈ I.powerset,
        2 ≤ J.card →
        MvPolynomial.eval x
            (BoxSemialgebraicGeneratorProd (I \ J) *
              finiteCircleParityMultiplier P I) ≤
          H * ((Broot : ℝ) * (k : ℝ)) ^ (2 * J.card - 4)) :
    HasQuarticBoxQMApproximationAt h (2 * Broot + 4 * n) k
      (putinarWeightedApproximationConstant n Broot A H) := by
  let q := finiteCircleParityPreorderingPolynomial P
  let w := finiteCircleParityRootWitness P hdegree
  let E := putinarConversionCorrection k w
  refine {
    nonnegative := hnonnegative
    approximant_exists := ?_ }
  refine ⟨q + E, ?_, ?_⟩
  · have hmem : q + E ∈
        BoxQuadraticModule n (2 * (Broot * k) + 4 * n * k) := by
      have hpack := w.putinarCorrection_quarticRate
        (finiteCircleParityRootWitness_root_totalDegree_le P hdegree)
        k hk (fun _ ↦ 0) (by
          intro i _hi
          constructor <;> norm_num) H (Broot : ℝ)
        (by
          intro I hI J hJ hJcard
          simpa [w] using
            hweighted (fun _ ↦ 0) (by
              intro i _hi
              constructor <;> norm_num) I hI J hJ hJcard)
      exact hpack.2.2.1
    have horder :
        2 * (Broot * k) + 4 * n * k = (2 * Broot + 4 * n) * k := by
      ring
    simpa [q, E, w, horder] using hmem
  · apply polySupNorm_le_of_bound
    intro x hx
    have hxabs : ∀ i, |x i| ≤ 1 := by
      intro i
      exact abs_le.mpr (hx i (Set.mem_univ i))
    have hq :
        |MvPolynomial.eval x h - MvPolynomial.eval x q| ≤
          A / (k : ℝ) ^ 4 := by
      apply abs_eval_sub_finiteCircleParityPreorderingPolynomial_le
        h P x hxabs
      intro eps
      exact hcircle (signedCirclePoint x eps)
        (signedCirclePoint_mem_productCircle x eps hxabs)
    have hpack := w.putinarCorrection_quarticRate
      (finiteCircleParityRootWitness_root_totalDegree_le P hdegree)
      k hk x hx H (Broot : ℝ)
      (by
        intro I hI J hJ hJcard
        simpa [w] using hweighted x hx I hI J hJ hJcard)
    have hEnonneg : 0 ≤ MvPolynomial.eval x E := by
      simpa [E] using hpack.2.2.2.1
    have hEupper : MvPolynomial.eval x E ≤
        putinarCorrectionRateConstant n (Broot : ℝ) * H /
          (k : ℝ) ^ 4 := by
      simpa [E] using hpack.2.2.2.2
    rw [map_sub, map_add]
    calc
      |MvPolynomial.eval x h -
          (MvPolynomial.eval x q + MvPolynomial.eval x E)| ≤
          |MvPolynomial.eval x h - MvPolynomial.eval x q| +
            |MvPolynomial.eval x E| := by
        calc
          |MvPolynomial.eval x h -
              (MvPolynomial.eval x q + MvPolynomial.eval x E)| =
              |(MvPolynomial.eval x h - MvPolynomial.eval x q) +
                (-MvPolynomial.eval x E)| := by
            congr 1
            ring
          _ ≤ |MvPolynomial.eval x h - MvPolynomial.eval x q| +
              |-MvPolynomial.eval x E| := abs_add_le _ _
          _ = |MvPolynomial.eval x h - MvPolynomial.eval x q| +
              |MvPolynomial.eval x E| := by rw [abs_neg]
      _ ≤ A / (k : ℝ) ^ 4 +
          putinarCorrectionRateConstant n (Broot : ℝ) * H /
            (k : ℝ) ^ 4 := by
        gcongr
        rw [abs_of_nonneg hEnonneg]
        exact hEupper
      _ = putinarWeightedApproximationConstant n Broot A H /
          (k : ℝ) ^ 4 := by
        unfold putinarWeightedApproximationConstant
        ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarApproximationHomogeneity
section
/-
  Homogeneity of the quartic quadratic-module approximation datum.

  The controlled-root construction is naturally normalized by the lifted
  sphere `C^6` norm.  This file isolates the elementary scaling argument so
  that the analytic construction only has to prove the normalized case.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n B m : ℕ} {h : MvPolynomial (Fin n) ℝ} {L M : ℝ}

/-- Scaling a polynomial by a scalar costs at most the absolute value of the
scalar in the cube sup norm. -/
theorem polySupNorm_smul_le (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    polySupNorm (c • p) ≤ |c| * polySupNorm p := by
  apply polySupNorm_le_of_bound
  intro x hx
  have hp := polySupNorm_eval_le p (polySupNorm p) le_rfl x hx
  simpa only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, abs_mul] using
    mul_le_mul_of_nonneg_left hp (abs_nonneg c)

/-- A nonnegative scalar multiple of a quartic quadratic-module approximant
has the same canonical order and the correspondingly scaled error. -/
theorem HasQuarticBoxQMApproximationAt.nonneg_smul
    (happrox : HasQuarticBoxQMApproximationAt h B m L)
    (c : ℝ) (hc : 0 ≤ c) :
    HasQuarticBoxQMApproximationAt (c • h) B m (c * L) := by
  refine {
    nonnegative := ?_
    approximant_exists := ?_ }
  · intro x hx
    simpa only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C] using
      mul_nonneg hc (happrox.nonnegative x hx)
  · obtain ⟨b, hb, herror⟩ := happrox.approximant_exists
    refine ⟨c • b, ?_, ?_⟩
    · simpa only [MvPolynomial.smul_eq_C_mul] using
        BoxQuadraticModule_nonneg_scale c hc hb
    · rw [← smul_sub]
      calc
        polySupNorm (c • (h - b)) ≤ |c| * polySupNorm (h - b) :=
          polySupNorm_smul_le c (h - b)
        _ ≤ c * (L / (m : ℝ) ^ 4) := by
          rw [abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left herror hc
        _ = c * L / (m : ℝ) ^ 4 := by ring

/-- Remove an arbitrary nonnegative normalization factor.  The zero-factor
branch is handled intrinsically from the supplied cube sup-norm bound, so no
nondegeneracy assumption is exposed by downstream theorems. -/
theorem hasQuarticBoxQMApproximationAt_of_normalized
    (hnonnegative : IsNonnegOn h (Hypercube n))
    (hM : 0 ≤ M) (hsup : polySupNorm h ≤ M)
    (hnormalized : M ≠ 0 →
      HasQuarticBoxQMApproximationAt (M⁻¹ • h) B m L) :
    HasQuarticBoxQMApproximationAt h B m (M * L) := by
  by_cases hMzero : M = 0
  · have hzero : h = 0 :=
      eq_zero_of_polySupNorm_le_zero h (hsup.trans_eq hMzero)
    subst h
    refine {
      nonnegative := hnonnegative
      approximant_exists := ⟨0, zero_mem_BoxQuadraticModule n (B * m), ?_⟩ }
    apply polySupNorm_le_of_bound
    simp [hMzero]
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMzero)
    have hscaled := (hnormalized hMzero).nonneg_smul M hMpos.le
    have hpoly : M • (M⁻¹ • h) = h := by
      rw [smul_smul, mul_inv_cancel₀ hMzero, one_smul]
    simpa only [hpoly] using hscaled

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarCubeNormalization
section
/-
  Normalization of cube approximations by the lifted sphere C6 norm.
-/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- The lifted sphere `C^6` norm dominates the cube sup norm. -/
theorem polySupNorm_le_cubeSphereC6Norm {n : ℕ} (hn : 0 < n)
    (h : MvPolynomial (Fin n) ℝ) :
    polySupNorm h ≤ cubeSphereC6Norm n h := by
  rw [← sphereSupNorm_cubeSphereLift hn h]
  exact sphereSupNorm_le_sphereRotNorm (by omega : 0 < 2 * n + 1)
    6 (cubeSphereLift n h)

/-- It is enough to construct the quartic Putinar approximant after dividing
by the lifted sphere `C^6` norm.  The output error is homogeneous in that
norm, with no extra order cost. -/
theorem hasQuarticBoxQMApproximationAt_of_cubeSphereC6Norm_normalized
    {n B m : ℕ} {h : MvPolynomial (Fin n) ℝ} {L : ℝ}
    (hn : 0 < n) (hnonnegative : IsNonnegOn h (Hypercube n))
    (hnormalized : cubeSphereC6Norm n h ≠ 0 →
      HasQuarticBoxQMApproximationAt
        ((cubeSphereC6Norm n h)⁻¹ • h) B m L) :
    HasQuarticBoxQMApproximationAt h B m
      (cubeSphereC6Norm n h * L) := by
  apply hasQuarticBoxQMApproximationAt_of_normalized hnonnegative
    (sphereC6Norm_nonneg (by omega : 0 < 2 * n + 1)
      (cubeSphereLift n h))
    (polySupNorm_le_cubeSphereC6Norm hn h)
  exact hnormalized

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarArbitraryOrder
section
/-
  Conversion from an internal approximation scale to every sufficiently large
  canonical quadratic-module order.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A family of quartic approximants at the linear orders `Aq * B * m`
gives an `O(r⁻⁴)` Putinar hierarchy gap at every sufficiently large
canonical total-certificate-degree order `r`.

The harmless factor `2` in the threshold makes `m = r / (Aq * B)` at least
the required degree/root threshold and bounds the floor loss uniformly. -/
theorem lasserre_bound_box_qm_gap_arbitrary_order
    {n Aq B k₀ d r : ℕ} {f : MvPolynomial (Fin n) ℝ} {L : ℝ}
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hk₀ : 1 ≤ k₀) (hL : 0 ≤ L)
    (hfDegree : f.totalDegree ≤ d)
    (happrox : ∀ m, k₀ ≤ m →
      HasQuarticBoxQMApproximationAt
        (f - MvPolynomial.C (polyMin f)) B m L)
    (hr : 2 * (Aq * B) * max d k₀ ≤ r) :
    ∃ ℓ : ℝ,
      lasserre_bound_box_qm f r = (ℓ : WithBot ℝ) ∧
        0 ≤ polyMin f - ℓ ∧
          polyMin f - ℓ ≤
            2 * (2 * ((Aq * B : ℕ) : ℝ)) ^ 4 * L / (r : ℝ) ^ 4 := by
  let q : ℕ := Aq * B
  let m : ℕ := r / q
  have hq : 1 ≤ q := Nat.mul_le_mul hAq hB
  have hqpos : 0 < q := hq
  have hthreshold : q * max d k₀ ≤ r := by
    calc
      q * max d k₀ ≤ q * max d k₀ + q * max d k₀ :=
        Nat.le_add_right _ _
      _ = 2 * q * max d k₀ := by ring
      _ = 2 * (Aq * B) * max d k₀ := by rfl
      _ ≤ r := hr
  have hmThreshold : max d k₀ ≤ m := by
    apply (Nat.le_div_iff_mul_le hqpos).2
    simpa only [Nat.mul_comm] using hthreshold
  have hdm : d ≤ m := (le_max_left d k₀).trans hmThreshold
  have hk₀m : k₀ ≤ m := (le_max_right d k₀).trans hmThreshold
  have hm : 1 ≤ m := hk₀.trans hk₀m
  have hqm : q * m ≤ r := by
    exact Nat.mul_div_le r q
  have hcertificate := centered_quarticBoxQMApproximation_feasible
    hAq hrepair hB hm hL hfDegree hdm (happrox m hk₀m)
  have hcertificateR :
      f - MvPolynomial.C (polyMin f - 2 * (L / (m : ℝ) ^ 4)) ∈
        BoxQuadraticModule n r := by
    apply BoxQuadraticModule_mono _ hcertificate
    simpa only [q, Nat.mul_assoc] using hqm
  obtain ⟨ℓ, hℓ⟩ :=
    exists_real_lasserre_bound_box_qm_of_feasible f r hcertificateR
  have hlower := lasserre_bound_box_qm_ge_feasible f r hcertificateR
  have hupper := lasserre_bound_box_qm_le_polyMin f r
  rw [hℓ, WithBot.coe_le_coe] at hlower hupper
  refine ⟨ℓ, hℓ, by linarith, ?_⟩
  have hgap : polyMin f - ℓ ≤ 2 * L / (m : ℝ) ^ 4 := by
    have herrorForm :
        2 * L / (m : ℝ) ^ 4 = 2 * (L / (m : ℝ) ^ 4) := by ring
    rw [herrorForm]
    linarith
  apply hgap.trans
  have hrlt : r < q * (m + 1) := by
    simpa only [m] using Nat.lt_mul_div_succ r hqpos
  have hrleNat : r ≤ 2 * q * m := by
    have hq_le_qm : q ≤ q * m := by
      simpa only [mul_one] using Nat.mul_le_mul_left q hm
    apply (Nat.le_of_lt hrlt).trans
    calc
      q * (m + 1) = q * m + q := by ring
      _ ≤ q * m + q * m := Nat.add_le_add_left hq_le_qm _
      _ = 2 * q * m := by ring
  have hrle : (r : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
    exact_mod_cast hrleNat
  have hrposNat : 0 < r := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) hqpos)
      (lt_of_lt_of_le (by omega : 0 < k₀) (le_max_right d k₀))) hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrposNat
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hpow : (r : ℝ) ^ 4 ≤
      (2 * (q : ℝ)) ^ 4 * (m : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r) hrle 4
    calc
      (r : ℝ) ^ 4 ≤ (2 * (q : ℝ) * (m : ℝ)) ^ 4 := this
      _ = (2 * (q : ℝ)) ^ 4 * (m : ℝ) ^ 4 := by ring
  apply (div_le_div_iff₀ (pow_pos hmpos 4) (pow_pos hrpos 4)).2
  have hscaled := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
  dsimp only [q] at hscaled ⊢
  convert! hscaled using 1; ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarNormalizedRate
section
/-
  From normalized quartic cube approximations to the explicit Putinar rate.

  This module is the final quantitative adapter.  Its sole substantive input
  is a normalized approximation family; the controlled-root analysis supplies
  that input in a separate module.
-/




open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Uniform normalized Putinar approximations in a fixed cube dimension.
The order parameter is the repository's canonical total-certificate-degree
order. -/
def HasNormalizedQuarticBoxQMApproximation
    (n B k₀ : ℕ) (L₀ : ℝ) : Prop :=
  ∀ h : MvPolynomial (Fin n) ℝ,
    IsNonnegOn h (Hypercube n) → cubeSphereC6Norm n h ≤ 1 →
      ∀ m, k₀ ≤ m → HasQuarticBoxQMApproximationAt h B m L₀

/-- Homogeneity turns a normalized approximation family into an approximation
for every nonnegative cube polynomial. -/
theorem HasNormalizedQuarticBoxQMApproximation.approximation
    {n B k₀ : ℕ} {L₀ : ℝ} (hn : 0 < n)
    (hfamily : HasNormalizedQuarticBoxQMApproximation n B k₀ L₀)
    (h : MvPolynomial (Fin n) ℝ)
    (hnonnegative : IsNonnegOn h (Hypercube n))
    (m : ℕ) (hm : k₀ ≤ m) :
    HasQuarticBoxQMApproximationAt h B m
      (cubeSphereC6Norm n h * L₀) := by
  apply hasQuarticBoxQMApproximationAt_of_cubeSphereC6Norm_normalized
    hn hnonnegative
  intro hnormNe
  let M : ℝ := cubeSphereC6Norm n h
  have hMnonneg : 0 ≤ M :=
    sphereC6Norm_nonneg (by omega : 0 < 2 * n + 1) (cubeSphereLift n h)
  have hMpos : 0 < M := lt_of_le_of_ne hMnonneg (Ne.symm hnormNe)
  have hnormalizedNonnegative :
      IsNonnegOn (M⁻¹ • h) (Hypercube n) := by
    intro x hx
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
    exact mul_nonneg (inv_nonneg.mpr hMnonneg) (hnonnegative x hx)
  have hlift : cubeSphereLift n (M⁻¹ • h) =
      M⁻¹ • cubeSphereLift n h := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, cubeSphereLift_C]
  have hnormalizedNorm : cubeSphereC6Norm n (M⁻¹ • h) ≤ 1 := by
    unfold cubeSphereC6Norm
    rw [hlift, sphereC6Norm_smul (by omega : 0 < 2 * n + 1),
      abs_of_pos (inv_pos.mpr hMpos)]
    change M⁻¹ * M ≤ 1
    exact le_of_eq (inv_mul_cancel₀ hnormNe)
  exact hfamily (M⁻¹ • h) hnormalizedNonnegative hnormalizedNorm m hm

/-- A normalized quartic approximation family and a degree-linear repair
imply the explicit all-polynomial `O(r⁻⁴)` Putinar hierarchy rate.

The constants `A,c` are fixed before the polynomial, degree bound, and
canonical order, hence depend only on the fixed-dimensional input data. -/
theorem putinarExplicitRate_lasserreGap_of_normalizedApproximation
    {n Aq B k₀ : ℕ} {L₀ : ℝ} (hn : 0 < n)
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hk₀ : 1 ≤ k₀) (hL₀ : 0 < L₀)
    (hfamily : HasNormalizedQuarticBoxQMApproximation n B k₀ L₀) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (p : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        p.totalDegree ≤ d → c * max d 1 ≤ r →
          ∃ ℓ : ℝ,
            lasserre_bound_box_qm p r = (ℓ : WithBot ℝ) ∧
              0 ≤ polyMin p - ℓ ∧
              polyMin p - ℓ ≤
                A * ((max d 1 : ℕ) : ℝ) ^ 6 *
                  (polyMax p - polyMin p) / (r : ℝ) ^ 4 := by
  let q : ℕ := Aq * B
  let A : ℝ :=
    2 * (2 * (q : ℝ)) ^ 4 * L₀ * cubeSphereC6DimensionConstant n
  let c : ℕ := 2 * q * k₀
  have hq : 1 ≤ q := Nat.mul_le_mul hAq hB
  have hA : 0 < A := by
    dsimp only [A]
    exact mul_pos (mul_pos (by positivity) hL₀)
      (cubeSphereC6DimensionConstant_pos n)
  have hc : 0 < c := by
    dsimp only [c]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hq) (by omega)
  refine ⟨A, c, hA, hc, ?_⟩
  intro p d r hpDegree hr
  let e : ℕ := max d 1
  let h : MvPolynomial (Fin n) ℝ :=
    p - MvPolynomial.C (polyMin p)
  let M : ℝ := cubeSphereC6Norm n h
  let L : ℝ := M * L₀
  have hMnonneg : 0 ≤ M := by
    exact sphereC6Norm_nonneg (by omega : 0 < 2 * n + 1)
      (cubeSphereLift n h)
  have hL : 0 ≤ L := mul_nonneg hMnonneg hL₀.le
  have hthresholdCore : max d k₀ ≤ k₀ * e := by
    apply max_le
    · exact (le_max_left d 1).trans <| by
        simpa only [one_mul] using Nat.mul_le_mul_right e hk₀
    · calc
        k₀ = k₀ * 1 := by omega
        _ ≤ k₀ * e := Nat.mul_le_mul_left k₀ (le_max_right d 1)
  have hthreshold : 2 * (Aq * B) * max d k₀ ≤ r := by
    calc
      2 * (Aq * B) * max d k₀ ≤
          2 * (Aq * B) * (k₀ * e) :=
        Nat.mul_le_mul_left (2 * (Aq * B)) hthresholdCore
      _ = c * e := by
        dsimp only [c, q]
        ring
      _ ≤ r := by simpa only [e] using hr
  have hnonnegative : IsNonnegOn h (Hypercube n) := by
    simpa only [h] using centerAtPolyMin_nonnegative p
  have happrox : ∀ m, k₀ ≤ m →
      HasQuarticBoxQMApproximationAt h B m L := by
    intro m hm
    simpa only [L, M] using
      hfamily.approximation hn h hnonnegative m hm
  obtain ⟨ℓ, hℓ, hgapNonneg, hgap⟩ :=
    lasserre_bound_box_qm_gap_arbitrary_order hAq hrepair hB hk₀ hL
      hpDegree happrox hthreshold
  refine ⟨ℓ, hℓ, hgapNonneg, hgap.trans ?_⟩
  have hregularity :
      M ≤ cubeSphereC6DimensionConstant n * (e : ℝ) ^ 6 *
        (polyMax p - polyMin p) := by
    simpa only [M, h, e] using cubeSphereC6Norm_centered_le hn p hpDegree
  have hcoefficient :
      2 * (2 * (((Aq * B : ℕ) : ℝ))) ^ 4 * L ≤
        A * (e : ℝ) ^ 6 * (polyMax p - polyMin p) := by
    calc
      2 * (2 * (((Aq * B : ℕ) : ℝ))) ^ 4 * L =
          2 * (2 * (q : ℝ)) ^ 4 * (M * L₀) := by
        simp only [L, q]
      _ ≤ 2 * (2 * (q : ℝ)) ^ 4 *
          ((cubeSphereC6DimensionConstant n * (e : ℝ) ^ 6 *
            (polyMax p - polyMin p)) * L₀) := by
        gcongr
      _ = A * (e : ℝ) ^ 6 * (polyMax p - polyMin p) := by
        dsimp only [A]
        ring
  exact div_le_div_of_nonneg_right hcoefficient
    (pow_nonneg (Nat.cast_nonneg r) 4)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarControlledAssembly
section
/-
  Assembly of normalized Putinar approximations from controlled sphere roots.

  The single named hypothesis below is exactly the weighted parity estimate.
  This keeps the analytic gate explicit while all algebraic conversion,
  correction, and order bookkeeping remain unconditional.
-/




open MvPolynomial Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Common degree coefficient of the controlled roots after restriction to
the `n` circle blocks. -/
def controlledCircleRootDegreeCoefficient (n : ℕ) : ℕ :=
  2 * (2 * n + 1 + 3)

/-- Canonical quadratic-module order coefficient of the approximation built
from controlled roots and the explicit product-generator correction. -/
def controlledPutinarApproximationOrderCoefficient (n : ℕ) : ℕ :=
  2 * controlledCircleRootDegreeCoefficient n + 4 * n

theorem controlledCircleRootDegreeCoefficient_one_le (n : ℕ) :
    1 ≤ controlledCircleRootDegreeCoefficient n := by
  unfold controlledCircleRootDegreeCoefficient
  omega

theorem controlledPutinarApproximationOrderCoefficient_one_le (n : ℕ) :
    1 ≤ controlledPutinarApproximationOrderCoefficient n := by
  unfold controlledPutinarApproximationOrderCoefficient
  have := controlledCircleRootDegreeCoefficient_one_le n
  omega

/-- The precise remaining analytic estimate on one controlled root package.
It is pointwise, uses the original finite root family, and retains the full
weighted multiplier required by the explicit Putinar correction. -/
def FiniteControlledRootData.HasWeightedParityBound
    {n : ℕ} {C : ℝ} {k : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData
      (2 * n + 1) C k (cubeSphereLift n h)) (H : ℝ) : Prop :=
  ∀ (x : Fin n → ℝ), x ∈ Hypercube n →
    ∀ I ∈ Finset.univ.powerset, ∀ J ∈ I.powerset,
      2 ≤ J.card →
      MvPolynomial.eval x
          (BoxSemialgebraicGeneratorProd (I \ J) *
            finiteCircleParityMultiplier
              data.productCirclePolynomial I) ≤
        H * ((controlledCircleRootDegreeCoefficient n : ℕ) : ℝ) ^
            (2 * J.card - 4) *
          (k : ℝ) ^ (2 * J.card - 4)

/-- Equivalent presentation of the weighted bound with the degree and scale
already combined, matching `hasQuarticBoxQMApproximationAt_of_weightedParity`. -/
theorem FiniteControlledRootData.hasWeightedParityBound_combined
    {n : ℕ} {C : ℝ} {k : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData
      (2 * n + 1) C k (cubeSphereLift n h)) {H : ℝ}
    (hweighted : data.HasWeightedParityBound H)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n)
    (I : Finset (Fin n)) (hI : I ∈ Finset.univ.powerset)
    (J : Finset (Fin n)) (hJ : J ∈ I.powerset) (hJcard : 2 ≤ J.card) :
    MvPolynomial.eval x
        (BoxSemialgebraicGeneratorProd (I \ J) *
          finiteCircleParityMultiplier data.productCirclePolynomial I) ≤
      H * (((controlledCircleRootDegreeCoefficient n : ℕ) : ℝ) *
        (k : ℝ)) ^ (2 * J.card - 4) := by
  calc
    _ ≤ H * ((controlledCircleRootDegreeCoefficient n : ℕ) : ℝ) ^
          (2 * J.card - 4) * (k : ℝ) ^ (2 * J.card - 4) :=
      hweighted x hx I hI J hJ hJcard
    _ = _ := by rw [mul_pow]; ring

/-- The weighted estimate on a controlled root package gives the normalized
quartic quadratic-module approximation at that scale. -/
theorem FiniteControlledRootData.hasQuarticBoxQMApproximationAt
    {n : ℕ} (hn : 0 < n) {C H : ℝ} {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData
      (2 * n + 1) C k (cubeSphereLift n h))
    (hk : 1 ≤ k) (hnonnegative : IsNonnegOn h (Hypercube n))
    (hweighted : data.HasWeightedParityBound H) :
    HasQuarticBoxQMApproximationAt h
      (controlledPutinarApproximationOrderCoefficient n) k
      (putinarWeightedApproximationConstant n
        (controlledCircleRootDegreeCoefficient n) C H) := by
  apply hasQuarticBoxQMApproximationAt_of_weightedParity h
    data.productCirclePolynomial hk hnonnegative
  · intro nu
    exact data.productCirclePolynomial_totalDegree_le nu
  · intro z hz
    exact data.productCircle_square_approximation hn hz
  · intro x hx I hI J hJ hJcard
    exact data.hasWeightedParityBound_combined hweighted
      x hx I hI J hJ hJcard

/-- A uniform weighted estimate for the controlled packages supplied by the
sphere construction is exactly the normalized approximation family required
by the final rate adapters. -/
theorem hasNormalizedQuarticBoxQMApproximation_of_controlledRoots
    {n : ℕ} (hn : 0 < n) {C H : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀)
    (hdata : HasFiniteControlledRootData (2 * n + 1) C k₀)
    (hweighted : ∀ (h : MvPolynomial (Fin n) ℝ),
      IsNonnegOn h (Hypercube n) → cubeSphereC6Norm n h ≤ 1 →
      ∀ k, k₀ ≤ k →
      ∀ data : FiniteControlledRootData
        (2 * n + 1) C k (cubeSphereLift n h),
        data.HasWeightedParityBound H) :
    HasNormalizedQuarticBoxQMApproximation n
      (controlledPutinarApproximationOrderCoefficient n) k₀
      (putinarWeightedApproximationConstant n
        (controlledCircleRootDegreeCoefficient n) C H) := by
  intro h hnonnegative hnorm k hk
  have hliftNonnegative : SphereNonnegative (cubeSphereLift n h) :=
    cubeSphereLift_nonnegative hn hnonnegative
  let data := Classical.choice
    (hdata (cubeSphereLift n h) hliftNonnegative hnorm k hk)
  exact data.hasQuarticBoxQMApproximationAt hn (hk₀.trans hk)
    hnonnegative (hweighted h hnonnegative hnorm k hk data)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarWeightedParityEstimate
section
/-
  From the two-rotation parity seed to the complete weighted multiplier bound.

  This file performs only finite enumeration, vector Bernstein iteration,
  shifted sine removal, and constant bookkeeping.  The analytic construction
  of the two-rotation seed is kept as an explicit input so that its separate
  filter-commutation proof can be reused unchanged.
-/



open MvPolynomial Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Dimension-only loss from continuous sine removal and the scalar
product-circle Bernstein estimate. -/
def controlledWeightedParityDimensionConstant (n : ℕ) : ℝ :=
  144 * (Real.pi / 2) ^ (2 * n) * 10 ^ (2 * n)

theorem controlledWeightedParityDimensionConstant_nonneg (n : ℕ) :
    0 ≤ controlledWeightedParityDimensionConstant n := by
  unfold controlledWeightedParityDimensionConstant
  positivity

/-- A uniform two-rotation square estimate for every Walsh parity projection
implies the complete weighted estimate used by the Putinar conversion.

The finite family is never split into separate scalar suprema.  The remaining
rotations are propagated by the root-count-free vector Bernstein estimate,
and the selected sine factors are removed by the closed-boundary shifted FTC
estimate. -/
theorem FiniteControlledRootData.hasWeightedParityBound_of_paritySeed
    {n : ℕ} {C : ℝ} {k : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData
      (2 * n + 1) C k (cubeSphereLift n h))
    (hseed : ∀ (I : Finset (Fin n)) (a b : Fin n),
      UniformAngularSqBound
        (parityTermAngularDerivativeVector
          data.productCirclePolynomial I) [b, a] (144 * C)) :
    data.HasWeightedParityBound
      (controlledWeightedParityDimensionConstant n * C) := by
  classical
  have hC : 0 ≤ C := by
    have hleft : 0 ≤ (data.atoms.overlapBound : ℝ) *
        data.regular.jetBound ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    nlinarith [data.overlap_jetBound_sq_le]
  intro x hx I _hI J hJI hJcard
  have hJsubset : J ⊆ I := by simpa using hJI
  have hJcardn : J.card ≤ n := by
    simpa using (Finset.card_le_univ J)
  generalize hlist : J.toList = selected
  cases selected with
  | nil =>
      have hzero : J.card = 0 := by
        rw [← Finset.length_toList J, hlist]
        rfl
      omega
  | cons a tail =>
      cases tail with
      | nil =>
          have hone : J.card = 1 := by
            rw [← Finset.length_toList J, hlist]
            rfl
          omega
      | cons b remaining =>
          have hselected : (a :: b :: remaining).toFinset = J := by
            rw [← hlist]
            exact Finset.toList_toFinset J
          have hnodup : (a :: b :: remaining).Nodup := by
            rw [← hlist]
            exact Finset.nodup_toList J
          have hcard : J.card = remaining.length + 2 := by
            rw [← Finset.length_toList J, hlist]
            simp
          have hexp : 2 * J.card - 4 = 2 * remaining.length := by omega
          let B : ℕ := controlledCircleRootDegreeCoefficient n
          let R : ℕ := B * k
          let D : ℝ := 10 * (R : ℝ)
          let Q : Fin data.atoms.N → MvPolynomial (CubeCircleVar n) ℝ :=
            fun nu ↦ pairedPolynomialParityTerm
              (data.productCirclePolynomial nu) I
          have hdegree (nu : Fin data.atoms.N) :
              (Q nu).totalDegree ≤ R := by
            exact (pairedPolynomialParityTerm_totalDegree_le
              (data.productCirclePolynomial nu) I).trans (by
                simpa [R, B, controlledCircleRootDegreeCoefficient] using
                  data.productCirclePolynomial_totalDegree_le nu)
          have hstep :
              ∀ (pref : List (Fin n)) (i : Fin n) {S : ℝ},
                0 ≤ S →
                  UniformAngularSqBound
                    (parityTermAngularDerivativeVector
                      data.productCirclePolynomial I) pref S →
                  UniformAngularSqBound
                    (parityTermAngularDerivativeVector
                      data.productCirclePolynomial I)
                    (i :: pref) (D ^ 2 * S) := by
            have hraw := circlePolynomialAngularDerivativeVector_step
              Q hdegree (productCircleFirstRotationBound R)
              (by positivity : (0 : ℝ) ≤ 10 * (R : ℝ))
            have hfamily :
                parityTermAngularDerivativeVector
                    data.productCirclePolynomial I =
                  (fun is theta ↦ finiteEuclideanVector
                    (fun nu phi ↦ MvPolynomial.eval
                      (cosineSineCirclePoint phi)
                      (iteratedCircleRotationDeriv is (Q nu))) theta) := by
              funext is theta
              rfl
            rw [hfamily]
            simpa [D] using hraw
          have hcore := eval_weightedParitySum_le_of_twoRotationSeed_hypercube
            data.productCirclePolynomial hJsubset a b remaining hselected
            hnodup (D := D) (H := 144 * C) (by positivity)
            (mul_nonneg (by norm_num) hC) (hseed I a b) hstep x hx
          have hpiOne : (1 : ℝ) ≤ Real.pi / 2 := by
            linarith [Real.two_le_pi]
          have hjexp : 2 * (remaining.length + 2) ≤ 2 * n := by
            omega
          have hexpn : 2 * remaining.length ≤ 2 * n := by omega
          have hpiPow :
              (Real.pi / 2) ^ (2 * (remaining.length + 2)) ≤
                (Real.pi / 2) ^ (2 * n) :=
            pow_le_pow_right₀ hpiOne hjexp
          have htenPow :
              (10 : ℝ) ^ (2 * remaining.length) ≤
                (10 : ℝ) ^ (2 * n) :=
            pow_le_pow_right₀ (by norm_num) hexpn
          have hcombined :
              (Real.pi / 2) ^ (2 * (remaining.length + 2)) *
                  (10 : ℝ) ^ (2 * remaining.length) ≤
                (Real.pi / 2) ^ (2 * n) * (10 : ℝ) ^ (2 * n) := by
            calc
              _ ≤ (Real.pi / 2) ^ (2 * n) *
                    (10 : ℝ) ^ (2 * remaining.length) :=
                mul_le_mul_of_nonneg_right hpiPow (by positivity)
              _ ≤ _ :=
                mul_le_mul_of_nonneg_left htenPow (by positivity)
          have hrest : 0 ≤
              ((B : ℝ) ^ (2 * remaining.length) *
                (k : ℝ) ^ (2 * remaining.length)) * (144 * C) := by
            positivity
          have hfinal :
              MvPolynomial.eval x
                  (BoxSemialgebraicGeneratorProd (I \ J) *
                    ∑ nu, (circleParityComponent
                      (data.productCirclePolynomial nu) I) ^ 2) ≤
                (controlledWeightedParityDimensionConstant n * C) *
                  (B : ℝ) ^ (2 * remaining.length) *
                    (k : ℝ) ^ (2 * remaining.length) := by
            calc
              _ ≤ (Real.pi / 2) ^ (2 * (remaining.length + 2)) *
                    (D ^ (2 * remaining.length) * (144 * C)) := hcore
              _ = ((Real.pi / 2) ^ (2 * (remaining.length + 2)) *
                    (10 : ℝ) ^ (2 * remaining.length)) *
                    (((B : ℝ) ^ (2 * remaining.length) *
                      (k : ℝ) ^ (2 * remaining.length)) * (144 * C)) := by
                simp only [D, R, Nat.cast_mul, mul_pow]
                ring
              _ ≤ ((Real.pi / 2) ^ (2 * n) * (10 : ℝ) ^ (2 * n)) *
                    (((B : ℝ) ^ (2 * remaining.length) *
                      (k : ℝ) ^ (2 * remaining.length)) * (144 * C)) :=
                mul_le_mul_of_nonneg_right hcombined hrest
              _ = (controlledWeightedParityDimensionConstant n * C) *
                    (B : ℝ) ^ (2 * remaining.length) *
                      (k : ℝ) ^ (2 * remaining.length) := by
                unfold controlledWeightedParityDimensionConstant
                ring
          simpa [finiteCircleParityMultiplier, B, hexp] using hfinal

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarWeightedParity
section
/-
  The unconditional weighted multiplier estimate for the controlled roots.

  Exact filter/rotation commutation supplies the two-rotation square seed.
  Walsh projection preserves that seed without a root-count loss, and the
  shifted angular argument plus vector Bernstein propagation supplies every
  higher weighted parity multiplier required by the Putinar conversion.
-/



open MvPolynomial Finset Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Every controlled root package satisfies the complete weighted parity
estimate with a constant depending only on the cube dimension and the
package's controlled atom constant `C`. -/
theorem FiniteControlledRootData.controlledWeightedParityBound
    {n : ℕ} (hn : 0 < n) {C : ℝ} {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ}
    (data : FiniteControlledRootData
      (2 * n + 1) C k (cubeSphereLift n h)) :
    data.HasWeightedParityBound
      (controlledWeightedParityDimensionConstant n * C) := by
  apply data.hasWeightedParityBound_of_paritySeed
  intro I a b
  apply uniformAngularSqBound_parityTerm_twoRotation_of_raw
    data.productCirclePolynomial I a b
  intro theta
  exact data.sum_eval_two_circleRotationDeriv_angle_sq_le hn b a theta

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarApproximationCertificateOrder
section
/-
  Arbitrary-order certificate form of quartic Putinar approximation and repair.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Approximation plus degree-linear repair gives a certificate at every
sufficiently large canonical order, not merely at orders in an arithmetic
progression.  The factor `(2*q)^4`, where `q = Aq*B`, absorbs the floor in
`m = r/q`. -/
theorem quarticBoxQMApproximation_certificate_arbitrary_order
    {n Aq B k₀ d r : ℕ} {h : MvPolynomial (Fin n) ℝ} {L : ℝ}
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hk₀ : 1 ≤ k₀) (hL : 0 ≤ L)
    (hDegree : h.totalDegree ≤ d)
    (happrox : ∀ m, k₀ ≤ m →
      HasQuarticBoxQMApproximationAt h B m L)
    (hr : 2 * (Aq * B) * max d k₀ ≤ r) :
    h + MvPolynomial.C
        (2 * (2 * (((Aq * B : ℕ) : ℝ))) ^ 4 * L / (r : ℝ) ^ 4) ∈
      BoxQuadraticModule n r := by
  let q : ℕ := Aq * B
  let m : ℕ := r / q
  let small : ℝ := 2 * (L / (m : ℝ) ^ 4)
  let large : ℝ :=
    2 * (2 * (q : ℝ)) ^ 4 * L / (r : ℝ) ^ 4
  have hq : 1 ≤ q := Nat.mul_le_mul hAq hB
  have hqpos : 0 < q := hq
  have hthreshold : q * max d k₀ ≤ r := by
    calc
      q * max d k₀ ≤ q * max d k₀ + q * max d k₀ :=
        Nat.le_add_right _ _
      _ = 2 * q * max d k₀ := by ring
      _ = 2 * (Aq * B) * max d k₀ := by rfl
      _ ≤ r := hr
  have hmThreshold : max d k₀ ≤ m := by
    apply (Nat.le_div_iff_mul_le hqpos).2
    simpa only [Nat.mul_comm] using hthreshold
  have hdm : d ≤ m := (le_max_left d k₀).trans hmThreshold
  have hk₀m : k₀ ≤ m := (le_max_right d k₀).trans hmThreshold
  have hm : 1 ≤ m := hk₀.trans hk₀m
  have hqm : q * m ≤ r := Nat.mul_div_le r q
  have hsmallCertificate : h + MvPolynomial.C small ∈
      BoxQuadraticModule n (q * m) := by
    have hcert := quarticBoxQMApproximation_repaired_mem_of_degree_le_scale
      hAq hrepair hB hm hL hDegree hdm (happrox m hk₀m)
    simpa only [small, q, Nat.mul_assoc] using hcert
  have hsmallCertificateR : h + MvPolynomial.C small ∈
      BoxQuadraticModule n r :=
    BoxQuadraticModule_mono hqm hsmallCertificate
  have hrlt : r < q * (m + 1) := by
    simpa only [m] using Nat.lt_mul_div_succ r hqpos
  have hq_le_qm : q ≤ q * m := by
    simpa only [mul_one] using Nat.mul_le_mul_left q hm
  have hrleNat : r ≤ 2 * q * m := by
    apply (Nat.le_of_lt hrlt).trans
    calc
      q * (m + 1) = q * m + q := by ring
      _ ≤ q * m + q * m := Nat.add_le_add_left hq_le_qm _
      _ = 2 * q * m := by ring
  have hrposNat : 0 < r := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) hqpos)
      (lt_of_lt_of_le (by omega : 0 < k₀) (le_max_right d k₀))) hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrposNat
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hrle : (r : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
    exact_mod_cast hrleNat
  have hpow : (r : ℝ) ^ 4 ≤
      (2 * (q : ℝ)) ^ 4 * (m : ℝ) ^ 4 := by
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r) hrle 4
    calc
      (r : ℝ) ^ 4 ≤ (2 * (q : ℝ) * (m : ℝ)) ^ 4 := hp
      _ = (2 * (q : ℝ)) ^ 4 * (m : ℝ) ^ 4 := by ring
  have hsmallLarge : small ≤ large := by
    dsimp only [small, large]
    rw [show 2 * (L / (m : ℝ) ^ 4) = 2 * L / (m : ℝ) ^ 4 by ring]
    apply (div_le_div_iff₀ (pow_pos hmpos 4) (pow_pos hrpos 4)).2
    have hscaled := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
    convert! hscaled using 1; ring
  have hconstant : MvPolynomial.C (large - small) ∈
      BoxQuadraticModule n r :=
    nonneg_const_mem_BoxQuadraticModule (sub_nonneg.mpr hsmallLarge) n r
  have hadd := BoxQuadraticModule_add hsmallCertificateR hconstant
  have hpoly :
      (h + MvPolynomial.C small) + MvPolynomial.C (large - small) =
        h + MvPolynomial.C large := by
    simp only [map_sub]
    ring
  rw [hpoly] at hadd
  simpa only [large, q] using hadd

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarNormalizedCertificate
section
/- Explicit certificate form from a normalized Putinar approximation family. -/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Every nonnegative polynomial receives an explicit degree-six,
quartic-order Putinar certificate from a normalized approximation family. -/
theorem putinarExplicitRate_certificate_of_normalizedApproximation
    {n Aq B k₀ : ℕ} {L₀ : ℝ} (hn : 0 < n)
    (hAq : 1 ≤ Aq) (hrepair : HasPutinarDegreeLinearRepair (n := n) Aq)
    (hB : 1 ≤ B) (hk₀ : 1 ≤ k₀) (hL₀ : 0 < L₀)
    (hfamily : HasNormalizedQuarticBoxQMApproximation n B k₀ L₀) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (h : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        h.totalDegree ≤ d → IsNonnegOn h (Hypercube n) →
          c * max d 1 ≤ r →
          h + MvPolynomial.C
              (A * ((max d 1 : ℕ) : ℝ) ^ 6 * polySupNorm h /
                (r : ℝ) ^ 4) ∈
            BoxQuadraticModule n r := by
  let q : ℕ := Aq * B
  let A : ℝ :=
    2 * (2 * (q : ℝ)) ^ 4 * L₀ * cubeSphereC6DimensionConstant n
  let c : ℕ := 2 * q * k₀
  have hq : 1 ≤ q := Nat.mul_le_mul hAq hB
  have hA : 0 < A := by
    dsimp only [A]
    exact mul_pos (mul_pos (by positivity) hL₀)
      (cubeSphereC6DimensionConstant_pos n)
  have hc : 0 < c := by
    dsimp only [c]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hq) (by omega)
  refine ⟨A, c, hA, hc, ?_⟩
  intro h d r hDegree hnonnegative hr
  let e : ℕ := max d 1
  let M : ℝ := cubeSphereC6Norm n h
  let L : ℝ := M * L₀
  let small : ℝ :=
    2 * (2 * (q : ℝ)) ^ 4 * L / (r : ℝ) ^ 4
  let large : ℝ := A * (e : ℝ) ^ 6 * polySupNorm h / (r : ℝ) ^ 4
  have hMnonneg : 0 ≤ M :=
    sphereC6Norm_nonneg (by omega : 0 < 2 * n + 1) (cubeSphereLift n h)
  have hL : 0 ≤ L := mul_nonneg hMnonneg hL₀.le
  have hthresholdCore : max d k₀ ≤ k₀ * e := by
    apply max_le
    · exact (le_max_left d 1).trans <| by
        simpa only [one_mul] using Nat.mul_le_mul_right e hk₀
    · calc
        k₀ = k₀ * 1 := by omega
        _ ≤ k₀ * e := Nat.mul_le_mul_left k₀ (le_max_right d 1)
  have hthreshold : 2 * (Aq * B) * max d k₀ ≤ r := by
    calc
      2 * (Aq * B) * max d k₀ ≤
          2 * (Aq * B) * (k₀ * e) :=
        Nat.mul_le_mul_left (2 * (Aq * B)) hthresholdCore
      _ = c * e := by
        dsimp only [c, q]
        ring
      _ ≤ r := by simpa only [e] using hr
  have happrox : ∀ m, k₀ ≤ m →
      HasQuarticBoxQMApproximationAt h B m L := by
    intro m hm
    simpa only [L, M] using
      hfamily.approximation hn h hnonnegative m hm
  have hbase : h + MvPolynomial.C small ∈ BoxQuadraticModule n r := by
    simpa only [small, q] using
      quarticBoxQMApproximation_certificate_arbitrary_order
        hAq hrepair hB hk₀ hL hDegree happrox hthreshold
  have hdegreeMax : max h.totalDegree 1 ≤ e :=
    max_le (hDegree.trans (le_max_left d 1)) (le_max_right d 1)
  have hdegreePow :
      (((max h.totalDegree 1 : ℕ) : ℝ) ^ 6) ≤ (e : ℝ) ^ 6 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hdegreeMax
  have hregularity :
      M ≤ cubeSphereC6DimensionConstant n * (e : ℝ) ^ 6 *
        polySupNorm h := by
    have hreg := cubeSphereC6Norm_le hn h
    rw [sphereSupNorm_cubeSphereLift hn h] at hreg
    apply hreg.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdegreePow
        (cubeSphereC6DimensionConstant_pos n).le)
      (polySupNorm_nonneg h)
  have hcoefficient :
      2 * (2 * (q : ℝ)) ^ 4 * L ≤
        A * (e : ℝ) ^ 6 * polySupNorm h := by
    calc
      2 * (2 * (q : ℝ)) ^ 4 * L =
          2 * (2 * (q : ℝ)) ^ 4 * (M * L₀) := by rfl
      _ ≤ 2 * (2 * (q : ℝ)) ^ 4 *
          ((cubeSphereC6DimensionConstant n * (e : ℝ) ^ 6 *
            polySupNorm h) * L₀) := by
        gcongr
      _ = A * (e : ℝ) ^ 6 * polySupNorm h := by
        dsimp only [A]
        ring
  have hsmallLarge : small ≤ large := by
    dsimp only [small, large]
    exact div_le_div_of_nonneg_right hcoefficient
      (pow_nonneg (Nat.cast_nonneg r) 4)
  have hconstant : MvPolynomial.C (large - small) ∈
      BoxQuadraticModule n r :=
    nonneg_const_mem_BoxQuadraticModule (sub_nonneg.mpr hsmallLarge) n r
  have hadd := BoxQuadraticModule_add hbase hconstant
  have hpoly :
      (h + MvPolynomial.C small) + MvPolynomial.C (large - small) =
        h + MvPolynomial.C large := by
    simp only [map_sub]
    ring
  rw [hpoly] at hadd
  simpa only [large, e] using hadd

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarConcreteEndpoint
section
/-
  Concrete assembly of the general Putinar endpoint.

  All algebraic, approximation, normalization, repair, and canonical-order
  bookkeeping is unconditional.  The sole remaining input is the uniform
  weighted parity estimate for the controlled roots constructed in
  `ControlledRoots`.
-/




open MvPolynomial Finset Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- The remaining analytic statement, isolated at the exact interface used
by the concrete Putinar assembly.

For every dimension-only controlled-root package supplied by the existing
sphere construction, it asks for one nonnegative constant, uniform in the
normalized nonnegative polynomial, scale, and chosen controlled root data.
The constant may depend on the fixed dimension and on the root-construction
constant `C`, but never on the polynomial, scale, or number of retained
roots. -/
def HasUniformControlledWeightedParityBound (n : ℕ) : Prop :=
  ∀ (C : ℝ) (k₀ : ℕ), 0 < C → 1 ≤ k₀ →
    HasFiniteControlledRootData (2 * n + 1) C k₀ →
      ∃ H : ℝ, 0 ≤ H ∧
        ∀ (h : MvPolynomial (Fin n) ℝ),
          IsNonnegOn h (Hypercube n) → cubeSphereC6Norm n h ≤ 1 →
            ∀ k, k₀ ≤ k →
              ∀ data : FiniteControlledRootData
                (2 * n + 1) C k (cubeSphereLift n h),
                data.HasWeightedParityBound H

/-- A rootwise estimate proportional to the controlled-root error constant
is a convenient sufficient form of the remaining analytic statement.  This
is the form naturally produced by the overlap/jet budget in
`FiniteControlledRootData`. -/
theorem hasUniformControlledWeightedParityBound_of_mul_controlledConstant
    {n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ {C : ℝ} {k : ℕ} {h : MvPolynomial (Fin n) ℝ},
      ∀ data : FiniteControlledRootData
        (2 * n + 1) C k (cubeSphereLift n h),
        data.HasWeightedParityBound (K * C)) :
    HasUniformControlledWeightedParityBound n := by
  intro C k₀ hC _hk₀ _hdata
  refine ⟨K * C, mul_nonneg hK hC.le, ?_⟩
  intro h _hnonnegative _hnorm k _hk data
  exact hbound data

/-- The controlled-root existence theorem and the weighted parity estimate
produce all parameters of the normalized quartic quadratic-module
approximation family. -/
theorem exists_normalizedQuarticBoxQMApproximation_of_controlledRoots
    {n : ℕ} (hn : 0 < n)
    (hweighted : HasUniformControlledWeightedParityBound n) :
    ∃ (B k₀ : ℕ) (L₀ : ℝ),
      1 ≤ B ∧ 1 ≤ k₀ ∧ 0 < L₀ ∧
        HasNormalizedQuarticBoxQMApproximation n B k₀ L₀ := by
  obtain ⟨C, k₀, hC, hk₀, hdata⟩ :=
    finiteControlledRootData (n := 2 * n + 1) (by omega)
  obtain ⟨H, hH, hparity⟩ := hweighted C k₀ hC hk₀ hdata
  let B : ℕ := controlledPutinarApproximationOrderCoefficient n
  let L₀ : ℝ := putinarWeightedApproximationConstant n
    (controlledCircleRootDegreeCoefficient n) C H
  have hB : 1 ≤ B := by
    exact controlledPutinarApproximationOrderCoefficient_one_le n
  have hL₀ : 0 < L₀ := by
    dsimp only [L₀, putinarWeightedApproximationConstant]
    have hcorrection : 0 ≤
        putinarCorrectionRateConstant n
          (controlledCircleRootDegreeCoefficient n : ℝ) * H :=
      mul_nonneg
        (putinarCorrectionRateConstant_nonneg n (Nat.cast_nonneg _)) hH
    linarith
  refine ⟨B, k₀, L₀, hB, hk₀, hL₀, ?_⟩
  dsimp only [B, L₀]
  exact hasNormalizedQuarticBoxQMApproximation_of_controlledRoots
    hn hk₀ hdata hparity

/-- Conditional only on the named weighted-parity analytic statement, every
nonnegative polynomial on the cube has a canonical Putinar certificate with
the explicit all-polynomial `O(r⁻⁴)` error and degree-six dependence. -/
theorem putinarExplicitRate_certificate_of_controlledRoots
    {n : ℕ} (hn : 0 < n)
    (hweighted : HasUniformControlledWeightedParityBound n) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (h : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        h.totalDegree ≤ d → IsNonnegOn h (Hypercube n) →
          c * max d 1 ≤ r →
          h + MvPolynomial.C
              (A * ((max d 1 : ℕ) : ℝ) ^ 6 * polySupNorm h /
                (r : ℝ) ^ 4) ∈
            BoxQuadraticModule n r := by
  obtain ⟨B, k₀, L₀, hB, hk₀, hL₀, hfamily⟩ :=
    exists_normalizedQuarticBoxQMApproximation_of_controlledRoots hn hweighted
  obtain ⟨Aq, hAq, hrepair⟩ := exists_putinarDegreeLinearRepair hn
  exact putinarExplicitRate_certificate_of_normalizedApproximation
    hn hAq hrepair hB hk₀ hL₀ hfamily

/-- Conditional only on the named weighted-parity analytic statement, the
canonical Putinar/Lasserre lower bound has the general cube `O(r⁻⁴)` rate.
The quantified constants are fixed before the polynomial, its degree bound,
and the hierarchy order. -/
theorem putinarExplicitRate_lasserreGap_of_controlledRoots
    {n : ℕ} (hn : 0 < n)
    (hweighted : HasUniformControlledWeightedParityBound n) :
    ∃ (A : ℝ) (c : ℕ),
      0 < A ∧ 0 < c ∧
      ∀ (p : MvPolynomial (Fin n) ℝ) (d r : ℕ),
        p.totalDegree ≤ d → c * max d 1 ≤ r →
          ∃ ℓ : ℝ,
            lasserre_bound_box_qm p r = (ℓ : WithBot ℝ) ∧
              0 ≤ polyMin p - ℓ ∧
              polyMin p - ℓ ≤
                A * ((max d 1 : ℕ) : ℝ) ^ 6 *
                  (polyMax p - polyMin p) / (r : ℝ) ^ 4 := by
  obtain ⟨B, k₀, L₀, hB, hk₀, hL₀, hfamily⟩ :=
    exists_normalizedQuarticBoxQMApproximation_of_controlledRoots hn hweighted
  obtain ⟨Aq, hAq, hrepair⟩ := exists_putinarDegreeLinearRepair hn
  exact putinarExplicitRate_lasserreGap_of_normalizedApproximation
    hn hAq hrepair hB hk₀ hL₀ hfamily

end QuarticConvergence
end OptimalConvergenceRates

end
end
