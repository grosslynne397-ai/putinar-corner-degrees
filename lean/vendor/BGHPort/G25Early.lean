-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import OptimalConvergenceRates.BasicNotions.BoxCones
import OptimalConvergenceRates.BasicNotions.SOSVector
import Mathlib.Topology.Algebra.Polynomial

import BGHPort.G24Early
import BGHPort.G16
-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.ParityReduction
section
/-
  Monomial-by-monomial parity reduction on the product of unit circles.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-- The `i`-th circle relation solved for the square of its second coordinate. -/
def circleGenerator (i : Fin n) : MvPolynomial (CubeCircleVar n) ℝ :=
  1 - X (i, false) ^ 2

@[simp] theorem eval_circleGenerator {z : CubeCircleVar n → ℝ}
    (hz : z ∈ ProductCircle n) (i : Fin n) :
    MvPolynomial.eval z (circleGenerator i) = z (i, true) ^ 2 := by
  simp only [circleGenerator, map_sub, map_one, map_pow, eval_X]
  nlinarith [hz i]

/-- Reduce one variable power by replacing every even power of `y_i` by a power of
`1 - x_i^2`, retaining only the parity power of `y_i`. -/
def circleReducedFactor (ib : CubeCircleVar n) (e : ℕ) :
    MvPolynomial (CubeCircleVar n) ℝ :=
  match ib with
  | (i, false) => X (i, false) ^ e
  | (i, true) => X (i, true) ^ (e % 2) * circleGenerator i ^ (e / 2)

/-- The parity reduction of a coefficient-free monomial. -/
def circleReduceMonomial (s : CubeCircleVar n →₀ ℕ) :
    MvPolynomial (CubeCircleVar n) ℝ :=
  s.prod circleReducedFactor

theorem eval_circleReducedFactor {z : CubeCircleVar n → ℝ}
    (hz : z ∈ ProductCircle n) (ib : CubeCircleVar n) (e : ℕ) :
    MvPolynomial.eval z (circleReducedFactor ib e) = z ib ^ e := by
  rcases ib with ⟨i, b⟩
  cases b with
  | false => simp [circleReducedFactor]
  | true =>
      simp only [circleReducedFactor, map_mul, map_pow, eval_X, eval_circleGenerator hz]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

/-- Parity reduction preserves the value of every monomial on the product of circles. -/
theorem eval_circleReduceMonomial {z : CubeCircleVar n → ℝ}
    (hz : z ∈ ProductCircle n) (s : CubeCircleVar n →₀ ℕ) :
    MvPolynomial.eval z (circleReduceMonomial s) = s.prod fun ib e ↦ z ib ^ e := by
  classical
  unfold circleReduceMonomial
  simp only [Finsupp.prod, map_prod]
  apply Finset.prod_congr rfl
  intro ib hib
  exact eval_circleReducedFactor hz ib (s ib)

/-- Reduce every monomial of a polynomial to first degree in each second coordinate. -/
def circleParityReduce (P : MvPolynomial (CubeCircleVar n) ℝ) :
    MvPolynomial (CubeCircleVar n) ℝ :=
  ∑ s ∈ P.support, MvPolynomial.C (MvPolynomial.coeff s P) * circleReduceMonomial s

/-- The parity-reduced polynomial agrees with the original one on the product of circles. -/
theorem eval_circleParityReduce {z : CubeCircleVar n → ℝ}
    (hz : z ∈ ProductCircle n) (P : MvPolynomial (CubeCircleVar n) ℝ) :
    MvPolynomial.eval z (circleParityReduce P) = MvPolynomial.eval z P := by
  classical
  calc
    MvPolynomial.eval z (circleParityReduce P) =
        ∑ s ∈ P.support,
          MvPolynomial.eval z (MvPolynomial.monomial s (MvPolynomial.coeff s P)) := by
      change MvPolynomial.eval z
        (∑ s ∈ P.support,
          MvPolynomial.C (MvPolynomial.coeff s P) * circleReduceMonomial s) = _
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [map_mul, eval_C, eval_circleReduceMonomial hz]
      simp only [eval_monomial]
    _ = MvPolynomial.eval z P := by
      rw [← map_sum]
      exact congrArg (MvPolynomial.eval z) (P.as_sum).symm

/-- A reduced factor has no larger total degree than the power it replaces. -/
theorem circleReducedFactor_totalDegree_le (ib : CubeCircleVar n) (e : ℕ) :
    (circleReducedFactor ib e).totalDegree ≤ e := by
  rcases ib with ⟨i, b⟩
  cases b with
  | false =>
      simp [circleReducedFactor]
  | true =>
      have hg : (circleGenerator i).totalDegree ≤ 2 := by
        unfold circleGenerator
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by simp) (by simp))
      calc
        (circleReducedFactor ((i, true) : CubeCircleVar n) e).totalDegree ≤
            (X (i, true) ^ (e % 2) : MvPolynomial (CubeCircleVar n) ℝ).totalDegree +
              (circleGenerator i ^ (e / 2)).totalDegree := by
          exact MvPolynomial.totalDegree_mul _ _
        _ ≤ (e % 2) + (e / 2) * 2 := by
          exact Nat.add_le_add
            (by simp)
            ((MvPolynomial.totalDegree_pow _ _).trans
              (Nat.mul_le_mul_left (e / 2) hg))
        _ = e := by
          rw [Nat.mul_comm (e / 2) 2]
          exact Nat.mod_add_div e 2

/-- The reduced coefficient-free monomial has degree at most its original exponent sum. -/
theorem circleReduceMonomial_totalDegree_le (s : CubeCircleVar n →₀ ℕ) :
    (circleReduceMonomial s).totalDegree ≤ s.sum fun _ e ↦ e := by
  classical
  unfold circleReduceMonomial
  calc
    (s.prod circleReducedFactor).totalDegree ≤
        ∑ ib ∈ s.support, (circleReducedFactor ib (s ib)).totalDegree := by
      simp only [Finsupp.prod]
      exact MvPolynomial.totalDegree_finsetProd s.support _
    _ ≤ ∑ ib ∈ s.support, s ib := by
      exact Finset.sum_le_sum fun ib _ ↦ circleReducedFactor_totalDegree_le ib (s ib)
    _ = s.sum fun _ e ↦ e := by
      simp only [Finsupp.sum]

/-- Parity reduction does not increase total degree. -/
theorem circleParityReduce_totalDegree_le (P : MvPolynomial (CubeCircleVar n) ℝ) :
    (circleParityReduce P).totalDegree ≤ P.totalDegree := by
  classical
  unfold circleParityReduce
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  calc
    (MvPolynomial.C (MvPolynomial.coeff s P) * circleReduceMonomial s).totalDegree ≤
        (MvPolynomial.C (MvPolynomial.coeff s P) :
          MvPolynomial (CubeCircleVar n) ℝ).totalDegree +
          (circleReduceMonomial s).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + s.sum (fun _ e ↦ e) := by
      exact Nat.add_le_add (by simp) (circleReduceMonomial_totalDegree_le s)
    _ ≤ P.totalDegree := by
      simpa only [zero_add] using MvPolynomial.le_totalDegree hs

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.ParityComponents
section
/-
  Cube-polynomial components of the product-circle parity normal form.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-- The set of second coordinates which occur to odd exponent in a monomial. -/
def circleMonomialParity (s : CubeCircleVar n →₀ ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s (i, true) % 2 = 1

/-- The amount of a monomial exponent retained in its squarefree second-coordinate part. -/
def circleParityWeight (ib : CubeCircleVar n) (e : ℕ) : ℕ :=
  match ib with
  | (_, false) => 0
  | (_, true) => e % 2

/-- The first-coordinate polynomial left after removing the squarefree second-coordinate
factor from a parity-reduced factor. -/
def cubeReducedFactor (ib : CubeCircleVar n) (e : ℕ) : MvPolynomial (Fin n) ℝ :=
  match ib with
  | (i, false) => X i ^ e
  | (i, true) => (1 - X i ^ 2) ^ (e / 2)

/-- The first-coordinate part of a parity-reduced monomial. -/
def cubeReducedMonomial (s : CubeCircleVar n →₀ ℕ) : MvPolynomial (Fin n) ℝ :=
  s.prod cubeReducedFactor

/-- The scalar second-coordinate factor belonging to one original variable power. -/
def circleParityScalar (z : CubeCircleVar n → ℝ) (ib : CubeCircleVar n) (e : ℕ) : ℝ :=
  match ib with
  | (_, false) => 1
  | (i, true) => z (i, true) ^ (e % 2)

private theorem pow_mod_two (a : ℝ) (e : ℕ) :
    a ^ (e % 2) = if e % 2 = 1 then a else 1 := by
  have hmod : e % 2 = 0 ∨ e % 2 = 1 := by omega
  rcases hmod with hmod | hmod <;> simp [hmod]

/-- The parity weights sum to the cardinality of the odd second-coordinate set. -/
theorem sum_circleParityWeight (s : CubeCircleVar n →₀ ℕ) :
    ∑ ib : CubeCircleVar n, circleParityWeight ib (s ib) =
      (circleMonomialParity s).card := by
  classical
  simp only [circleParityWeight, Fintype.sum_prod_type, Fintype.sum_bool]
  calc
    (∑ i : Fin n, s (i, true) % 2) =
        ∑ i : Fin n, if s (i, true) % 2 = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hmod : s (i, true) % 2 = 0 ∨ s (i, true) % 2 = 1 := by omega
      rcases hmod with hmod | hmod <;> simp [hmod]
    _ = (circleMonomialParity s).card := by
      simp [circleMonomialParity]

/-- The scalar factors in a reduced monomial are exactly the product indexed by its parity
set. -/
theorem prod_circleParityScalar (z : CubeCircleVar n → ℝ)
    (s : CubeCircleVar n →₀ ℕ) :
    s.prod (circleParityScalar z) = ∏ i ∈ circleMonomialParity s, z (i, true) := by
  classical
  rw [s.prod_fintype]
  · simp only [circleParityScalar, Fintype.prod_prod_type, Fintype.prod_bool, mul_one,
      pow_mod_two, circleMonomialParity]
    rw [Finset.prod_filter]
  · intro ib
    rcases ib with ⟨i, b⟩
    cases b <;> simp [circleParityScalar]

/-- Removing the parity variable from one reduced factor accounts for its evaluation exactly. -/
theorem eval_circleReducedFactor_eq_cube_mul_parity
    (z : CubeCircleVar n → ℝ) (ib : CubeCircleVar n) (e : ℕ) :
    MvPolynomial.eval z (circleReducedFactor ib e) =
      MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedFactor ib e) *
        circleParityScalar z ib e := by
  rcases ib with ⟨i, b⟩
  cases b <;>
    simp [circleReducedFactor, cubeReducedFactor, circleParityScalar, circleGenerator,
      mul_comm]

/-- Pointwise factorization of a reduced monomial into a cube polynomial and its squarefree
second-coordinate monomial. -/
theorem eval_circleReduceMonomial_eq_cube_mul_parity
    (z : CubeCircleVar n → ℝ) (s : CubeCircleVar n →₀ ℕ) :
    MvPolynomial.eval z (circleReduceMonomial s) =
      MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedMonomial s) *
        ∏ i ∈ circleMonomialParity s, z (i, true) := by
  classical
  simp only [circleReduceMonomial, cubeReducedMonomial, Finsupp.prod, map_prod]
  calc
    ∏ x ∈ s.support, MvPolynomial.eval z (circleReducedFactor x (s x)) =
        ∏ x ∈ s.support,
          (MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedFactor x (s x)) *
            circleParityScalar z x (s x)) := by
      apply Finset.prod_congr rfl
      intro ib _
      exact eval_circleReducedFactor_eq_cube_mul_parity z ib (s ib)
    _ = (∏ x ∈ s.support,
          MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedFactor x (s x))) *
        ∏ x ∈ s.support, circleParityScalar z x (s x) := by
      exact Finset.prod_mul_distrib
    _ = (∏ x ∈ s.support,
          MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedFactor x (s x))) *
        ∏ i ∈ circleMonomialParity s, z (i, true) := by
      rw [← Finsupp.prod, prod_circleParityScalar]

/-- The weighted degree of the cube part plus the size of its parity set is no larger than
the degree of the original monomial. -/
theorem cubeReducedFactor_totalDegree_add_weight_le
    (ib : CubeCircleVar n) (e : ℕ) :
    (cubeReducedFactor ib e).totalDegree + circleParityWeight ib e ≤ e := by
  rcases ib with ⟨i, b⟩
  cases b with
  | false =>
      simp [cubeReducedFactor, circleParityWeight]
  | true =>
      have hg : ((1 : MvPolynomial (Fin n) ℝ) - X i ^ 2).totalDegree ≤ 2 := by
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by simp) (by simp))
      have hp : (((1 : MvPolynomial (Fin n) ℝ) - X i ^ 2) ^ (e / 2)).totalDegree ≤
          (e / 2) * 2 :=
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (e / 2) hg)
      simp only [cubeReducedFactor, circleParityWeight]
      omega

/-- Weighted total-degree ledger for the cube part of a reduced monomial. -/
theorem cubeReducedMonomial_totalDegree_add_card_le
    (s : CubeCircleVar n →₀ ℕ) :
    (cubeReducedMonomial s).totalDegree + (circleMonomialParity s).card ≤
      s.sum fun _ e ↦ e := by
  classical
  have hzero : ∀ ib : CubeCircleVar n, cubeReducedFactor ib 0 = 1 := by
    intro ib
    rcases ib with ⟨i, b⟩
    cases b <;> simp [cubeReducedFactor]
  have hprod : (cubeReducedMonomial s).totalDegree ≤
      ∑ ib : CubeCircleVar n, (cubeReducedFactor ib (s ib)).totalDegree := by
    unfold cubeReducedMonomial
    rw [s.prod_fintype cubeReducedFactor hzero]
    exact MvPolynomial.totalDegree_finsetProd Finset.univ _
  calc
    (cubeReducedMonomial s).totalDegree + (circleMonomialParity s).card ≤
        (∑ ib : CubeCircleVar n, (cubeReducedFactor ib (s ib)).totalDegree) +
          (circleMonomialParity s).card := Nat.add_le_add_right hprod _
    _ = ∑ ib : CubeCircleVar n,
          ((cubeReducedFactor ib (s ib)).totalDegree + circleParityWeight ib (s ib)) := by
      rw [← sum_circleParityWeight s, Finset.sum_add_distrib]
    _ ≤ ∑ ib : CubeCircleVar n, s ib := by
      exact Finset.sum_le_sum fun ib _ ↦
        cubeReducedFactor_totalDegree_add_weight_le ib (s ib)
    _ = s.sum fun _ e ↦ e := by
      rw [s.sum_fintype]
      simp

/-- The cube coefficient of the parity monomial indexed by `J`. -/
def circleParityComponent (P : MvPolynomial (CubeCircleVar n) ℝ) (J : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ P.support.filter (fun s ↦ circleMonomialParity s = J),
    MvPolynomial.C (MvPolynomial.coeff s P) * cubeReducedMonomial s

/-- Each parity component has the canonical weighted degree inherited from the original
polynomial. -/
theorem circleParityComponent_eq_zero_or_totalDegree_add_card_le
    (P : MvPolynomial (CubeCircleVar n) ℝ) (J : Finset (Fin n)) :
    circleParityComponent P J = 0 ∨
      (circleParityComponent P J).totalDegree + J.card ≤ P.totalDegree := by
  classical
  let T := P.support.filter fun s ↦ circleMonomialParity s = J
  by_cases hT : T = ∅
  · left
    simp [circleParityComponent, T, hT]
  · right
    have hterm (s : CubeCircleVar n →₀ ℕ) (hs : s ∈ T) :
        (MvPolynomial.C (MvPolynomial.coeff s P) * cubeReducedMonomial s).totalDegree ≤
          P.totalDegree - J.card := by
      have hs' := Finset.mem_filter.mp hs
      have hcoeff :
          (MvPolynomial.C (MvPolynomial.coeff s P) * cubeReducedMonomial s).totalDegree ≤
            (cubeReducedMonomial s).totalDegree := by
        calc
          (MvPolynomial.C (MvPolynomial.coeff s P) * cubeReducedMonomial s).totalDegree ≤
              (MvPolynomial.C (MvPolynomial.coeff s P) :
                MvPolynomial (Fin n) ℝ).totalDegree +
                (cubeReducedMonomial s).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ = (cubeReducedMonomial s).totalDegree := by simp
      have hweighted :
          (cubeReducedMonomial s).totalDegree + J.card ≤ P.totalDegree := by
        calc
          (cubeReducedMonomial s).totalDegree + J.card =
              (cubeReducedMonomial s).totalDegree + (circleMonomialParity s).card := by
            rw [hs'.2]
          _ ≤ s.sum (fun _ e ↦ e) := cubeReducedMonomial_totalDegree_add_card_le s
          _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs'.1
      omega
    have hcomponent : (circleParityComponent P J).totalDegree ≤
        P.totalDegree - J.card := by
      unfold circleParityComponent
      exact MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ hterm s hs
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    have hs' := Finset.mem_filter.mp hs
    have hJ : J.card ≤ P.totalDegree := by
      have := cubeReducedMonomial_totalDegree_add_card_le s
      rw [hs'.2] at this
      exact (Nat.le_add_left J.card (cubeReducedMonomial s).totalDegree).trans
        (this.trans (MvPolynomial.le_totalDegree hs'.1))
    omega

/-- Evaluation of the parity normal form grouped into cube-polynomial components. This identity
is pointwise on all paired coordinates, hence in particular on `ProductCircle n`. -/
theorem eval_circleParityReduce_eq_sum_components
    (P : MvPolynomial (CubeCircleVar n) ℝ) (z : CubeCircleVar n → ℝ) :
    MvPolynomial.eval z (circleParityReduce P) =
      ∑ J ∈ Finset.univ.powerset,
        MvPolynomial.eval (fun i ↦ z (i, false)) (circleParityComponent P J) *
          ∏ i ∈ J, z (i, true) := by
  classical
  let parity : (CubeCircleVar n →₀ ℕ) → Finset (Fin n) := circleMonomialParity
  have hmaps : ∀ s ∈ P.support,
      parity s ∈ (Finset.univ : Finset (Fin n)).powerset := by
    intro s _
    simp [parity]
  calc
    MvPolynomial.eval z (circleParityReduce P) =
        ∑ s ∈ P.support,
          MvPolynomial.coeff s P *
            (MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedMonomial s) *
              ∏ i ∈ circleMonomialParity s, z (i, true)) := by
      change MvPolynomial.eval z
        (∑ s ∈ P.support,
          MvPolynomial.C (MvPolynomial.coeff s P) * circleReduceMonomial s) = _
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [map_mul, eval_C, eval_circleReduceMonomial_eq_cube_mul_parity]
    _ = ∑ J ∈ Finset.univ.powerset,
        ∑ s ∈ P.support.filter (fun s ↦ parity s = J),
          MvPolynomial.coeff s P *
            (MvPolynomial.eval (fun i ↦ z (i, false)) (cubeReducedMonomial s) *
              ∏ i ∈ J, z (i, true)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro s hs
      have hparity : parity s = J := (Finset.mem_filter.mp hs).2
      rw [← hparity]
    _ = ∑ J ∈ Finset.univ.powerset,
        MvPolynomial.eval (fun i ↦ z (i, false)) (circleParityComponent P J) *
          ∏ i ∈ J, z (i, true) := by
      apply Finset.sum_congr rfl
      intro J _
      simp only [circleParityComponent, map_sum, map_mul, eval_C, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- On the product of circles, the component expansion evaluates the original polynomial. -/
theorem eval_eq_sum_circleParityComponents {z : CubeCircleVar n → ℝ}
    (hz : z ∈ ProductCircle n) (P : MvPolynomial (CubeCircleVar n) ℝ) :
    MvPolynomial.eval z P =
      ∑ J ∈ Finset.univ.powerset,
        MvPolynomial.eval (fun i ↦ z (i, false)) (circleParityComponent P J) *
          ∏ i ∈ J, z (i, true) := by
  rw [← eval_circleParityReduce hz]
  exact eval_circleParityReduce_eq_sum_components P z

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SignOrthogonality
section
/-
  Walsh-sign orthogonality for the parity components on a product of circles.
-/


open Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-- The two signs attached to the two Boolean values. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem boolSign_false : boolSign false = 1 := rfl

@[simp] theorem boolSign_true : boolSign true = -1 := rfl

@[simp] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- The Walsh character corresponding to a set of second coordinates. -/
def cubeSignCharacter (eps : Fin n → Bool) (J : Finset (Fin n)) : ℝ :=
  ∏ i : Fin n, if i ∈ J then boolSign (eps i) else 1

@[simp] theorem cubeSignCharacter_empty (eps : Fin n → Bool) :
    cubeSignCharacter eps ∅ = 1 := by
  simp [cubeSignCharacter]

/-- Multiplying two Walsh characters corresponds to symmetric difference.
The pointwise formulation is the one used in the orthogonality proof. -/
theorem cubeSignCharacter_mul (eps : Fin n → Bool)
    (J K : Finset (Fin n)) :
    cubeSignCharacter eps J * cubeSignCharacter eps K =
      ∏ i : Fin n,
        ((if i ∈ J then boolSign (eps i) else 1) *
          (if i ∈ K then boolSign (eps i) else 1)) := by
  simp only [cubeSignCharacter, Finset.prod_mul_distrib]

/-- Distinct Walsh characters are orthogonal under the uniform sum over signs. -/
theorem sum_cubeSignCharacter_mul (J K : Finset (Fin n)) :
    ∑ eps : Fin n → Bool, cubeSignCharacter eps J * cubeSignCharacter eps K =
      if J = K then (2 : ℝ) ^ n else 0 := by
  classical
  rw [show (∑ eps : Fin n → Bool,
      cubeSignCharacter eps J * cubeSignCharacter eps K) =
      ∏ i : Fin n, ∑ b : Bool,
        ((if i ∈ J then boolSign b else 1) *
          (if i ∈ K then boolSign b else 1)) by
    rw [Fintype.prod_sum]
    apply Fintype.sum_congr
    intro eps
    exact cubeSignCharacter_mul eps J K]
  by_cases hJK : J = K
  · subst K
    have hfactor (i : Fin n) :
        (∑ b : Bool,
          ((if i ∈ J then boolSign b else 1) *
            (if i ∈ J then boolSign b else 1))) = 2 := by
      by_cases hi : i ∈ J <;> simp [hi, boolSign]; norm_num
    rw [show (∏ i : Fin n, ∑ b : Bool,
        ((if i ∈ J then boolSign b else 1) *
          (if i ∈ J then boolSign b else 1))) =
        ∏ _i : Fin n, (2 : ℝ) by
      apply Finset.prod_congr rfl
      intro i _
      exact hfactor i]
    simp
  · rw [if_neg hJK]
    have hex : ∃ i : Fin n, (i ∈ J) ≠ (i ∈ K) := by
      by_contra h
      apply hJK
      ext i
      exact Iff.of_eq (not_ne_iff.mp (not_exists.mp h i))
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases em (i ∈ J) with hiJ | hiJ <;>
      rcases em (i ∈ K) with hiK | hiK
    · exact (hi (propext ⟨fun _ ↦ hiK, fun _ ↦ hiJ⟩)).elim
    · simp [hiJ, hiK, boolSign]
    · simp [hiJ, hiK, boolSign]
    · exact (hi (propext ⟨fun h ↦ (hiJ h).elim, fun h ↦ (hiK h).elim⟩)).elim

/-- Parseval's identity for the finite Walsh transform, without normalization. -/
theorem sum_sq_walshTransform (a : Finset (Fin n) → ℝ) :
    ∑ eps : Fin n → Bool,
        (∑ J : Finset (Fin n), cubeSignCharacter eps J * a J) ^ 2 =
      (2 : ℝ) ^ n * ∑ J : Finset (Fin n), (a J) ^ 2 := by
  classical
  calc
    ∑ eps : Fin n → Bool,
        (∑ J : Finset (Fin n), cubeSignCharacter eps J * a J) ^ 2 =
        ∑ eps : Fin n → Bool,
          ∑ J : Finset (Fin n), ∑ K : Finset (Fin n),
            (cubeSignCharacter eps J * a J) *
              (cubeSignCharacter eps K * a K) := by
      apply Fintype.sum_congr
      intro eps
      rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ J : Finset (Fin n), ∑ K : Finset (Fin n),
          (∑ eps : Fin n → Bool,
            cubeSignCharacter eps J * cubeSignCharacter eps K) *
              (a J * a K) := by
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro J
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro K
      rw [Finset.sum_mul]
      apply Fintype.sum_congr
      intro eps
      ring
    _ = ∑ J : Finset (Fin n), ∑ K : Finset (Fin n),
          (if J = K then (2 : ℝ) ^ n else 0) * (a J * a K) := by
      simp_rw [sum_cubeSignCharacter_mul]
    _ = (2 : ℝ) ^ n * ∑ J : Finset (Fin n), (a J) ^ 2 := by
      simp [pow_two, Finset.mul_sum]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SignedCircle
section
/-
  Signed square-root parametrizations of the product of circles.
-/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-- Complete a cube point to the product of circles, with independently chosen
signs on the square-root coordinates. -/
def signedCirclePoint (x : Fin n → ℝ) (eps : Fin n → Bool) :
    CubeCircleVar n → ℝ
  | (i, false) => x i
  | (i, true) => boolSign (eps i) * Real.sqrt (1 - x i ^ 2)

@[simp] theorem signedCirclePoint_first (x : Fin n → ℝ) (eps : Fin n → Bool)
    (i : Fin n) : signedCirclePoint x eps (i, false) = x i := rfl

@[simp] theorem signedCirclePoint_second (x : Fin n → ℝ) (eps : Fin n → Bool)
    (i : Fin n) :
    signedCirclePoint x eps (i, true) =
      boolSign (eps i) * Real.sqrt (1 - x i ^ 2) := rfl

/-- The signed square-root completion lies on every circle whenever the first
coordinates lie in the closed cube. -/
theorem signedCirclePoint_mem_productCircle (x : Fin n → ℝ)
    (eps : Fin n → Bool) (hx : ∀ i, |x i| ≤ 1) :
    signedCirclePoint x eps ∈ ProductCircle n := by
  intro i
  have hsq : x i ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (x i)).2 (hx i)
  rw [signedCirclePoint_first, signedCirclePoint_second, mul_pow,
    boolSign_sq, one_mul, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  ring

/-- A Walsh character is equivalently the product over its indexing set. -/
theorem cubeSignCharacter_eq_prod (eps : Fin n → Bool) (J : Finset (Fin n)) :
    cubeSignCharacter eps J = ∏ i ∈ J, boolSign (eps i) := by
  classical
  simp [cubeSignCharacter]

/-- The product of selected second coordinates splits into its sign character
and its nonnegative square-root part. -/
theorem signedCirclePoint_second_prod (x : Fin n → ℝ) (eps : Fin n → Bool)
    (J : Finset (Fin n)) :
    ∏ i ∈ J, signedCirclePoint x eps (i, true) =
      cubeSignCharacter eps J * ∏ i ∈ J, Real.sqrt (1 - x i ^ 2) := by
  classical
  rw [cubeSignCharacter_eq_prod]
  simp only [signedCirclePoint_second, Finset.prod_mul_distrib]

/-- The square of the unsigned radius product is the corresponding box-generator product. -/
theorem circleRadius_prod_sq (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (J : Finset (Fin n)) :
    (∏ i ∈ J, Real.sqrt (1 - x i ^ 2)) ^ 2 =
      MvPolynomial.eval x (BoxSemialgebraicGeneratorProd J) := by
  classical
  unfold BoxSemialgebraicGeneratorProd
  rw [map_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  have hsq : x i ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (x i)).2 (hx i)
  rw [Real.sq_sqrt (sub_nonneg.mpr hsq), BoxSemialgebraicGenerator_eval]

/-- Squaring the selected second-coordinate product gives the evaluation of
the corresponding box generator product. -/
theorem signedCirclePoint_second_prod_sq (x : Fin n → ℝ)
    (eps : Fin n → Bool) (hx : ∀ i, |x i| ≤ 1)
    (J : Finset (Fin n)) :
    (∏ i ∈ J, signedCirclePoint x eps (i, true)) ^ 2 =
      MvPolynomial.eval x (BoxSemialgebraicGeneratorProd J) := by
  classical
  unfold BoxSemialgebraicGeneratorProd
  rw [map_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  have hsq : x i ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (x i)).2 (hx i)
  rw [signedCirclePoint_second, mul_pow, boolSign_sq, one_mul,
    Real.sq_sqrt (sub_nonneg.mpr hsq), BoxSemialgebraicGenerator_eval]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.LowerDegreeBoundsSchmudgen.Common.VectorPolynomialEstimates
section
/-
  OptimalConvergenceRates/LowerDegreeBoundsSchmudgen/Common/VectorPolynomialEstimates.lean

  Dimension-independent estimates for finite vectors of univariate polynomials.
-/





open Finset

noncomputable section

namespace OptimalConvergenceRates

theorem continuous_interiorVecNorm_polynomial {N : ℕ} (P : Fin N → Polynomial ℝ) :
    Continuous (fun t : ℝ ↦ interiorVecNorm (fun i : Fin N ↦ (P i).eval t)) := by
  unfold interiorVecNorm interiorVecSqNorm
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  fun_prop

private lemma polynomial_derivative_eval_sum {N : ℕ} (P : Fin N → Polynomial ℝ)
    (a : Fin N → ℝ) :
    (Polynomial.derivative (∑ i : Fin N, Polynomial.C (a i) * P i)).eval 0 =
      ∑ i : Fin N, a i * (Polynomial.derivative (P i)).eval 0 := by
  rw [Polynomial.derivative_sum]
  simp_rw [← Polynomial.coe_aeval_eq_eval]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Polynomial.derivative_mul]

private lemma polynomial_weighted_sum_natDegree_le {N k : ℕ}
    (P : Fin N → Polynomial ℝ) (a : Fin N → ℝ)
    (hdeg : ∀ i, (P i).natDegree ≤ k) :
    (∑ i : Fin N, Polynomial.C (a i) * P i).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc
    (Polynomial.C (a i) * P i).natDegree ≤
        (Polynomial.C (a i)).natDegree + (P i).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + k := by
      rw [Polynomial.natDegree_C]
      exact Nat.add_le_add_left (hdeg i) 0
    _ = k := by omega

private lemma polynomial_weighted_sum_eval {N : ℕ}
    (P : Fin N → Polynomial ℝ) (a : Fin N → ℝ) (t : ℝ) :
    (∑ i : Fin N, Polynomial.C (a i) * P i).eval t =
      vecDot a (fun i : Fin N ↦ (P i).eval t) := by
  unfold vecDot
  simp_rw [← Polynomial.coe_aeval_eq_eval]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Uniform vector-valued Markov estimate on `[-1,1]` for first derivatives. -/
theorem interior_markov_vector_first_derivative_unit
    {N k : ℕ} {M : ℝ} (P : Fin N → Polynomial ℝ)
    (hM : 0 ≤ M) (hdeg : ∀ i, (P i).natDegree ≤ k)
    (hbound : ∀ t : ℝ, |t| ≤ 1 →
      interiorVecNorm (fun i : Fin N ↦ (P i).eval t) ≤ M) :
    interiorVecNorm (fun i : Fin N ↦ (Polynomial.derivative (P i)).eval 0) ≤
      (k : ℝ) ^ 2 * M := by
  let D : Fin N → ℝ := fun i ↦ (Polynomial.derivative (P i)).eval 0
  by_cases hD0 : interiorVecNorm D = 0
  · simpa [D, hD0] using mul_nonneg (sq_nonneg (k : ℝ)) hM
  · let u : Fin N → ℝ := fun i ↦ D i / interiorVecNorm D
    let R : Polynomial ℝ := ∑ i : Fin N, Polynomial.C (u i) * P i
    have hRdeg : R.natDegree ≤ k := by
      dsimp [R]
      exact polynomial_weighted_sum_natDegree_le P u hdeg
    have hRsup : polySupNormUni R ≤ M := by
      apply polySupNormUni_le_of_bound
      intro t ht1 ht2
      have ht : |t| ≤ 1 := abs_le.mpr ⟨ht1, ht2⟩
      dsimp [R]
      rw [polynomial_weighted_sum_eval]
      have hdot := abs_vecDot_unit_le (v := D)
        (by simpa [vecNorm, vecSqNorm, interiorVecNorm, interiorVecSqNorm] using hD0)
        (fun i : Fin N ↦ (P i).eval t)
      have hnorm : vecNorm (fun i : Fin N ↦ (P i).eval t) ≤ M := by
        simpa [vecNorm, vecSqNorm, interiorVecNorm, interiorVecSqNorm] using hbound t ht
      exact hdot.trans hnorm
    have hmark := univariate_markov_first_derivative_inside R k hRdeg 0
      (by norm_num : |(0 : ℝ)| ≤ 1)
    have hderiv : (Polynomial.derivative R).eval 0 = interiorVecNorm D := by
      dsimp [R]
      rw [polynomial_derivative_eval_sum]
      change vecDot (fun i : Fin N ↦ D i / interiorVecNorm D) D = interiorVecNorm D
      exact vecDot_unit_self (v := D)
        (by simpa [vecNorm, vecSqNorm, interiorVecNorm, interiorVecSqNorm] using hD0)
    calc
      interiorVecNorm D = |(Polynomial.derivative R).eval 0| := by
        rw [hderiv]
        exact (abs_of_nonneg (interiorVecNorm_nonneg D)).symm
      _ ≤ (k : ℝ) ^ 2 * polySupNormUni R := hmark
      _ ≤ (k : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_left hRsup (sq_nonneg (k : ℝ))

/-- Uniform vector-valued Bernstein estimate on `[-1,1]` at the center. -/
theorem interior_bernstein_vector_first_derivative_unit
    {N k : ℕ} {M : ℝ} (P : Fin N → Polynomial ℝ)
    (hM : 0 ≤ M) (hdeg : ∀ i, (P i).natDegree ≤ k)
    (hbound : ∀ t : ℝ, |t| ≤ 1 →
      interiorVecNorm (fun i : Fin N ↦ (P i).eval t) ≤ M) :
    interiorVecNorm (fun i : Fin N ↦ (Polynomial.derivative (P i)).eval 0) ≤
      2 * (k : ℝ) * M := by
  let D : Fin N → ℝ := fun i ↦ (Polynomial.derivative (P i)).eval 0
  by_cases hD0 : interiorVecNorm D = 0
  · simpa [D, hD0] using
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg k)) hM
  · let u : Fin N → ℝ := fun i ↦ D i / interiorVecNorm D
    let R : Polynomial ℝ := ∑ i : Fin N, Polynomial.C (u i) * P i
    have hRdeg : R.natDegree ≤ k := by
      dsimp [R]
      exact polynomial_weighted_sum_natDegree_le P u hdeg
    have hRbound : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → |R.eval t| ≤ M := by
      intro t ht1 ht2
      have ht : |t| ≤ 1 := abs_le.mpr ⟨ht1, ht2⟩
      dsimp [R]
      rw [polynomial_weighted_sum_eval]
      have hdot := abs_vecDot_unit_le (v := D)
        (by simpa [vecNorm, vecSqNorm, interiorVecNorm, interiorVecSqNorm] using hD0)
        (fun i : Fin N ↦ (P i).eval t)
      have hnorm : vecNorm (fun i : Fin N ↦ (P i).eval t) ≤ M := by
        simpa [vecNorm, vecSqNorm, interiorVecNorm, interiorVecSqNorm] using hbound t ht
      exact hdot.trans hnorm
    have hbern := univariate_bernstein_first_derivative_zero_bound R k hRdeg M hM hRbound
    have hderiv : (Polynomial.derivative R).eval 0 = interiorVecNorm D := by
      dsimp [R]
      rw [polynomial_derivative_eval_sum]
      change vecDot (fun i : Fin N ↦ D i / interiorVecNorm D) D = interiorVecNorm D
      exact vecDot_unit_self (v := D)
        (by simpa [vecNorm, vecSqNorm, interiorVecNorm, interiorVecSqNorm] using hD0)
    calc
      interiorVecNorm D = |(Polynomial.derivative R).eval 0| := by
        rw [hderiv]
        exact (abs_of_nonneg (interiorVecNorm_nonneg D)).symm
      _ ≤ 2 * (k : ℝ) * M := hbern

/-- Bernstein's first-derivative estimate on a symmetric interval of positive radius. -/
theorem interior_bernstein_vector_first_derivative_radius
    {N k : ℕ} {M s : ℝ} (P : Fin N → Polynomial ℝ)
    (hs : 0 < s) (hM : 0 ≤ M) (hdeg : ∀ i, (P i).natDegree ≤ k)
    (hbound : ∀ t : ℝ, |t| ≤ s →
      interiorVecNorm (fun i : Fin N ↦ (P i).eval t) ≤ M) :
    interiorVecNorm (fun i : Fin N ↦ (Polynomial.derivative (P i)).eval 0) ≤
      (2 / s) * (k : ℝ) * M := by
  let Ps : Fin N → Polynomial ℝ := fun i ↦
    (P i).comp (Polynomial.C s * Polynomial.X)
  have hdegPs : ∀ i, (Ps i).natDegree ≤ k := by
    intro i
    dsimp [Ps]
    calc
      ((P i).comp (Polynomial.C s * Polynomial.X)).natDegree ≤
          (P i).natDegree * (Polynomial.C s * Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ (P i).natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))
      _ = (P i).natDegree := by omega
      _ ≤ k := hdeg i
  have hboundPs : ∀ u : ℝ, |u| ≤ 1 →
      interiorVecNorm (fun i : Fin N ↦ (Ps i).eval u) ≤ M := by
    intro u hu
    have hsu : |s * u| ≤ s := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le hu
    simpa [Ps, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hbound (s * u) hsu
  have hunit := interior_bernstein_vector_first_derivative_unit Ps hM hdegPs hboundPs
  have hderiv : (fun i : Fin N ↦ (Polynomial.derivative (Ps i)).eval 0) =
      fun i : Fin N ↦ s * (Polynomial.derivative (P i)).eval 0 := by
    funext i
    dsimp [Ps]
    rw [Polynomial.derivative_comp]
    simp [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_mul, Polynomial.eval_comp]
  have hscale : interiorVecNorm
      (fun i : Fin N ↦ s * (Polynomial.derivative (P i)).eval 0) =
        s * interiorVecNorm (fun i : Fin N ↦ (Polynomial.derivative (P i)).eval 0) := by
    rw [interiorVecNorm_smul_abs, abs_of_pos hs]
  have hsbound : s *
      interiorVecNorm (fun i : Fin N ↦ (Polynomial.derivative (P i)).eval 0) ≤
        2 * (k : ℝ) * M := by
    simpa [hderiv, hscale] using hunit
  calc
    interiorVecNorm (fun i : Fin N ↦ (Polynomial.derivative (P i)).eval 0) ≤
        (2 * (k : ℝ) * M) / s := by
      apply (le_div_iff₀ hs).2
      simpa [mul_comm] using hsbound
    _ = (2 / s) * (k : ℝ) * M := by field_simp

end OptimalConvergenceRates

end
end
