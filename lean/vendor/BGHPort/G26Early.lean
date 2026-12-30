-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OptimalConvergenceRates.BasicNotions.BoxCones
import Mathlib.Analysis.SpecialFunctions.Exp

import BGHPort.G16Extra
-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.ConeWitnesses
section
/-
  Root-preserving witnesses for the repository's existing box cones.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n r : ℕ} {p : MvPolynomial (Fin n) ℝ}

/-- Every box generator `1 - X i ^ 2` has total degree at most two. -/
theorem boxSemialgebraicGenerator_totalDegree_le_two (i : Fin n) :
    (BoxSemialgebraicGenerator i).totalDegree ≤ 2 := by
  unfold BoxSemialgebraicGenerator
  calc
    ((1 : MvPolynomial (Fin n) ℝ) - X i ^ 2).totalDegree ≤
        max (1 : MvPolynomial (Fin n) ℝ).totalDegree
          ((X i : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree :=
      MvPolynomial.totalDegree_sub _ _
    _ ≤ max 0 2 := max_le_max (by simp) (by simp [MvPolynomial.totalDegree_X_pow])
    _ = 2 := by omega

/-- A product indexed by `J` of box generators has total degree at most
`2 * J.card`. -/
theorem boxSemialgebraicGeneratorProd_totalDegree_le_two_mul_card
    (J : Finset (Fin n)) :
    (BoxSemialgebraicGeneratorProd J).totalDegree ≤ 2 * J.card := by
  unfold BoxSemialgebraicGeneratorProd
  calc
    (∏ j ∈ J, BoxSemialgebraicGenerator j).totalDegree ≤
        ∑ j ∈ J, (BoxSemialgebraicGenerator j).totalDegree :=
      MvPolynomial.totalDegree_finsetProd J _
    _ ≤ ∑ _j ∈ J, 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact boxSemialgebraicGenerator_totalDegree_le_two j
    _ = 2 * J.card := by simp [Nat.mul_comm]

/-- The canonical degree ledger for a weighted square root in the box
preordering: a root budget `deg v + |J| ≤ k` gives certificate degree
`2 * k`. The zero disjunct permits witnesses whose formal total degree is
irrelevant. -/
theorem weightedRootTerm_totalDegree_le_two_mul
    {v : MvPolynomial (Fin n) ℝ} {J : Finset (Fin n)} {k : ℕ}
    (hv : v = 0 ∨ v.totalDegree + J.card ≤ k) :
    ((v ^ 2) * BoxSemialgebraicGeneratorProd J).totalDegree ≤ 2 * k := by
  rcases hv with rfl | hv
  · simp
  · calc
      ((v ^ 2) * BoxSemialgebraicGeneratorProd J).totalDegree ≤
          (v ^ 2).totalDegree + (BoxSemialgebraicGeneratorProd J).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 * v.totalDegree + 2 * J.card :=
        Nat.add_le_add (MvPolynomial.totalDegree_pow v 2)
          (boxSemialgebraicGeneratorProd_totalDegree_le_two_mul_card J)
      _ = 2 * (v.totalDegree + J.card) := by omega
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hv

/-- A box-preordering certificate which retains every square root.  The order
is the repository's total certificate degree, not a square-root degree. -/
structure BoxPreorderingRootWitness (p : MvPolynomial (Fin n) ℝ) (r : ℕ) where
  N : Finset (Fin n) → ℕ
  root : ∀ J, Fin (N J) → MvPolynomial (Fin n) ℝ
  decomp : p = ∑ J ∈ Finset.univ.powerset,
    (∑ j, (root J j) ^ 2) * BoxSemialgebraicGeneratorProd J
  degree : ∀ J j,
    (((root J j) ^ 2) * BoxSemialgebraicGeneratorProd J).totalDegree ≤ r

/-- Build a canonical-order root witness directly from root-degree budgets. -/
def BoxPreorderingRootWitness.ofWeighted
    {k : ℕ}
    (N : Finset (Fin n) → ℕ)
    (root : ∀ J, Fin (N J) → MvPolynomial (Fin n) ℝ)
    (decomp : p = ∑ J ∈ Finset.univ.powerset,
      (∑ j, (root J j) ^ 2) * BoxSemialgebraicGeneratorProd J)
    (degree : ∀ J j, root J j = 0 ∨ (root J j).totalDegree + J.card ≤ k) :
    BoxPreorderingRootWitness p (2 * k) where
  N := N
  root := root
  decomp := decomp
  degree J j := weightedRootTerm_totalDegree_le_two_mul (degree J j)

/-- A root-preserving quadratic-module certificate. -/
structure BoxQuadraticModuleRootWitness (p : MvPolynomial (Fin n) ℝ) (r : ℕ) where
  N₀ : ℕ
  root₀ : Fin N₀ → MvPolynomial (Fin n) ℝ
  N : Fin n → ℕ
  root : ∀ i, Fin (N i) → MvPolynomial (Fin n) ℝ
  decomp : p = (∑ j, (root₀ j) ^ 2) +
    ∑ i, (∑ j, (root i j) ^ 2) * BoxSemialgebraicGenerator i
  degree₀ : ∀ j, ((root₀ j) ^ 2).totalDegree ≤ r
  degree : ∀ i j,
    (((root i j) ^ 2) * BoxSemialgebraicGenerator i).totalDegree ≤ r

/-- Forget the individual roots of a preordering witness. -/
theorem BoxPreorderingRootWitness.toBoxPreordering
    (w : BoxPreorderingRootWitness p r) : p ∈ BoxPreordering n r := by
  let σ : Finset (Fin n) → MvPolynomial (Fin n) ℝ := fun J ↦ ∑ j, (w.root J j) ^ 2
  refine ⟨σ, ?_, ?_, w.decomp⟩
  · intro J
    exact ⟨w.N J, w.root J, rfl⟩
  · intro J
    rw [show σ J * BoxSemialgebraicGeneratorProd J =
      ∑ j, (w.root J j) ^ 2 * BoxSemialgebraicGeneratorProd J by
        simp [σ, Finset.sum_mul]]
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ w.degree J j

/-- Turn a weighted-root decomposition directly into membership in the
repository's canonical box preordering of order `2 * k`. -/
theorem boxPreordering_of_weightedRoots
    {k : ℕ}
    (N : Finset (Fin n) → ℕ)
    (root : ∀ J, Fin (N J) → MvPolynomial (Fin n) ℝ)
    (decomp : p = ∑ J ∈ Finset.univ.powerset,
      (∑ j, (root J j) ^ 2) * BoxSemialgebraicGeneratorProd J)
    (degree : ∀ J j, root J j = 0 ∨ (root J j).totalDegree + J.card ≤ k) :
    p ∈ BoxPreordering n (2 * k) :=
  (BoxPreorderingRootWitness.ofWeighted N root decomp degree).toBoxPreordering

/-- Forget the individual roots of a quadratic-module witness. -/
theorem BoxQuadraticModuleRootWitness.toBoxQuadraticModule
    (w : BoxQuadraticModuleRootWitness p r) : p ∈ BoxQuadraticModule n r := by
  let σ₀ : MvPolynomial (Fin n) ℝ := ∑ j, (w.root₀ j) ^ 2
  let σ : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ ∑ j, (w.root i j) ^ 2
  refine ⟨σ₀, σ, ?_, ?_, ?_, ?_, w.decomp⟩
  · exact ⟨w.N₀, w.root₀, rfl⟩
  · intro i
    exact ⟨w.N i, w.root i, rfl⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ w.degree₀ j
  · intro i
    rw [show σ i * BoxSemialgebraicGenerator i =
      ∑ j, (w.root i j) ^ 2 * BoxSemialgebraicGenerator i by
        simp [σ, Finset.sum_mul]]
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ w.degree i j

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.ExamplePolynomials.BoxCorner
section
/-
  OptimalConvergenceRates/ExamplePolynomials/BoxCorner.lean

  The two-variable corner polynomial (1 - x^2)(1 - y^2) + epsilon and its box identities.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates

/-! ## The polynomial f_ε(x,y) = (1-x²)(1-y²) + ε -/

/-- The two-variable polynomial f_ε(x,y) = (1-x²)(1-y²) + ε over B² = [-1,1]².
    This is the key test polynomial: it is nonneg on B² for ε ≥ 0,
    but lies in QM(B²)_r only for r ≥ Ω(ε^{-1/8}). -/
def f_eps (ε : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (1 - (X 0) ^ 2) * (1 - (X 1) ^ 2) + MvPolynomial.C ε

/-- f_ε evaluated at (x,y) gives (1-x²)(1-y²) + ε. -/
theorem f_eps_eval (ε : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (f_eps ε) = (1 - v 0 ^ 2) * (1 - v 1 ^ 2) + ε := by
  simp [f_eps, map_add, map_mul, map_sub, map_one, map_pow, eval_X, MvPolynomial.eval_C]

/-- f_ε is nonneg on B² when ε ≥ 0. -/
theorem f_eps_nonneg_on_hypercube (ε : ℝ) (hε : 0 ≤ ε) (v : Fin 2 → ℝ)
    (hv : v ∈ Hypercube 2) :
    0 ≤ MvPolynomial.eval v (f_eps ε) := by
  rw [f_eps_eval]
  have h0 := (Hypercube_mem_iff v).mp hv 0
  have h1 := (Hypercube_mem_iff v).mp hv 1
  have hx : 0 ≤ 1 - v 0 ^ 2 := by nlinarith [h0.1, h0.2, sq_abs (v 0)]
  have hy : 0 ≤ 1 - v 1 ^ 2 := by nlinarith [h1.1, h1.2, sq_abs (v 1)]
  linarith [mul_nonneg hx hy]

/-- f_ε is strictly positive on B² when ε > 0. -/
theorem f_eps_pos_on_hypercube (ε : ℝ) (hε : 0 < ε) (v : Fin 2 → ℝ)
    (hv : v ∈ Hypercube 2) :
    0 < MvPolynomial.eval v (f_eps ε) := by
  rw [f_eps_eval]
  have h0 := (Hypercube_mem_iff v).mp hv 0
  have h1 := (Hypercube_mem_iff v).mp hv 1
  have hx : 0 ≤ 1 - v 0 ^ 2 := by nlinarith [h0.1, h0.2, sq_abs (v 0)]
  have hy : 0 ≤ 1 - v 1 ^ 2 := by nlinarith [h1.1, h1.2, sq_abs (v 1)]
  linarith [mul_nonneg hx hy]

/-- f_0(x,y) = (1-x²)(1-y²), the "zero epsilon" case. -/
def f_zero : MvPolynomial (Fin 2) ℝ :=
  (1 - (X 0) ^ 2) * (1 - (X 1) ^ 2)

theorem f_zero_eq : f_zero = f_eps 0 := by
  simp [f_zero, f_eps, map_zero]

theorem f_zero_eval (v : Fin 2 → ℝ) :
    MvPolynomial.eval v f_zero = (1 - v 0 ^ 2) * (1 - v 1 ^ 2) := by
  simp [f_zero, map_mul, map_sub, map_one, map_pow, eval_X]

/-! ## f_ε = g₁·g₂ + ε, relating to generators -/

/-- f_ε decomposes as g₁·g₂ + ε where g_i = BoxSemialgebraicGenerator i. -/
theorem f_eps_eq_gen_prod_add (ε : ℝ) :
    f_eps ε = BoxSemialgebraicGenerator (0 : Fin 2) * BoxSemialgebraicGenerator (1 : Fin 2)
              + MvPolynomial.C ε := by
  simp [f_eps, BoxSemialgebraicGenerator]

/-- The corner point (1,1) ∈ B². -/
def corner_11 : Fin 2 → ℝ := ![1, 1]

theorem corner_11_in_hypercube : corner_11 ∈ Hypercube 2 := by
  rw [Hypercube_mem_iff]; intro i; fin_cases i <;> simp [corner_11, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem corner_11_val_0 : corner_11 0 = 1 := by simp [corner_11, Matrix.cons_val_zero]
theorem corner_11_val_1 : corner_11 1 = 1 := by
  simp [corner_11, Matrix.cons_val_one]

/-- At the corner (1,1), f_ε evaluates to ε. -/
theorem f_eps_eval_corner (ε : ℝ) :
    MvPolynomial.eval corner_11 (f_eps ε) = ε := by
  rw [f_eps_eval]; simp [corner_11_val_0, corner_11_val_1]


end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.LowerDegreeBoundsPutinar.Defs
section
/-
  OptimalConvergenceRates/LowerDegreeBoundsPutinar/Defs.lean

  Constants and shared setup for the improved Putinar lower bound for the corner polynomial.
-/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates

/-! ## Constants -/

/-- Absolute constant in the weighted vertical endpoint estimate. -/
def verticalEndpointConst : ℝ := 100 * Real.exp 12

theorem verticalEndpointConst_pos : 0 < verticalEndpointConst := by
  unfold verticalEndpointConst
  positivity

theorem one_le_verticalEndpointConst : 1 ≤ verticalEndpointConst := by
  unfold verticalEndpointConst
  calc (1 : ℝ) ≤ 100 * 1 := by norm_num
    _ ≤ 100 * Real.exp 12 := by
        apply mul_le_mul_of_nonneg_left
        · calc (1 : ℝ) ≤ Real.exp 0 := by simp
            _ ≤ Real.exp 12 := Real.exp_le_exp.mpr (by norm_num)
        · norm_num

/-- Absolute constant in the horizontal Markov-control estimate. -/
def horizontalControlConst : ℝ := 100 * Real.exp 12

theorem horizontalControlConst_pos : 0 < horizontalControlConst := by
  unfold horizontalControlConst
  positivity

theorem one_le_horizontalControlConst : 1 ≤ horizontalControlConst := by
  unfold horizontalControlConst
  calc (1 : ℝ) ≤ 100 * 1 := by norm_num
    _ ≤ 100 * Real.exp 12 := by
        apply mul_le_mul_of_nonneg_left
        · calc (1 : ℝ) ≤ Real.exp 0 := by simp
            _ ≤ Real.exp 12 := Real.exp_le_exp.mpr (by norm_num)
        · norm_num

/-- A small absolute constant for the improved lower bound.

The value is intentionally weak. It is chosen after the absolute vertical and
horizontal constants so the final arithmetic can absorb both error terms. -/
def improvedLowerBoundConst : ℝ :=
  min (1 / 1000000)
    (min (1 / (36 * verticalEndpointConst ^ 2))
      (1 / (36 * horizontalControlConst ^ 2)))

theorem improvedLowerBoundConst_pos : 0 < improvedLowerBoundConst := by
  unfold improvedLowerBoundConst
  apply lt_min
  · norm_num
  · apply lt_min
    · exact one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos verticalEndpointConst_pos))
    · exact one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos horizontalControlConst_pos))

theorem improvedLowerBoundConst_le_millionth : improvedLowerBoundConst ≤ 1 / 1000000 := by
  unfold improvedLowerBoundConst
  exact min_le_left _ _

theorem improvedLowerBoundConst_le_one : improvedLowerBoundConst ≤ 1 := by
  exact improvedLowerBoundConst_le_millionth.trans (by norm_num)

theorem improvedLowerBoundConst_le_half : improvedLowerBoundConst ≤ 1 / 2 := by
  unfold improvedLowerBoundConst
  exact (min_le_left _ _).trans (by norm_num)

theorem improvedLowerBoundConst_le_vertical_sq :
    improvedLowerBoundConst ≤ 1 / (36 * verticalEndpointConst ^ 2) := by
  unfold improvedLowerBoundConst
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem improvedLowerBoundConst_le_horizontal_sq :
    improvedLowerBoundConst ≤ 1 / (36 * horizontalControlConst ^ 2) := by
  unfold improvedLowerBoundConst
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The small-ε threshold used by the improved lower-bound theorem. -/
def improvedEpsilon0 : ℝ := (improvedLowerBoundConst / 4) ^ 4

theorem improvedEpsilon0_pos : 0 < improvedEpsilon0 := by
  unfold improvedEpsilon0
  apply pow_pos
  linarith [improvedLowerBoundConst_pos]

/-! ## Corner and outside-corner points -/

/-- The anisotropic outside point `(1 + a, 1 - b)` used in the proof. -/
def outsideCornerPoint (a b : ℝ) : Fin 2 → ℝ := ![1 + a, 1 - b]

theorem outsideCornerPoint_val_0 (a b : ℝ) :
    outsideCornerPoint a b 0 = 1 + a := by
  simp [outsideCornerPoint, Matrix.cons_val_zero]

theorem outsideCornerPoint_val_1 (a b : ℝ) :
    outsideCornerPoint a b 1 = 1 - b := by
  simp [outsideCornerPoint, Matrix.cons_val_one]

/-- The first generator at `(1+a, 1-b)` is negative for `a > 0`. -/
theorem gen0_outsideCornerPoint (a b : ℝ) :
    MvPolynomial.eval (outsideCornerPoint a b) (BoxSemialgebraicGenerator (0 : Fin 2))
      = -(2 * a + a ^ 2) := by
  rw [BoxSemialgebraicGenerator_eval, outsideCornerPoint_val_0]
  ring

/-- The second generator at `(1+a, 1-b)` is `2b - b²`. -/
theorem gen1_outsideCornerPoint (a b : ℝ) :
    MvPolynomial.eval (outsideCornerPoint a b) (BoxSemialgebraicGenerator (1 : Fin 2))
      = 2 * b - b ^ 2 := by
  rw [BoxSemialgebraicGenerator_eval, outsideCornerPoint_val_1]
  ring

/-- The test polynomial at `(1+a, 1-b)`. -/
theorem f_eps_outsideCornerPoint (ε a b : ℝ) :
    MvPolynomial.eval (outsideCornerPoint a b) (f_eps ε)
      = -(2 * a + a ^ 2) * (2 * b - b ^ 2) + ε := by
  rw [f_eps_eval, outsideCornerPoint_val_0, outsideCornerPoint_val_1]
  ring

end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.LowerDegreeBoundsPutinar.GloballyNonnegativeModule
section
/-
  OptimalConvergenceRates/LowerDegreeBoundsPutinar/GloballyNonnegativeModule.lean

  Globally nonnegative multiplier relaxation of the box quadratic module.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates

variable {n : ℕ}

/-- Membership in the truncated quadratic-module relaxation with globally
nonnegative multipliers. -/
def BoxNonnegQuadraticModule (n : ℕ) (r : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  { p | ∃ (σ₀ : MvPolynomial (Fin n) ℝ) (σ : Fin n → MvPolynomial (Fin n) ℝ),
    IsNonnegOn σ₀ Set.univ ∧
    (∀ i, IsNonnegOn (σ i) Set.univ) ∧
    σ₀.totalDegree ≤ r ∧
    (∀ i, (σ i * BoxSemialgebraicGenerator i).totalDegree ≤ r) ∧
    p = σ₀ + ∑ i : Fin n, σ i * BoxSemialgebraicGenerator i }

/-- Every SOS quadratic-module certificate is also a globally nonnegative
multiplier certificate. The converse is false in general. -/
theorem BoxQuadraticModule_subset_BoxNonnegQuadraticModule (n r : ℕ) :
    BoxQuadraticModule n r ⊆ BoxNonnegQuadraticModule n r := by
  intro p hp
  rcases hp with ⟨σ₀, σ, hsos₀, hsos, hdeg₀, hdeg, hsum⟩
  exact ⟨σ₀, σ, IsSOS_nonneg σ₀ hsos₀, fun i => IsSOS_nonneg (σ i) (hsos i),
    hdeg₀, hdeg, hsum⟩

end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.MarkovLukacz.UnivariateSOS
section
/-
  OptimalConvergenceRates/MarkovLukacz/UnivariateSOS.lean

  Globally nonnegative univariate real polynomials as sums of squares.
-/


open Polynomial Real

noncomputable section

namespace OptimalConvergenceRates

/-! ## Elementary SOS closure lemmas -/

/-- A nonnegative constant univariate polynomial is SOS. -/
theorem IsSOSUni_C_nonneg (c : ℝ) (hc : 0 ≤ c) : IsSOSUni (Polynomial.C c) := by
  refine ⟨1, fun _ ↦ Polynomial.C (Real.sqrt c), ?_⟩
  simp only [Fin.sum_univ_one, sq, ← Polynomial.C_mul, Real.mul_self_sqrt hc]

/-- `IsSOSUni` is closed under addition. -/
theorem IsSOSUni_add {p q : Polynomial ℝ} (hp : IsSOSUni p) (hq : IsSOSUni q) :
    IsSOSUni (p + q) := by
  obtain ⟨m₁, f₁, rfl⟩ := hp
  obtain ⟨m₂, f₂, rfl⟩ := hq
  exact ⟨m₁ + m₂, Fin.append f₁ f₂, by
    rw [Fin.sum_univ_add]
    simp [Fin.append]⟩

/-- Multiplying an SOS polynomial by a square preserves being SOS. -/
theorem IsSOSUni_sq_mul {s q : Polynomial ℝ} (hq : IsSOSUni q) :
    IsSOSUni (s ^ 2 * q) := by
  obtain ⟨m, f, rfl⟩ := hq
  refine ⟨m, fun i ↦ s * f i, ?_⟩
  simp only [Finset.mul_sum, mul_pow]

/-- If `q` is SOS and `c ≥ 0`, then `C c + s² q` is SOS. -/
theorem IsSOSUni_C_add_sq_mul (c : ℝ) (hc : 0 ≤ c) (s q : Polynomial ℝ)
    (hq : IsSOSUni q) : IsSOSUni (Polynomial.C c + s ^ 2 * q) :=
  IsSOSUni_add (IsSOSUni_C_nonneg c hc) (IsSOSUni_sq_mul (s := s) hq)

/-! ## Continuity facts -/

/-- A continuous function nonnegative away from one point is nonnegative at that point. -/
theorem continuousAt_nonneg_of_nonneg_ne {f : ℝ → ℝ} {r : ℝ}
    (hf : ContinuousAt f r) (h : ∀ x, x ≠ r → 0 ≤ f x) : 0 ≤ f r := by
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf (-f r / 2) (by linarith)
  let x := r + δ / 2
  have hx_ne : x ≠ r := by
    simp [x]
    linarith
  have hx_dist : dist x r < δ := by
    rw [Real.dist_eq]
    have hδ_half : 0 < δ / 2 := by linarith
    rw [show x - r = δ / 2 by simp [x], abs_of_pos hδ_half]
    linarith
  have hx_close := hδ hx_dist
  rw [Real.dist_eq] at hx_close
  have hx_neg : f x < 0 := by
    have hupper : f x - f r < -f r / 2 := lt_of_le_of_lt (le_abs_self _) hx_close
    linarith
  exact not_le_of_gt hx_neg (h x hx_ne)

/-- A continuous function nonnegative to the right and nonpositive to the left vanishes. -/
theorem continuousAt_eq_zero_of_right_nonneg_left_nonpos {f : ℝ → ℝ} {r : ℝ}
    (hf : ContinuousAt f r) (hright : ∀ x, r < x → 0 ≤ f x)
    (hleft : ∀ x, x < r → f x ≤ 0) : f r = 0 := by
  have hnonneg : 0 ≤ f r := by
    by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf (-f r / 2) (by linarith)
    let x := r + δ / 2
    have hx_gt : r < x := by simp [x]; linarith
    have hx_dist : dist x r < δ := by
      rw [Real.dist_eq]
      have hδ_half : 0 < δ / 2 := by linarith
      rw [show x - r = δ / 2 by simp [x], abs_of_pos hδ_half]
      linarith
    have hx_close := hδ hx_dist
    rw [Real.dist_eq] at hx_close
    have hx_neg : f x < 0 := by
      have hupper : f x - f r < -f r / 2 := lt_of_le_of_lt (le_abs_self _) hx_close
      linarith
    exact not_le_of_gt hx_neg (hright x hx_gt)
  have hnonpos : f r ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf (f r / 2) (by linarith)
    let x := r - δ / 2
    have hx_lt : x < r := by simp [x]; linarith
    have hx_dist : dist x r < δ := by
      rw [Real.dist_eq]
      have h : x - r = -δ / 2 := by simp [x]; ring
      rw [h, abs_of_neg]
      · linarith
      · linarith
    have hx_close := hδ hx_dist
    rw [Real.dist_eq] at hx_close
    have hx_pos : 0 < f x := by
      have hlower : -(f x - f r) < f r / 2 := lt_of_le_of_lt (neg_le_abs _) hx_close
      linarith
    exact not_le_of_gt hx_pos (hleft x hx_lt)
  exact le_antisymm hnonpos hnonneg

/-- A globally nonnegative polynomial attains a global minimum. -/
theorem exists_global_min_of_nonnegative (p : Polynomial ℝ)
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) : ∃ r : ℝ, ∀ x : ℝ, p.eval r ≤ p.eval x := by
  obtain ⟨r, hr⟩ := Polynomial.exists_forall_norm_le p
  refine ⟨r, fun x ↦ ?_⟩
  have h := hr x
  rw [Real.norm_eq_abs, abs_of_nonneg (hp r), Real.norm_eq_abs, abs_of_nonneg (hp x)] at h
  exact h

/-! ## Minimum decomposition -/

/-- At a global minimum of a nonconstant globally nonnegative polynomial, the polynomial
splits as `C m + (X - C r)^2 * q`, with `q` again globally nonnegative and lower degree. -/
theorem exists_minimum_sq_decomposition (p : Polynomial ℝ) (hp_nonconst : p.natDegree ≠ 0)
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ (r m : ℝ) (q : Polynomial ℝ), 0 ≤ m ∧
      p = Polynomial.C m + (Polynomial.X - Polynomial.C r) ^ 2 * q ∧
      (∀ x : ℝ, 0 ≤ q.eval x) ∧ q.natDegree < p.natDegree := by
  obtain ⟨r, hmin⟩ := exists_global_min_of_nonnegative p hp
  let m := p.eval r
  have hm : 0 ≤ m := by simpa [m] using hp r
  have hdvd₁ : Polynomial.X - Polynomial.C r ∣ p - Polynomial.C m := by
    simpa [m] using (Polynomial.X_sub_C_dvd_sub_C_eval (a := r) (p := p))
  obtain ⟨u, hu⟩ := hdvd₁
  have hu_right : ∀ x, r < x → 0 ≤ u.eval x := by
    intro x hx
    have hsub_nonneg : 0 ≤ (p - Polynomial.C m).eval x := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C]
      exact sub_nonneg.mpr (hmin x)
    rw [hu] at hsub_nonneg
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hsub_nonneg
    exact nonneg_of_mul_nonneg_right hsub_nonneg (by linarith)
  have hu_left : ∀ x, x < r → u.eval x ≤ 0 := by
    intro x hx
    have hsub_nonneg : 0 ≤ (p - Polynomial.C m).eval x := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C]
      exact sub_nonneg.mpr (hmin x)
    rw [hu] at hsub_nonneg
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hsub_nonneg
    exact nonpos_of_mul_nonneg_right hsub_nonneg (by linarith)
  have hu_r : u.eval r = 0 :=
    continuousAt_eq_zero_of_right_nonneg_left_nonpos u.continuous.continuousAt hu_right hu_left
  have hdvd₂ : Polynomial.X - Polynomial.C r ∣ u := by
    rw [Polynomial.dvd_iff_isRoot]
    simpa [Polynomial.IsRoot.def] using hu_r
  obtain ⟨q, hqfac⟩ := hdvd₂
  have hsub_sq : p - Polynomial.C m = (Polynomial.X - Polynomial.C r) ^ 2 * q := by
    rw [hu, hqfac]
    ring
  have hp_decomp : p = Polynomial.C m + (Polynomial.X - Polynomial.C r) ^ 2 * q := by
    rw [← hsub_sq]
    ring
  have hq_nonneg_ne : ∀ x, x ≠ r → 0 ≤ q.eval x := by
    intro x hx
    have hsub_nonneg : 0 ≤ (p - Polynomial.C m).eval x := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C]
      exact sub_nonneg.mpr (hmin x)
    rw [hsub_sq] at hsub_nonneg
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hsub_nonneg
    exact nonneg_of_mul_nonneg_right hsub_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  have hq_nonneg : ∀ x : ℝ, 0 ≤ q.eval x := by
    intro x
    by_cases hx : x = r
    · subst x
      exact continuousAt_nonneg_of_nonneg_ne q.continuous.continuousAt hq_nonneg_ne
    · exact hq_nonneg_ne x hx
  have hq0 : q ≠ 0 := by
    intro hq_zero
    have hp_const : p.natDegree = 0 := by
      rw [hp_decomp, hq_zero, mul_zero, add_zero, Polynomial.natDegree_C]
    exact hp_nonconst hp_const
  have hL2_ne : (Polynomial.X - Polynomial.C r) ^ 2 ≠ (0 : Polynomial ℝ) :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
  have hdeg_sub : (p - Polynomial.C m).natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hdeg_L2 : ((Polynomial.X - Polynomial.C r) ^ 2 : Polynomial ℝ).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hdeg : p.natDegree = 2 + q.natDegree := by
    rw [← hdeg_sub, hsub_sq, Polynomial.natDegree_mul hL2_ne hq0, hdeg_L2]
  refine ⟨r, m, q, hm, hp_decomp, hq_nonneg, ?_⟩
  omega

/-- Globally nonnegative univariate real polynomials are SOS. -/
theorem IsSOSUni_of_nonneg (p : Polynomial ℝ) (hp : ∀ t : ℝ, 0 ≤ p.eval t) :
    IsSOSUni p := by
  classical
  generalize hn : p.natDegree = n
  revert p
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro p hp hn
      by_cases hn0 : n = 0
      · have hpdeg : p.natDegree = 0 := by simpa [hn0] using hn
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hpdeg
        have hc_nonneg : 0 ≤ c := by
          have h0 := hp 0
          rw [← hc] at h0
          simpa using h0
        rw [← hc]
        exact IsSOSUni_C_nonneg c hc_nonneg
      · have hp_nonconst : p.natDegree ≠ 0 := by omega
        obtain ⟨r, m, q, hm, hp_decomp, hq_nonneg, hq_deg⟩ :=
          exists_minimum_sq_decomposition p hp_nonconst hp
        have hq_sos : IsSOSUni q := by
          exact ih q.natDegree (by omega) q hq_nonneg rfl
        rw [hp_decomp]
        exact IsSOSUni_C_add_sq_mul m hm (Polynomial.X - Polynomial.C r) q hq_sos

end OptimalConvergenceRates
end
end
