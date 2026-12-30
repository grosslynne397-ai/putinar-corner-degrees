-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import OptimalConvergenceRates.BasicNotions.SOS
import OptimalConvergenceRates.BasicNotions.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Seminorm
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

-- Source module OptimalConvergenceRates.BasicNotions.SphereSOS
section
/-
  OptimalConvergenceRates/BasicNotions/SphereSOS.lean

  Sum-of-squares certificates modulo the equation of the unit sphere.
-/


open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace SphereBallTransfers

/-! ## Generic SOS certificates modulo the unit-sphere equation -/

/-- The quadratic form `x_0^2 + ... + x_{m-1}^2`. -/
def sphereQuadratic (m : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin m, (X i) ^ 2

/-- The defining polynomial for the unit sphere: `sum_i x_i^2 - 1`. -/
def sphereRelation (m : ℕ) : MvPolynomial (Fin m) ℝ :=
  sphereQuadratic m - 1

/-- The unit sphere as a subset of coordinate space. -/
def sphereSet (m : ℕ) : Set (Fin m → ℝ) :=
  {x | MvPolynomial.eval x (sphereQuadratic m) = 1}

/-- A degree-`k` SOS certificate for `p` modulo the unit-sphere equation.

The degree bound is on the square roots. The multiplier of the sphere relation
is intentionally left unbounded. -/
def SphereSOSMod {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (q : Fin N → MvPolynomial (Fin m) ℝ) (h : MvPolynomial (Fin m) ℝ),
    p = (∑ j : Fin N, (q j) ^ 2) + sphereRelation m * h ∧
    ∀ j : Fin N, (q j).totalDegree ≤ k

/-- The explicit data carried by a degree-`k` sphere SOS certificate. -/
structure SphereSOSWitness {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (k : ℕ) where
  N : ℕ
  q : Fin N → MvPolynomial (Fin m) ℝ
  h : MvPolynomial (Fin m) ℝ
  decomp : p = (∑ j : Fin N, (q j) ^ 2) + sphereRelation m * h
  degree : ∀ j : Fin N, (q j).totalDegree ≤ k

/-- Forget the structured witness into the existential predicate. -/
theorem SphereSOSWitness.toSphereSOSMod {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {k : ℕ}
    (w : SphereSOSWitness p k) : SphereSOSMod p k :=
  ⟨w.N, w.q, w.h, w.decomp, w.degree⟩

/-- Repackage the existential predicate as an explicit witness. -/
theorem sphereSOSMod_iff_nonempty_witness {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (k : ℕ) : SphereSOSMod p k ↔ Nonempty (SphereSOSWitness p k) := by
  constructor
  · rintro ⟨N, q, h, hdecomp, hdeg⟩
    exact ⟨⟨N, q, h, hdecomp, hdeg⟩⟩
  · rintro ⟨w⟩
    exact w.toSphereSOSMod

/-- A degree-bounded ordinary SOS is a sphere SOS certificate with zero multiplier. -/
theorem DegreeBoundedSOS.toSphereSOSMod {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {k : ℕ}
    (hp : DegreeBoundedSOS p k) : SphereSOSMod p k := by
  exact ⟨hp.N, hp.P, 0, by simp [hp.decomp], hp.degree⟩

/-- The zero polynomial has a sphere SOS certificate at every order. -/
theorem sphereSOSMod_zero (m k : ℕ) :
    SphereSOSMod (0 : MvPolynomial (Fin m) ℝ) k := by
  refine ⟨0, Fin.elim0, 0, ?_, fun j ↦ Fin.elim0 j⟩
  simp

/-- A nonnegative constant has a degree-zero sphere SOS certificate. -/
theorem sphereSOSMod_const {m k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    SphereSOSMod (MvPolynomial.C c : MvPolynomial (Fin m) ℝ) k := by
  refine ⟨1, fun _ ↦ MvPolynomial.C (Real.sqrt c), 0, ?_, ?_⟩
  · simp only [Fin.sum_univ_one, pow_two, add_zero, mul_zero]
    rw [← map_mul, Real.mul_self_sqrt hc]
  · intro j
    simp

/-- Sphere SOS certificates are closed under addition without increasing the order. -/
theorem SphereSOSMod.add {m k : ℕ} {p q : MvPolynomial (Fin m) ℝ}
    (hp : SphereSOSMod p k) (hq : SphereSOSMod q k) : SphereSOSMod (p + q) k := by
  classical
  obtain ⟨Np, qp, hpRel, hpDecomp, hpDeg⟩ := hp
  obtain ⟨Nq, qq, hqRel, hqDecomp, hqDeg⟩ := hq
  let roots : Fin (Np + Nq) → MvPolynomial (Fin m) ℝ := Fin.addCases qp qq
  refine ⟨Np + Nq, roots, hpRel + hqRel, ?_, ?_⟩
  · rw [hpDecomp, hqDecomp]
    simp only [roots, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    ring
  · intro j
    exact Fin.addCases (fun i ↦ by simpa [roots] using hpDeg i)
      (fun i ↦ by simpa [roots] using hqDeg i) j

/-- Increasing the root-degree bound preserves a sphere SOS certificate. -/
theorem SphereSOSMod.mono {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {k l : ℕ}
    (hkl : k ≤ l) (hp : SphereSOSMod p k) : SphereSOSMod p l := by
  obtain ⟨N, q, h, hdecomp, hdeg⟩ := hp
  exact ⟨N, q, h, hdecomp, fun j ↦ (hdeg j).trans hkl⟩
/-- Multiplying a sphere SOS certificate by a polynomial square adds the degree of that
polynomial to the root-degree bound. -/
theorem SphereSOSMod.mul_sq {m k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : SphereSOSMod p k) (a : MvPolynomial (Fin m) ℝ) :
    SphereSOSMod (p * a ^ 2) (k + a.totalDegree) := by
  obtain ⟨N, q, h, hdecomp, hdeg⟩ := hp
  refine ⟨N, fun j ↦ q j * a, h * a ^ 2, ?_, ?_⟩
  · rw [hdecomp]
    simp only [add_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  · intro j
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdeg j) le_rfl)

/-- Sphere SOS certificates are closed under multiplication by a nonnegative scalar. -/
theorem SphereSOSMod.nonneg_scale {m k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : SphereSOSMod p k) {c : ℝ} (hc : 0 ≤ c) :
    SphereSOSMod (MvPolynomial.C c * p) k := by
  have h := hp.mul_sq (MvPolynomial.C (Real.sqrt c))
  convert h using 1
  · rw [← MvPolynomial.C_pow, Real.sq_sqrt hc]
    ring
  · simp


/-- Adding a multiple of the sphere relation changes only the relation multiplier. -/
theorem SphereSOSMod.add_relation_mul {m k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : SphereSOSMod p k) (a : MvPolynomial (Fin m) ℝ) :
    SphereSOSMod (p + sphereRelation m * a) k := by
  obtain ⟨N, q, h, hdecomp, hdeg⟩ := hp
  refine ⟨N, q, h + a, ?_, hdeg⟩
  rw [hdecomp]
  ring
/-- A finite sum of sphere SOS certificates has the same root-degree bound. -/
theorem sphereSOSMod_finset_sum {m k : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → MvPolynomial (Fin m) ℝ)
    (hp : ∀ i ∈ s, SphereSOSMod (p i) k) :
    SphereSOSMod (∑ i ∈ s, p i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using sphereSOSMod_zero m k
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hp a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))

/-- The product of two sphere SOS certificates is a sphere SOS certificate, with root
degrees adding. -/
theorem SphereSOSMod.mul {m k l : ℕ} {p q : MvPolynomial (Fin m) ℝ}
    (hp : SphereSOSMod p k) (hq : SphereSOSMod q l) :
    SphereSOSMod (p * q) (k + l) := by
  classical
  obtain ⟨N, roots, h, hdecomp, hdeg⟩ := hq
  have hterm (j : Fin N) : SphereSOSMod (p * roots j ^ 2) (k + l) := by
    exact (hp.mul_sq (roots j)).mono (Nat.add_le_add_left (hdeg j) k)
  have hsum : SphereSOSMod (∑ j : Fin N, p * roots j ^ 2) (k + l) := by
    simpa using sphereSOSMod_finset_sum Finset.univ
      (fun j : Fin N ↦ p * roots j ^ 2) (fun j _ ↦ hterm j)
  have hcert := hsum.add_relation_mul (p * h)
  convert hcert using 1
  rw [hdecomp, mul_add, Finset.mul_sum]
  ring


/-- Sphere SOS membership only depends on the polynomial modulo the sphere relation. -/
theorem sphereSOSMod_add_relation_mul_iff {m k : ℕ}
    (p a : MvPolynomial (Fin m) ℝ) :
    SphereSOSMod (p + sphereRelation m * a) k ↔ SphereSOSMod p k := by
  constructor
  · intro hp
    have h := hp.add_relation_mul (-a)
    convert h using 1
    all_goals ring
  · intro hp
    exact hp.add_relation_mul a

/-- Evaluation of the sphere relation vanishes on the unit sphere. -/
@[simp] theorem eval_sphereRelation_of_mem {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ sphereSet m) : MvPolynomial.eval x (sphereRelation m) = 0 := by
  rw [sphereRelation, map_sub, hx]
  simp

/-- A sphere SOS certificate evaluates nonnegatively on the unit sphere. -/
theorem SphereSOSMod.nonnegOnSphere {m k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : SphereSOSMod p k) {x : Fin m → ℝ} (hx : x ∈ sphereSet m) :
    0 ≤ MvPolynomial.eval x p := by
  obtain ⟨N, q, h, hdecomp, -⟩ := hp
  rw [hdecomp]
  simp only [map_add, map_mul, map_sum, map_pow, eval_sphereRelation_of_mem hx, zero_mul,
    add_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end SphereBallTransfers
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Defs
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Defs.lean

  Algebraic definitions for quartic convergence of the sphere SOS hierarchy.

-/





open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

variable {n : ℕ}

/-- The north pole in a positive ambient dimension. -/
def sphereNorthPole (hn : 0 < n) : Fin n → ℝ :=
  fun i ↦ if i = ⟨0, hn⟩ then 1 else 0


/-- The coordinate north pole satisfies the algebraic unit-sphere equation. -/
theorem sphereNorthPole_mem_sphereSet (hn : 0 < n) :
    sphereNorthPole hn ∈ sphereSet n := by
  simp only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X, Set.mem_setOf_eq]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [sphereNorthPole]
  · intro i _ hi
    simp [sphereNorthPole, hi]
  · simp

/-- The north pole as a point of the repository's algebraic sphere. -/
def sphereNorthPolePoint (hn : 0 < n) : sphereSet n :=
  ⟨sphereNorthPole hn, sphereNorthPole_mem_sphereSet hn⟩

/-- The algebraically defined unit sphere is nonempty in positive dimension. -/
theorem sphereSet_nonempty (hn : 0 < n) : (sphereSet n).Nonempty := by
  exact ⟨sphereNorthPole hn, sphereNorthPole_mem_sphereSet hn⟩


/-- A fixed reference point on the sphere, used after reducing center-dependent
statements by orthogonal invariance. -/
noncomputable def sphereReferencePoint (n : ℕ) (hn : 0 < n) : sphereSet n :=
  Classical.choice (sphereSet_nonempty hn).to_subtype

/-- A polynomial is nonnegative on the unit sphere. -/
def SphereNonnegative (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x ∈ sphereSet n, 0 ≤ MvPolynomial.eval x p

/-- Values of a polynomial on the unit sphere. -/
def sphereValueSet (p : MvPolynomial (Fin n) ℝ) : Set ℝ :=
  (fun x ↦ MvPolynomial.eval x p) '' sphereSet n

/-- The infimum of a polynomial on the unit sphere. -/
def spherePolyMin (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sInf (sphereValueSet p)

/-- The supremum of a polynomial on the unit sphere. -/
def spherePolyMax (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sSup (sphereValueSet p)

/-- The oscillation of a polynomial on the unit sphere. -/
def spherePolyOscillation (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  spherePolyMax p - spherePolyMin p

/-- The supremum norm of the restriction of a polynomial to the unit sphere. -/
def sphereSupNorm (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sSup (abs '' ((fun x ↦ MvPolynomial.eval x p) '' sphereSet n))

/-- The algebraic unit sphere is closed in coordinate space. -/
theorem sphereSet_isClosed : IsClosed (sphereSet n) := by
  unfold sphereSet
  exact isClosed_eq (MvPolynomial.continuous_eval _) continuous_const

/-- Every point on the unit sphere belongs to the repository's standard hypercube. -/
theorem sphereSet_subset_hypercube : sphereSet n ⊆ Hypercube n := by
  intro x hx
  rw [Hypercube_mem_iff]
  intro i
  have hsum : ∑ j : Fin n, x j ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic] using hx
  have hi : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  rw [hsum] at hi
  constructor <;> nlinarith [sq_nonneg (x i)]

/-- Compactness of the algebraically defined unit sphere. -/
theorem sphereSet_compact : IsCompact (sphereSet n) :=
  Hypercube_compact.of_isClosed_subset sphereSet_isClosed sphereSet_subset_hypercube

/-- The range of a polynomial on the sphere is compact. -/
theorem sphereValueSet_compact (p : MvPolynomial (Fin n) ℝ) :
    IsCompact (sphereValueSet p) :=
  sphereSet_compact.image (MvPolynomial.continuous_eval p)

/-- The range of a polynomial on a positive-dimensional sphere is nonempty. -/
theorem sphereValueSet_nonempty (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    (sphereValueSet p).Nonempty :=
  Set.Nonempty.image _ (sphereSet_nonempty hn)

/-- A polynomial attains its sphere infimum in positive ambient dimension. -/
theorem spherePolyMin_mem (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    ∃ x ∈ sphereSet n, MvPolynomial.eval x p = spherePolyMin p := by
  have h := (sphereValueSet_compact p).sInf_mem (sphereValueSet_nonempty hn p)
  exact h

/-- A polynomial attains its sphere supremum in positive ambient dimension. -/
theorem spherePolyMax_mem (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    ∃ x ∈ sphereSet n, MvPolynomial.eval x p = spherePolyMax p := by
  have h := (sphereValueSet_compact p).sSup_mem (sphereValueSet_nonempty hn p)
  exact h

/-- The sphere infimum is below every value on the sphere. -/
theorem spherePolyMin_le_eval (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : x ∈ sphereSet n) : spherePolyMin p ≤ MvPolynomial.eval x p := by
  exact csInf_le (sphereValueSet_compact p).bddBelow ⟨x, hx, rfl⟩

/-- Every value on the sphere is below the sphere supremum. -/
theorem eval_le_spherePolyMax (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : x ∈ sphereSet n) : MvPolynomial.eval x p ≤ spherePolyMax p := by
  exact le_csSup (sphereValueSet_compact p).bddAbove ⟨x, hx, rfl⟩

/-- On a positive-dimensional sphere, the minimum is at most the maximum. -/
theorem spherePolyMin_le_spherePolyMax (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) : spherePolyMin p ≤ spherePolyMax p := by
  exact csInf_le_csSup (sphereValueSet_nonempty hn p)
    (sphereValueSet_compact p).bddBelow (sphereValueSet_compact p).bddAbove

/-- Pointwise control by the restriction sup norm. -/
theorem sphereSupNorm_eval_le (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : x ∈ sphereSet n) : |MvPolynomial.eval x p| ≤ sphereSupNorm p := by
  unfold sphereSupNorm
  exact le_csSup
    ((sphereValueSet_compact p).image continuous_abs).bddAbove
    ⟨MvPolynomial.eval x p, ⟨x, hx, rfl⟩, rfl⟩

/-- The restriction sup norm is nonnegative in positive ambient dimension. -/
theorem sphereSupNorm_nonneg (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ sphereSupNorm p := by
  obtain ⟨x, hx⟩ := sphereSet_nonempty hn
  exact (abs_nonneg (MvPolynomial.eval x p)).trans (sphereSupNorm_eval_le p x hx)

/-- A uniform pointwise estimate bounds the restriction sup norm. -/
theorem sphereSupNorm_le_of_bound (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (h : ∀ x ∈ sphereSet n, |MvPolynomial.eval x p| ≤ c) :
    sphereSupNorm p ≤ c := by
  unfold sphereSupNorm
  apply csSup_le
  · exact (sphereSet_nonempty hn).image _ |>.image _
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact h x hx

/-- The sphere sup norm is attained in positive ambient dimension. -/
theorem sphereSupNorm_mem (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    ∃ x ∈ sphereSet n, |MvPolynomial.eval x p| = sphereSupNorm p := by
  have hcompact := (sphereValueSet_compact p).image continuous_abs
  have hnonempty := (sphereValueSet_nonempty hn p).image abs
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hcompact.sSup_mem hnonempty
  exact ⟨x, hx, hy⟩

/-- The zero polynomial has zero sphere sup norm. -/
@[simp] theorem sphereSupNorm_zero (hn : 0 < n) :
    sphereSupNorm (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  apply le_antisymm
  · apply sphereSupNorm_le_of_bound hn
    simp
  · exact sphereSupNorm_nonneg hn 0

/-- Negating an ambient polynomial does not change its sphere sup norm. -/
@[simp] theorem sphereSupNorm_neg (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (-p) = sphereSupNorm p := by
  apply le_antisymm
  · apply sphereSupNorm_le_of_bound hn
    intro x hx
    simpa using sphereSupNorm_eval_le p x hx
  · apply sphereSupNorm_le_of_bound hn
    intro x hx
    simpa using sphereSupNorm_eval_le (-p) x hx

/-- Triangle inequality for the sphere restriction sup norm. -/
theorem sphereSupNorm_add_le (hn : 0 < n) (p q : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (p + q) ≤ sphereSupNorm p + sphereSupNorm q := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  calc
    |MvPolynomial.eval x (p + q)| = |MvPolynomial.eval x p + MvPolynomial.eval x q| := by
      rw [map_add]
    _ ≤ |MvPolynomial.eval x p| + |MvPolynomial.eval x q| := abs_add_le _ _
    _ ≤ sphereSupNorm p + sphereSupNorm q :=
      add_le_add (sphereSupNorm_eval_le p x hx) (sphereSupNorm_eval_le q x hx)

/-- Subadditivity for polynomial differences. -/
theorem sphereSupNorm_sub_le (hn : 0 < n) (p q : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (p - q) ≤ sphereSupNorm p + sphereSupNorm q := by
  rw [sub_eq_add_neg]
  exact (sphereSupNorm_add_le hn p (-q)).trans_eq (congrArg (sphereSupNorm p + ·)
    (sphereSupNorm_neg hn q))

/-- Absolute homogeneity of the sphere restriction sup norm. -/
theorem sphereSupNorm_smul (hn : 0 < n) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (c • p) = |c| * sphereSupNorm p := by
  apply le_antisymm
  · apply sphereSupNorm_le_of_bound hn
    intro x hx
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, abs_mul]
    exact mul_le_mul_of_nonneg_left (sphereSupNorm_eval_le p x hx) (abs_nonneg c)
  · obtain ⟨x, hx, hmax⟩ := sphereSupNorm_mem hn p
    have h := sphereSupNorm_eval_le (c • p) x hx
    simpa only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, abs_mul, hmax] using h

/-- The sphere restriction supremum is packaged as a genuine seminorm on ambient
polynomials.  Its kernel consists of polynomials vanishing on the sphere. -/
def sphereSupSeminorm (hn : 0 < n) : Seminorm ℝ (MvPolynomial (Fin n) ℝ) :=
  Seminorm.of sphereSupNorm (sphereSupNorm_add_le hn) fun c p ↦ by
    simpa only [Real.norm_eq_abs] using sphereSupNorm_smul hn c p

@[simp] theorem sphereSupSeminorm_apply (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereSupSeminorm hn p = sphereSupNorm p := rfl


/-- Sphere nonnegativity is equivalent to nonnegativity of the attained minimum. -/
theorem sphereNonnegative_iff_min_nonnegative (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    SphereNonnegative p ↔ 0 ≤ spherePolyMin p := by
  constructor
  · intro hp
    obtain ⟨x, hx, hmin⟩ := spherePolyMin_mem hn p
    rw [← hmin]
    exact hp x hx
  · intro hmin x hx
    exact hmin.trans (spherePolyMin_le_eval p x hx)

/-- Centering at the sphere minimum produces a sphere-nonnegative polynomial. -/
theorem centerAtSphereMin_nonnegative (p : MvPolynomial (Fin n) ℝ) :
    SphereNonnegative (p - MvPolynomial.C (spherePolyMin p)) := by
  intro x hx
  simp only [map_sub, eval_C]
  exact sub_nonneg.mpr (spherePolyMin_le_eval p x hx)

/-- The sup norm after centering at the minimum is exactly the sphere oscillation. -/
theorem sphereSupNorm_center_eq_oscillation (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (p - MvPolynomial.C (spherePolyMin p)) =
      spherePolyOscillation p := by
  apply le_antisymm
  · apply sphereSupNorm_le_of_bound hn
    intro x hx
    simp only [map_sub, eval_C]
    rw [abs_of_nonneg (sub_nonneg.mpr (spherePolyMin_le_eval p x hx))]
    exact sub_le_sub_right (eval_le_spherePolyMax p x hx) _
  · obtain ⟨x, hx, hmax⟩ := spherePolyMax_mem hn p
    have h := sphereSupNorm_eval_le
      (p - MvPolynomial.C (spherePolyMin p)) x hx
    simp only [map_sub, eval_C, hmax] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (spherePolyMin_le_spherePolyMax hn p))] at h
    exact h

/-- Sphere oscillation is nonnegative in positive ambient dimension. -/
theorem spherePolyOscillation_nonneg (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) : 0 ≤ spherePolyOscillation p := by
  exact sub_nonneg.mpr (spherePolyMin_le_spherePolyMax hn p)

/-- Adding a constant translates the sphere minimum by that constant. -/
theorem spherePolyMin_add_const (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    spherePolyMin (p + MvPolynomial.C c) = spherePolyMin p + c := by
  obtain ⟨xmin, hxmin, hpmin⟩ := spherePolyMin_mem hn p
  obtain ⟨ymin, hymin, hpcmin⟩ := spherePolyMin_mem hn (p + MvPolynomial.C c)
  apply le_antisymm
  · have h := spherePolyMin_le_eval (p + MvPolynomial.C c) xmin hxmin
    simpa only [map_add, eval_C, hpmin] using h
  · have h := spherePolyMin_le_eval p ymin hymin
    simp only [map_add, eval_C] at hpcmin
    linarith

/-- Adding a constant translates the sphere maximum by that constant. -/
theorem spherePolyMax_add_const (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    spherePolyMax (p + MvPolynomial.C c) = spherePolyMax p + c := by
  obtain ⟨xmax, hxmax, hpmax⟩ := spherePolyMax_mem hn p
  obtain ⟨ymax, hymax, hpcmax⟩ := spherePolyMax_mem hn (p + MvPolynomial.C c)
  apply le_antisymm
  · have h := eval_le_spherePolyMax p ymax hymax
    simp only [map_add, eval_C] at hpcmax
    linarith
  · have h := eval_le_spherePolyMax (p + MvPolynomial.C c) xmax hxmax
    simpa only [map_add, eval_C, hpmax] using h

/-- Sphere oscillation is invariant under addition of constants. -/
@[simp] theorem spherePolyOscillation_add_const (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    spherePolyOscillation (p + MvPolynomial.C c) = spherePolyOscillation p := by
  rw [spherePolyOscillation, spherePolyMin_add_const hn, spherePolyMax_add_const hn,
    spherePolyOscillation]
  ring

/-- Centering at the minimum removes any previously added constant exactly. -/
theorem centerAtSphereMin_add_const (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    p + MvPolynomial.C c -
        MvPolynomial.C (spherePolyMin (p + MvPolynomial.C c)) =
      p - MvPolynomial.C (spherePolyMin p) := by
  rw [spherePolyMin_add_const hn]
  simp only [map_add]
  ring




/-- The partial derivative of the sphere quadratic has the expected linear form. -/
theorem pderiv_sphereQuadratic (i : Fin n) :
    pderiv i (sphereQuadratic n) = 2 * X i := by
  classical
  unfold sphereQuadratic
  simp only [map_sum, pderiv_pow, Nat.cast_ofNat, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The constant term in the sphere relation has zero partial derivative. -/
@[simp] theorem pderiv_sphereRelation (i : Fin n) :
    pderiv i (sphereRelation n) = 2 * X i := by
  rw [sphereRelation, map_sub, pderiv_sphereQuadratic]
  simp

/-- A partial derivative lowers total degree by one (with truncated subtraction for
constants).  This support-level lemma is absent from the pinned Mathlib API. -/
theorem totalDegree_pderiv_le_pred (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, pderiv_monomial]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  by_cases hsi : s i = 0
  · simp [hsi]
  · calc
      (monomial (s - Finsupp.single i 1) (coeff s p * ↑(s i))).totalDegree
          ≤ (s - Finsupp.single i 1).sum fun _ e ↦ e :=
        MvPolynomial.totalDegree_monomial_le _ _
      _ ≤ p.totalDegree - 1 := by
        have hsumlt :
            (s - Finsupp.single i 1).sum (fun _ e ↦ e) <
              s.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          apply Finset.sum_lt_sum
          · intro j _
            exact Nat.sub_le _ _
          · refine ⟨i, Finset.mem_univ _, ?_⟩
            have hpos : 0 < s i := by omega
            have hsub : s i - 1 < s i := Nat.sub_lt hpos (by omega)
            simpa using hsub
        have hsdeg : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
          MvPolynomial.le_totalDegree hs
        omega

/-- The infinitesimal coordinate rotation `x_i ∂_j - x_j ∂_i`. -/
def rotationDeriv (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  X i * pderiv j p - X j * pderiv i p
@[simp] theorem rotationDeriv_zero (i j : Fin n) :
    rotationDeriv i j (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  simp [rotationDeriv]

@[simp] theorem rotationDeriv_add (i j : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    rotationDeriv i j (p + q) = rotationDeriv i j p + rotationDeriv i j q := by
  simp only [rotationDeriv, map_add]
  ring

@[simp] theorem rotationDeriv_neg (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    rotationDeriv i j (-p) = -rotationDeriv i j p := by
  simp only [rotationDeriv, map_neg]
  ring

@[simp] theorem rotationDeriv_smul (i j : Fin n) (c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    rotationDeriv i j (c • p) = c • rotationDeriv i j p := by
  simp only [MvPolynomial.smul_eq_C_mul, rotationDeriv, pderiv_mul, pderiv_C, zero_mul,
    zero_add]
  ring

/-- Coordinate rotation derivations preserve the ambient total-degree bound. -/
theorem rotationDeriv_totalDegree_le (i j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    (rotationDeriv i j p).totalDegree ≤ p.totalDegree := by
  by_cases hp : p.totalDegree = 0
  · have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp
    rw [hpC]
    simp [rotationDeriv]
  · have hdegree : 1 ≤ p.totalDegree := by omega
    have hleft :
        (X i * pderiv j p).totalDegree ≤ p.totalDegree := by
      calc
        (X i * pderiv j p).totalDegree
            ≤ (X i : MvPolynomial (Fin n) ℝ).totalDegree +
                (pderiv j p).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + (p.totalDegree - 1) := by
          rw [MvPolynomial.totalDegree_X]
          exact Nat.add_le_add_left (totalDegree_pderiv_le_pred j p) 1
        _ = p.totalDegree := by omega
    have hright :
        (X j * pderiv i p).totalDegree ≤ p.totalDegree := by
      calc
        (X j * pderiv i p).totalDegree
            ≤ (X j : MvPolynomial (Fin n) ℝ).totalDegree +
                (pderiv i p).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + (p.totalDegree - 1) := by
          rw [MvPolynomial.totalDegree_X]
          exact Nat.add_le_add_left (totalDegree_pderiv_le_pred i p) 1
        _ = p.totalDegree := by omega
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hleft hright)


/-- Coordinate rotations annihilate the defining equation of the sphere. -/
@[simp] theorem rotationDeriv_sphereRelation (i j : Fin n) :
    rotationDeriv i j (sphereRelation n) = 0 := by
  unfold rotationDeriv
  rw [pderiv_sphereRelation, pderiv_sphereRelation]
  ring

/-- Coordinate rotations preserve the ideal generated by the sphere relation. -/
theorem rotationDeriv_relation_mul (i j : Fin n) (a : MvPolynomial (Fin n) ℝ) :
    rotationDeriv i j (sphereRelation n * a) = sphereRelation n * rotationDeriv i j a := by
  unfold rotationDeriv
  simp only [pderiv_mul, pderiv_sphereRelation]
  ring

/-- Applying a coordinate rotation to congruent sphere polynomials preserves congruence. -/
theorem rotationDeriv_add_relation_mul (i j : Fin n) (p a : MvPolynomial (Fin n) ℝ) :
    rotationDeriv i j (p + sphereRelation n * a) =
      rotationDeriv i j p + sphereRelation n * rotationDeriv i j a := by
  unfold rotationDeriv
  simp only [map_add, pderiv_mul, pderiv_sphereRelation]
  ring

/-- The restriction sup norm is unchanged by a multiple of the sphere relation. -/
theorem sphereSupNorm_add_relation_mul (p a : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (p + sphereRelation n * a) = sphereSupNorm p := by
  unfold sphereSupNorm
  apply congrArg sSup
  apply congrArg (Set.image abs)
  apply Set.image_congr
  intro x hx
  simp [map_add, map_mul, eval_sphereRelation_of_mem hx]

/-- Every multiple of the sphere equation vanishes in the restriction sup seminorm. -/
@[simp] theorem sphereSupNorm_relation_mul (hn : 0 < n)
    (a : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (sphereRelation n * a) = 0 := by
  have h := sphereSupNorm_add_relation_mul
    (0 : MvPolynomial (Fin n) ℝ) a
  simpa only [zero_add, sphereSupNorm_zero hn] using h

/-- A finite rotation-derivative norm containing all words of length at most `k`.

The recursive sum convention keeps all rotation words of length at most `k`. -/
def sphereRotNorm : ℕ → MvPolynomial (Fin n) ℝ → ℝ
  | 0, p => sphereSupNorm p
  | k + 1, p =>
      sphereRotNorm k p + ∑ i : Fin n, ∑ j : Fin n, sphereRotNorm k (rotationDeriv i j p)

/-- Every rotation norm is nonnegative on a positive-dimensional sphere. -/
theorem sphereRotNorm_nonneg (hn : 0 < n) (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ sphereRotNorm k p := by
  induction k generalizing p with
  | zero => exact sphereSupNorm_nonneg hn p
  | succ k ih =>
      exact add_nonneg (ih p)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ih (rotationDeriv i j p))


/-- The zeroth-order sphere sup norm is one of the nonnegative summands in
every iterated rotational norm. -/
theorem sphereSupNorm_le_sphereRotNorm (hn : 0 < n) (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm p ≤ sphereRotNorm k p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [sphereRotNorm]
      exact ih.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          sphereRotNorm_nonneg hn k (rotationDeriv i j p)))

/-- Every rotation norm vanishes on the zero polynomial. -/
@[simp] theorem sphereRotNorm_zero (hn : 0 < n) (k : ℕ) :
    sphereRotNorm k (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  induction k with
  | zero => exact sphereSupNorm_zero hn
  | succ k ih =>
      simp [sphereRotNorm, ih]

/-- Triangle inequality for every finite rotation norm. -/
theorem sphereRotNorm_add_le (hn : 0 < n) (k : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    sphereRotNorm k (p + q) ≤ sphereRotNorm k p + sphereRotNorm k q := by
  induction k generalizing p q with
  | zero => exact sphereSupNorm_add_le hn p q
  | succ k ih =>
      simp only [sphereRotNorm, rotationDeriv_add]
      calc
        sphereRotNorm k (p + q) +
              ∑ i : Fin n, ∑ j : Fin n,
                sphereRotNorm k (rotationDeriv i j p + rotationDeriv i j q)
            ≤ (sphereRotNorm k p + sphereRotNorm k q) +
              ∑ i : Fin n, ∑ j : Fin n,
                (sphereRotNorm k (rotationDeriv i j p) +
                  sphereRotNorm k (rotationDeriv i j q)) := by
                apply add_le_add (ih p q)
                apply Finset.sum_le_sum
                intro i _
                apply Finset.sum_le_sum
                intro j _
                exact ih _ _
        _ = (sphereRotNorm k p +
              ∑ i : Fin n, ∑ j : Fin n, sphereRotNorm k (rotationDeriv i j p)) +
            (sphereRotNorm k q +
              ∑ i : Fin n, ∑ j : Fin n, sphereRotNorm k (rotationDeriv i j q)) := by
                simp only [Finset.sum_add_distrib]
                ring

/-- Negation leaves every finite rotation norm unchanged. -/
@[simp] theorem sphereRotNorm_neg (hn : 0 < n) (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) : sphereRotNorm k (-p) = sphereRotNorm k p := by
  induction k generalizing p with
  | zero => exact sphereSupNorm_neg hn p
  | succ k ih =>
      simp [sphereRotNorm, ih]

/-- Absolute homogeneity of every finite rotation norm. -/
theorem sphereRotNorm_smul (hn : 0 < n) (k : ℕ) (c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereRotNorm k (c • p) = |c| * sphereRotNorm k p := by
  induction k generalizing p with
  | zero => exact sphereSupNorm_smul hn c p
  | succ k ih =>
      simp only [sphereRotNorm, rotationDeriv_smul, ih]
      rw [mul_add]
      apply congrArg (|c| * sphereRotNorm k p + ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]


/-- Every iterated rotation norm depends only on the restriction to the sphere. -/
theorem sphereRotNorm_add_relation_mul (k : ℕ) (p a : MvPolynomial (Fin n) ℝ) :
    sphereRotNorm k (p + sphereRelation n * a) = sphereRotNorm k p := by
  induction k generalizing p a with
  | zero => exact sphereSupNorm_add_relation_mul p a
  | succ k ih =>
      simp only [sphereRotNorm]
      rw [ih]
      apply congrArg (sphereRotNorm k p + ·)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [rotationDeriv_add_relation_mul, ih]


/-- The explicit sphere `C⁶` norm used in the formal certificate theorem. -/
def sphereC6Norm (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sphereRotNorm 6 p

/-- The explicit sphere C6 norm is nonnegative. -/
theorem sphereC6Norm_nonneg (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ sphereC6Norm p :=
  sphereRotNorm_nonneg hn 6 p

@[simp] theorem sphereC6Norm_zero (hn : 0 < n) :
    sphereC6Norm (0 : MvPolynomial (Fin n) ℝ) = 0 :=
  sphereRotNorm_zero hn 6

@[simp] theorem sphereC6Norm_neg (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    sphereC6Norm (-p) = sphereC6Norm p :=
  sphereRotNorm_neg hn 6 p

theorem sphereC6Norm_add_le (hn : 0 < n) (p q : MvPolynomial (Fin n) ℝ) :
    sphereC6Norm (p + q) ≤ sphereC6Norm p + sphereC6Norm q :=
  sphereRotNorm_add_le hn 6 p q

theorem sphereC6Norm_sub_le (hn : 0 < n) (p q : MvPolynomial (Fin n) ℝ) :
    sphereC6Norm (p - q) ≤ sphereC6Norm p + sphereC6Norm q := by
  rw [sub_eq_add_neg]
  exact (sphereC6Norm_add_le hn p (-q)).trans_eq
    (congrArg (sphereC6Norm p + ·) (sphereC6Norm_neg hn q))

theorem sphereC6Norm_smul (hn : 0 < n) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    sphereC6Norm (c • p) = |c| * sphereC6Norm p :=
  sphereRotNorm_smul hn 6 c p

/-- The explicit rotational C6 quantity is a seminorm, allowing the
finite-dimensional comparison layer to use Mathlib's seminorm API directly. -/
def sphereC6Seminorm (hn : 0 < n) : Seminorm ℝ (MvPolynomial (Fin n) ℝ) :=
  Seminorm.of sphereC6Norm (sphereC6Norm_add_le hn) fun c p ↦ by
    simpa only [Real.norm_eq_abs] using sphereC6Norm_smul hn c p

@[simp] theorem sphereC6Seminorm_apply (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereC6Seminorm hn p = sphereC6Norm p := rfl


/-- The formal `C⁶` norm is independent of the ambient representative modulo the sphere. -/
theorem sphereC6Norm_add_relation_mul (p a : MvPolynomial (Fin n) ℝ) :
    sphereC6Norm (p + sphereRelation n * a) = sphereC6Norm p :=
  sphereRotNorm_add_relation_mul 6 p a

/-- Every multiple of the sphere equation vanishes in the rotational C6 seminorm. -/
@[simp] theorem sphereC6Norm_relation_mul (hn : 0 < n)
    (a : MvPolynomial (Fin n) ℝ) :
    sphereC6Norm (sphereRelation n * a) = 0 := by
  have h := sphereC6Norm_add_relation_mul
    (0 : MvPolynomial (Fin n) ℝ) a
  simpa only [zero_add, sphereC6Norm_zero hn] using h

/-- A sphere SOS certificate implies sphere nonnegativity. -/
theorem SphereSOSMod.sphereNonnegative {p : MvPolynomial (Fin n) ℝ} {r : ℕ}
    (hp : SphereSOSMod p r) : SphereNonnegative p := by
  intro x hx
  exact hp.nonnegOnSphere hx

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Assembly
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Assembly.lean

  Algebraic assembly of quartic approximation and degree-linear repair.

  This module packages the conditional intermediate results used by the final sphere theorem.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

variable {n : ℕ}

/-- Quartic approximation by ordinary degree-bounded sums of squares. -/
def HasQuarticSOSApproximation (F : MvPolynomial (Fin n) ℝ) (M C : ℝ)
    (b k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k →
    ∃ Q : MvPolynomial (Fin n) ℝ,
      Nonempty (DegreeBoundedSOS Q (b * k)) ∧ sphereSupNorm (F - Q) ≤ C * M / (k : ℝ) ^ 4

/-- Zero as an ordinary SOS with any prescribed square-root degree bound. -/
def DegreeBoundedSOS.zero (n r : ℕ) :
    DegreeBoundedSOS (0 : MvPolynomial (Fin n) ℝ) r where
  N := 1
  P := fun _ ↦ 0
  decomp := by simp
  degree := by simp

/-- Multiplication by a nonnegative real scalar preserves both an SOS witness
and its square-root degree bound. -/
noncomputable def DegreeBoundedSOS.nonnegScale
    {r : ℕ} {Q : MvPolynomial (Fin n) ℝ}
    (hQ : DegreeBoundedSOS Q r) (c : ℝ) (hc : 0 ≤ c) :
    DegreeBoundedSOS (MvPolynomial.C c * Q) r where
  N := hQ.N
  P := fun i ↦ MvPolynomial.C (Real.sqrt c) * hQ.P i
  decomp := by
    calc
      MvPolynomial.C c * Q =
          MvPolynomial.C c * ∑ i : Fin hQ.N, (hQ.P i) ^ 2 := by
            exact congrArg (MvPolynomial.C c * ·) hQ.decomp
      _ = ∑ i : Fin hQ.N,
          (MvPolynomial.C (Real.sqrt c) * hQ.P i) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [mul_pow, ← MvPolynomial.C_pow]
            rw [Real.sq_sqrt hc]
  degree := by
    intro i
    calc
      (MvPolynomial.C (Real.sqrt c) * hQ.P i).totalDegree ≤
          (MvPolynomial.C (Real.sqrt c)).totalDegree + (hQ.P i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ r := by simpa using hQ.degree i

/-- Every degree-`D` residual can be repaired at root degree linear in `D`. -/
def HasDegreeLinearRepair (A : ℕ) : Prop :=
  ∀ (D : ℕ) (h : MvPolynomial (Fin n) ℝ),
    1 ≤ D → h.totalDegree ≤ D →
      SphereSOSMod (h + MvPolynomial.C (2 * sphereSupNorm h)) (A * D)

/-- Fixed-resolution certificate assembly from the two substantive interfaces. -/
theorem assembleQuarticCertificateAt
    {F : MvPolynomial (Fin n) ℝ} {M C : ℝ} {A b k₀ d k : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hdeg : F.totalDegree ≤ d)
    (hk : max k₀ (max d 1) ≤ k) (happrox : HasQuarticSOSApproximation F M C b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    SphereSOSMod (F + MvPolynomial.C (2 * C * M / (k : ℝ) ^ 4)) (2 * A * b * k) := by
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hdk : d ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right k₀ _)) hk
  have hkpos : 1 ≤ k := le_trans (le_trans (le_max_right d 1) (le_max_right k₀ _)) hk
  obtain ⟨Q, ⟨hQ⟩, herr⟩ := happrox k hk₀
  let h := F - Q
  have hQdeg : Q.totalDegree ≤ 2 * (b * k) := hQ.totalDegree_le_two_mul
  have hk_bk : k ≤ b * k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k hb
  have hbk_two : b * k ≤ 2 * (b * k) := by omega
  have hFdeg : F.totalDegree ≤ 2 * (b * k) :=
    hdeg.trans (hdk.trans (hk_bk.trans hbk_two))
  have hhdeg : h.totalDegree ≤ 2 * (b * k) := by
    exact (MvPolynomial.totalDegree_sub F Q).trans (max_le hFdeg hQdeg)
  have hbkpos : 0 < b * k := Nat.mul_pos (by omega) (by omega)
  have hDpos : 1 ≤ 2 * (b * k) := by omega
  have hrepair' := hrepair (2 * (b * k)) h hDpos hhdeg
  have hrepairCert :
      SphereSOSMod (h + MvPolynomial.C (2 * sphereSupNorm h)) (2 * A * b * k) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hrepair'
  have hQCert : SphereSOSMod Q (2 * A * b * k) := by
    have hbase : SphereSOSMod Q (b * k) :=
      SphereBallTransfers.DegreeBoundedSOS.toSphereSOSMod hQ
    have hfactor : 1 ≤ 2 * A := by omega
    apply hbase.mono
    simpa only [one_mul, Nat.mul_assoc] using Nat.mul_le_mul_right (b * k) hfactor
  have herr' : sphereSupNorm h ≤ C * M / (k : ℝ) ^ 4 := by
    simpa only [h] using herr
  have hextra : 0 ≤ 2 * C * M / (k : ℝ) ^ 4 - 2 * sphereSupNorm h := by
    calc
      0 ≤ 2 * (C * M / (k : ℝ) ^ 4 - sphereSupNorm h) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr herr')
      _ = 2 * C * M / (k : ℝ) ^ 4 - 2 * sphereSupNorm h := by ring
  have hconst :
      SphereSOSMod
        (MvPolynomial.C (2 * C * M / (k : ℝ) ^ 4 - 2 * sphereSupNorm h) :
          MvPolynomial (Fin n) ℝ)
        (2 * A * b * k) :=
    sphereSOSMod_const hextra
  have hsum := (hrepairCert.add hQCert).add hconst
  convert hsum using 1
  dsimp [h]
  simp only [map_sub]
  ring

/-- At hierarchy orders exactly divisible by the assembly degree factor, the fixed-resolution
estimate has the expected inverse fourth power of the hierarchy order. -/
theorem assembleQuarticCertificateAtDivisibleOrder
    {F : MvPolynomial (Fin n) ℝ} {M C : ℝ} {A b k₀ d k : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hdeg : F.totalDegree ≤ d)
    (hk : max k₀ (max d 1) ≤ k) (happrox : HasQuarticSOSApproximation F M C b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    SphereSOSMod
      (F + MvPolynomial.C
        (2 * C * M * (((2 * A * b : ℕ) : ℝ) ^ 4) /
          (((2 * A * b * k : ℕ) : ℝ) ^ 4)))
      (2 * A * b * k) := by
  have hkpos : 0 < k := by
    have : 1 ≤ k := le_trans (le_max_right d 1) ((le_max_right k₀ _).trans hk)
    omega
  have hA0 : (A : ℝ) ≠ 0 := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hepsilon :
      2 * C * M * (((2 * A * b : ℕ) : ℝ) ^ 4) /
          (((2 * A * b * k : ℕ) : ℝ) ^ 4) =
        2 * C * M / (k : ℝ) ^ 4 := by
    push_cast
    field_simp [hA0, hb0, hk0]
  rw [hepsilon]
  exact assembleQuarticCertificateAt hA hb hdeg hk happrox hrepair

/-- The fixed-resolution assembly gives an inverse-fourth-power certificate at every
sufficiently large hierarchy order.  Passing from an arbitrary order `r` to the
largest construction order below it costs at most the explicit factor
`(2 * (2 * A * b)) ^ 4`. -/
theorem assembleQuarticCertificateAtArbitraryOrder
    {F : MvPolynomial (Fin n) ℝ} {M C : ℝ} {A b k₀ d r : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hdeg : F.totalDegree ≤ d)
    (hr : (2 * A * b) * max k₀ (max d 1) ≤ r)
    (happrox : HasQuarticSOSApproximation F M C b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    SphereSOSMod
      (F + MvPolynomial.C
        (2 * C * M * (((2 * (2 * A * b) : ℕ) : ℝ) ^ 4) / (r : ℝ) ^ 4))
      r := by
  let s : ℕ := 2 * A * b
  let k : ℕ := r / s
  have hs : 0 < s := by
    dsimp [s]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hk :
      max k₀ (max d 1) ≤ k := by
    apply (Nat.le_div_iff_mul_le hs).2
    simpa only [s, Nat.mul_comm] using hr
  have hkpos : 0 < k := by
    have hkone : 1 ≤ k :=
      (le_max_right d 1).trans ((le_max_right k₀ (max d 1)).trans hk)
    omega
  have horder : s * k ≤ r := by
    have hfloor := Nat.div_mul_le_self r s
    simpa only [k, Nat.mul_comm] using hfloor
  have hbase :
      SphereSOSMod (F + MvPolynomial.C (2 * C * M / (k : ℝ) ^ 4)) (s * k) := by
    simpa only [s] using
      assembleQuarticCertificateAt hA hb hdeg hk happrox hrepair
  have hbaseAtR :
      SphereSOSMod (F + MvPolynomial.C (2 * C * M / (k : ℝ) ^ 4)) r :=
    hbase.mono horder
  have hrlt : r < s * (k + 1) := by
    simpa only [k] using Nat.lt_mul_div_succ r hs
  have hkdouble : k + 1 ≤ 2 * k := by omega
  have hnext : s * (k + 1) ≤ 2 * s * k := by
    calc
      s * (k + 1) ≤ s * (2 * k) := Nat.mul_le_mul_left s hkdouble
      _ = 2 * s * k := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
  have hrle : r ≤ 2 * s * k :=
    (Nat.le_of_lt hrlt).trans hnext
  have hrpos : 0 < r := by
    exact lt_of_lt_of_le (Nat.mul_pos hs hkpos) horder
  have hrleReal : (r : ℝ) ≤ ((2 * s * k : ℕ) : ℝ) := by
    exact_mod_cast hrle
  have hpow :
      (r : ℝ) ^ 4 ≤ (((2 * s : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ 4 := by
    calc
      (r : ℝ) ^ 4 ≤ (((2 * s * k : ℕ) : ℝ) ^ 4) :=
        pow_le_pow_left₀ (by positivity) hrleReal 4
      _ = (((2 * s : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ 4 := by
        push_cast
        ring
  have hepsilon :
      2 * C * M / (k : ℝ) ^ 4 ≤
        2 * C * M * (((2 * s : ℕ) : ℝ) ^ 4) / (r : ℝ) ^ 4 := by
    apply (div_le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 4)
      (by positivity : 0 < (r : ℝ) ^ 4)).2
    calc
      (2 * C * M) * (r : ℝ) ^ 4 ≤
          (2 * C * M) * ((((2 * s : ℕ) : ℝ) ^ 4) * (k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * C * M * (((2 * s : ℕ) : ℝ) ^ 4)) * (k : ℝ) ^ 4 := by ring
  have hconst :
      SphereSOSMod
        (MvPolynomial.C
          (2 * C * M * (((2 * s : ℕ) : ℝ) ^ 4) / (r : ℝ) ^ 4 -
            2 * C * M / (k : ℝ) ^ 4) :
          MvPolynomial (Fin n) ℝ)
        r :=
    sphereSOSMod_const (sub_nonneg.mpr hepsilon)
  have hsum := hbaseAtR.add hconst
  convert hsum using 1
  simp only [map_sub]
  ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FiniteErrorAssembly
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/FiniteErrorAssembly.lean

  Algebraic and pointwise assembly of finitely many filtered square roots.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

/-- A finite family of polynomials with uniformly bounded degree gives an
ordinary degree-bounded SOS. -/
def DegreeBoundedSOS.ofFinSquares {n N r : ℕ}
    (P : Fin N → MvPolynomial (Fin n) ℝ)
    (hdegree : ∀ i, (P i).totalDegree ≤ r) :
    DegreeBoundedSOS (∑ i, (P i) ^ 2) r where
  N := N
  P := P
  decomp := rfl
  degree := hdegree

/-- The exact error identity used after applying the Boolean filter to each
retained smooth square root. -/
theorem finite_square_error_identity {n N : ℕ}
    (F : MvPolynomial (Fin n) ℝ)
    (a e : Fin N → MvPolynomial (Fin n) ℝ) :
    (∑ i, (a i + e i) ^ 2) - F =
      2 * (∑ i, a i * e i) + (∑ i, (e i) ^ 2) -
        (F - ∑ i, (a i) ^ 2) := by
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Real-valued form of the finite-square error identity, used pointwise for
smooth retained roots. -/
theorem real_finite_square_error_identity {N : ℕ}
    (F : ℝ) (a e : Fin N → ℝ) :
    (∑ i, (a i + e i) ^ 2) - F =
      2 * (∑ i, a i * e i) + (∑ i, (e i) ^ 2) -
        (F - ∑ i, (a i) ^ 2) := by
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum]
  ring


/-- If the discarded remainder, the root-error cross term, and the squared
root errors are bounded pointwise, their finite sum has the corresponding
sphere sup-norm bound. This is the polynomial-independent summation step in
the finite-resolution approximation argument. -/
theorem finite_square_approximation_bound {n N : ℕ} (hn : 0 < n)
    (F : MvPolynomial (Fin n) ℝ)
    (a e : Fin N → MvPolynomial (Fin n) ℝ)
    (crossErr squareErr remainderErr : ℝ)
    (hcross : ∀ x ∈ sphereSet n,
      ∑ i, |MvPolynomial.eval x (a i) * MvPolynomial.eval x (e i)| ≤ crossErr)
    (hsquare : ∀ x ∈ sphereSet n,
      ∑ i, (MvPolynomial.eval x (e i)) ^ 2 ≤ squareErr)
    (hremainder : ∀ x ∈ sphereSet n,
      |MvPolynomial.eval x (F - ∑ i, (a i) ^ 2)| ≤ remainderErr) :
    sphereSupNorm (F - ∑ i, (a i + e i) ^ 2) ≤
      2 * crossErr + squareErr + remainderErr := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  have hcrossAbs :
      |∑ i, MvPolynomial.eval x (a i) * MvPolynomial.eval x (e i)| ≤
        crossErr :=
    (abs_sum_le_sum_abs _ _).trans (hcross x hx)
  have hsquareNonneg :
      0 ≤ ∑ i, (MvPolynomial.eval x (e i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc
    |MvPolynomial.eval x (F - ∑ i, (a i + e i) ^ 2)| =
        |MvPolynomial.eval x ((∑ i, (a i + e i) ^ 2) - F)| := by
          rw [map_sub, map_sub, abs_sub_comm]
    _ = |MvPolynomial.eval x
          (2 * (∑ i, a i * e i) + (∑ i, (e i) ^ 2) -
            (F - ∑ i, (a i) ^ 2))| := by
          rw [finite_square_error_identity]
    _ = |2 * (∑ i, MvPolynomial.eval x (a i) * MvPolynomial.eval x (e i)) +
          (∑ i, (MvPolynomial.eval x (e i)) ^ 2) -
          MvPolynomial.eval x (F - ∑ i, (a i) ^ 2)| := by
          simp only [map_sub, map_sum, map_pow, map_add, map_mul]
          norm_num
    _ ≤ |2 * (∑ i, MvPolynomial.eval x (a i) * MvPolynomial.eval x (e i))| +
          |∑ i, (MvPolynomial.eval x (e i)) ^ 2| +
          |MvPolynomial.eval x (F - ∑ i, (a i) ^ 2)| := by
          apply (abs_sub _ _).trans
          exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * crossErr + squareErr + remainderErr := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hsquareNonneg]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hcrossAbs (by norm_num))
              (hsquare x hx))
            (hremainder x hx)

/-- The preceding pointwise estimate, packaged with its explicit finite SOS
witness and root-degree bound. -/
theorem finite_square_approximation {n N r : ℕ} (hn : 0 < n)
    (F : MvPolynomial (Fin n) ℝ)
    (a e : Fin N → MvPolynomial (Fin n) ℝ)
    (crossErr squareErr remainderErr : ℝ)
    (hdegree : ∀ i, (a i + e i).totalDegree ≤ r)
    (hcross : ∀ x ∈ sphereSet n,
      ∑ i, |MvPolynomial.eval x (a i) * MvPolynomial.eval x (e i)| ≤ crossErr)
    (hsquare : ∀ x ∈ sphereSet n,
      ∑ i, (MvPolynomial.eval x (e i)) ^ 2 ≤ squareErr)
    (hremainder : ∀ x ∈ sphereSet n,
      |MvPolynomial.eval x (F - ∑ i, (a i) ^ 2)| ≤ remainderErr) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      Nonempty (DegreeBoundedSOS Q r) ∧
        sphereSupNorm (F - Q) ≤
          2 * crossErr + squareErr + remainderErr := by
  refine ⟨∑ i, (a i + e i) ^ 2,
    ⟨DegreeBoundedSOS.ofFinSquares (fun i ↦ a i + e i) hdegree⟩, ?_⟩
  exact finite_square_approximation_bound hn F a e
    crossErr squareErr remainderErr hcross hsquare hremainder

/-- Finite error assembly for retained-root estimates: the retained roots
are arbitrary real-valued functions, while only their filtered approximants are
polynomials. -/
theorem finite_filtered_square_approximation_bound {n N : ℕ} (hn : 0 < n)
    (F : MvPolynomial (Fin n) ℝ)
    (a : Fin N → ((Fin n → ℝ) → ℝ))
    (p : Fin N → MvPolynomial (Fin n) ℝ)
    (crossErr squareErr remainderErr : ℝ)
    (hcross : ∀ x ∈ sphereSet n,
      ∑ i, |a i x * (MvPolynomial.eval x (p i) - a i x)| ≤ crossErr)
    (hsquare : ∀ x ∈ sphereSet n,
      ∑ i, (MvPolynomial.eval x (p i) - a i x) ^ 2 ≤ squareErr)
    (hremainder : ∀ x ∈ sphereSet n,
      |MvPolynomial.eval x F - ∑ i, (a i x) ^ 2| ≤ remainderErr) :
    sphereSupNorm (F - ∑ i, (p i) ^ 2) ≤
      2 * crossErr + squareErr + remainderErr := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  let e : Fin N → ℝ := fun i ↦ MvPolynomial.eval x (p i) - a i x
  have hcrossAbs : |∑ i, a i x * e i| ≤ crossErr :=
    (abs_sum_le_sum_abs _ _).trans (hcross x hx)
  have hsquareNonneg : 0 ≤ ∑ i, (e i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hscalar :=
    real_finite_square_error_identity
      (MvPolynomial.eval x F) (fun i ↦ a i x) e
  have hp (i : Fin N) : MvPolynomial.eval x (p i) = a i x + e i := by
    dsimp [e]
    ring
  calc
    |MvPolynomial.eval x (F - ∑ i, (p i) ^ 2)| =
        |MvPolynomial.eval x F - ∑ i, (MvPolynomial.eval x (p i)) ^ 2| := by
          simp only [map_sub, map_sum, map_pow]
    _ = |(∑ i, (a i x + e i) ^ 2) - MvPolynomial.eval x F| := by
          rw [abs_sub_comm]
          apply congrArg abs
          apply congrArg (fun z : ℝ ↦ z - MvPolynomial.eval x F)
          apply Finset.sum_congr rfl
          intro i _
          rw [hp]
    _ = |2 * (∑ i, a i x * e i) + (∑ i, (e i) ^ 2) -
          (MvPolynomial.eval x F - ∑ i, (a i x) ^ 2)| := by rw [hscalar]
    _ ≤ |2 * (∑ i, a i x * e i)| + |∑ i, (e i) ^ 2| +
          |MvPolynomial.eval x F - ∑ i, (a i x) ^ 2| := by
          apply (abs_sub _ _).trans
          exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * crossErr + squareErr + remainderErr := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hsquareNonneg]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hcrossAbs (by norm_num))
              (hsquare x hx))
            (hremainder x hx)

/-- Smooth retained roots and polynomial filtered roots satisfying the three
finite-error estimates produce an ordinary degree-bounded SOS approximation. -/
theorem finite_filtered_square_approximation {n N r : ℕ} (hn : 0 < n)
    (F : MvPolynomial (Fin n) ℝ)
    (a : Fin N → ((Fin n → ℝ) → ℝ))
    (p : Fin N → MvPolynomial (Fin n) ℝ)
    (crossErr squareErr remainderErr : ℝ)
    (hdegree : ∀ i, (p i).totalDegree ≤ r)
    (hcross : ∀ x ∈ sphereSet n,
      ∑ i, |a i x * (MvPolynomial.eval x (p i) - a i x)| ≤ crossErr)
    (hsquare : ∀ x ∈ sphereSet n,
      ∑ i, (MvPolynomial.eval x (p i) - a i x) ^ 2 ≤ squareErr)
    (hremainder : ∀ x ∈ sphereSet n,
      |MvPolynomial.eval x F - ∑ i, (a i x) ^ 2| ≤ remainderErr) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      Nonempty (DegreeBoundedSOS Q r) ∧
        sphereSupNorm (F - Q) ≤
          2 * crossErr + squareErr + remainderErr := by
  refine ⟨∑ i, (p i) ^ 2,
    ⟨DegreeBoundedSOS.ofFinSquares p hdegree⟩, ?_⟩
  exact finite_filtered_square_approximation_bound hn F a p
    crossErr squareErr remainderErr hcross hsquare hremainder

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.AtomSummation
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/AtomSummation.lean

  Finite overlap and dyadic-scale summation for the retained-root argument.
-/



open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- If at most `B` entries of `a` are active and every active product is at
most `T`, then the whole cross-error sum is at most `B * T`. This is the
finite-overlap step in the cross-term estimate. -/
theorem sum_abs_mul_le_of_active_card {N : ℕ}
    (a e : Fin N → ℝ) (B : ℕ) (T : ℝ)
    (hT : 0 ≤ T)
    (hcard : (Finset.univ.filter fun i => a i ≠ 0).card ≤ B)
    (hterm : ∀ i, a i ≠ 0 → |a i * e i| ≤ T) :
    ∑ i, |a i * e i| ≤ (B : ℝ) * T := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun i => a i ≠ 0
  have hsum :
      ∑ i, |a i * e i| = ∑ i ∈ s, |a i * e i| := by
    symm
    apply Finset.sum_subset (by
      intro i _
      exact Finset.mem_univ i)
    intro i _ hnot
    have hai : a i = 0 := by
      by_contra hne
      exact hnot (by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hne)
    simp [hai]
  rw [hsum]
  calc
    ∑ i ∈ s, |a i * e i| ≤ ∑ _i ∈ s, T := by
      apply Finset.sum_le_sum
      intro i hi
      apply hterm i
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    _ = (s.card : ℝ) * T := by simp
    _ ≤ (B : ℝ) * T := by
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by simpa [s] using hcard)) hT

/-- Summing squared errors over a finite dyadic scale partition costs only
the geometric factor `16 / 15`. The ratio `1 / 16` is the square of the
quartic scale gain `1 / 4` between consecutive dyadic radii. -/
theorem sum_sq_le_of_dyadic_fibers {N J : ℕ}
    (scale : Fin N → Fin J) (e : Fin N → ℝ) (A : ℝ)
    (hA : 0 ≤ A)
    (hscale : ∀ j : Fin J,
      ∑ i ∈ Finset.univ.filter (fun i => scale i = j), (e i) ^ 2 ≤
        A * (1 / 16 : ℝ) ^ (j : ℕ)) :
    ∑ i, (e i) ^ 2 ≤ (16 / 15 : ℝ) * A := by
  classical
  have hpartition :
      ∑ i, (e i) ^ 2 =
        ∑ j : Fin J,
          ∑ i ∈ Finset.univ.filter (fun i => scale i = j), (e i) ^ 2 := by
    symm
    exact Finset.sum_fiberwise Finset.univ scale (fun i => (e i) ^ 2)
  rw [hpartition]
  calc
    ∑ j : Fin J,
        ∑ i ∈ Finset.univ.filter (fun i => scale i = j), (e i) ^ 2
        ≤ ∑ j : Fin J, A * (1 / 16 : ℝ) ^ (j : ℕ) :=
      Finset.sum_le_sum fun j _ => hscale j
    _ = A * ∑ j : Fin J, (1 / 16 : ℝ) ^ (j : ℕ) := by
      rw [Finset.mul_sum]
    _ ≤ A * (16 / 15 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [Fin.sum_univ_eq_sum_range]
      have hgeom := geom_sum_Ico_le_of_lt_one
        (x := (1 / 16 : ℝ)) (m := 0) (n := J) (by norm_num) (by norm_num)
      norm_num at hgeom ⊢
      exact hgeom
    _ = (16 / 15 : ℝ) * A := by ring

/-- Finite annular shells with geometric ratio 1/2 sum with total loss at
most 2. This is the packing analogue of the 16/15 squared-error summation. -/
theorem sum_finset_le_two_mul_of_dyadic_fibers
    {ι : Type*} {J : ℕ}
    (s : Finset ι) (scale : ι → Fin J) (a : ι → ℝ) (A : ℝ)
    (hA : 0 ≤ A)
    (hscale : ∀ j : Fin J,
      ∑ i ∈ s.filter (fun i => scale i = j), a i ≤
        A * (1 / 2 : ℝ) ^ (j : ℕ)) :
    ∑ i ∈ s, a i ≤ 2 * A := by
  classical
  have hpartition :
      ∑ i ∈ s, a i =
        ∑ j : Fin J, ∑ i ∈ s.filter (fun i => scale i = j), a i := by
    symm
    exact Finset.sum_fiberwise s scale a
  rw [hpartition]
  calc
    ∑ j : Fin J, ∑ i ∈ s.filter (fun i => scale i = j), a i ≤
        ∑ j : Fin J, A * (1 / 2 : ℝ) ^ (j : ℕ) :=
      Finset.sum_le_sum fun j _ => hscale j
    _ = A * ∑ j : Fin J, (1 / 2 : ℝ) ^ (j : ℕ) := by
      rw [Finset.mul_sum]
    _ ≤ A * 2 := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [Fin.sum_univ_eq_sum_range]
      have hgeom := geom_sum_Ico_le_of_lt_one
        (x := (1 / 2 : ℝ)) (m := 0) (n := J) (by norm_num) (by norm_num)
      norm_num at hgeom ⊢
      exact hgeom
    _ = 2 * A := by ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.OneDimensionalTaylor
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/OneDimensionalTaylor.lean

  One-dimensional Taylor estimates used by the nonnegative-jet inequalities.
-/





open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Third-order Taylor approximation with a unit fourth-derivative bound. -/
theorem norm_sub_taylorWithinEval_three_le {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ 4 f (Icc a b)) (hx : x ∈ Icc a b)
    (hfourth : ∀ y ∈ Icc a b, ‖iteratedDerivWithin 4 f (Icc a b) y‖ ≤ 1) :
    ‖f x - taylorWithinEval f 3 (Icc a b) a x‖ ≤ (x - a) ^ 4 / 6 := by
  convert taylor_mean_remainder_bound (n := 3) hab hf hx hfourth using 1 <;> norm_num

/-- Scalar absolute-value form of the third-order Taylor remainder bound. -/
theorem abs_sub_taylorWithinEval_three_le {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ 4 f (Icc a b)) (hx : x ∈ Icc a b)
    (hfourth : ∀ y ∈ Icc a b, ‖iteratedDerivWithin 4 f (Icc a b) y‖ ≤ 1) :
    |f x - taylorWithinEval f 3 (Icc a b) a x| ≤ (x - a) ^ 4 / 6 := by
  simpa [Real.norm_eq_abs] using
    norm_sub_taylorWithinEval_three_le hab hf hx hfourth

/-- A nonnegative function with a fourth-order Taylor error lies below a
nonnegative quartic majorant. This isolates the order argument used by all
three nonnegative-jet estimates. -/
theorem quartic_majorant_nonnegative {f : ℝ → ℝ} {a b c e t : ℝ}
    (hf : 0 ≤ f t)
    (hrem :
      |f t - (a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6)| ≤ t ^ 4 / 6) :
    0 ≤ a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6 := by
  rw [abs_le] at hrem
  linarith

/-- Averaging a nonnegative quartic majorant at `t` and `-t` removes its odd
part. -/
theorem even_quartic_nonnegative {a b c e : ℝ}
    (hpoly :
      ∀ t : ℝ, 0 ≤ a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6) :
    ∀ t : ℝ, 0 ≤ a + c * t ^ 2 / 2 + t ^ 4 / 6 := by
  intro t
  have hp := hpoly t
  have hm := hpoly (-t)
  nlinarith

/-- The quadratic coefficient of an everywhere nonnegative even quartic is
bounded below by the square root of its constant coefficient. The constant
`2` is deliberately a little larger than the optimal `sqrt (8 / 3)`. -/
theorem quadratic_coefficient_lower_of_even_quartic_nonnegative {a c : ℝ}
    (ha : 0 ≤ a)
    (hpoly : ∀ t : ℝ, 0 ≤ a + c * t ^ 2 / 2 + t ^ 4 / 6) :
    -(2 * Real.sqrt a) ≤ c := by
  by_cases hc : 0 ≤ c
  · nlinarith [Real.sqrt_nonneg a]
  · have hcneg : c < 0 := lt_of_not_ge hc
    let z : ℝ := -3 * c / 2
    have hz : 0 ≤ z := by
      dsimp [z]
      linarith
    let t : ℝ := Real.sqrt z
    have ht2 : t ^ 2 = z := by
      dsimp [t]
      exact Real.sq_sqrt hz
    have hp := hpoly t
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2] at hp
    dsimp [z] at hp
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have hsqrta : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    by_contra hgoal
    have hlt : c < -(2 * Real.sqrt a) := lt_of_not_ge hgoal
    nlinarith

/-- Evaluating a nonnegative quartic at the two scales `R` and `2R`
controls its cubic coefficient. -/
theorem cubic_coefficient_bound_of_quartic_nonnegative {a b c e R : ℝ}
    (hR : 0 < R) (haUpper : a ≤ R ^ 4) (hcUpper : |c| ≤ R ^ 2)
    (hpoly :
      ∀ t : ℝ, 0 ≤ a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6) :
    |e| ≤ 9 * R := by
  have hpR := hpoly R
  have hmR := hpoly (-R)
  have hp2R := hpoly (2 * R)
  have hm2R := hpoly (-(2 * R))
  have hc_le : c ≤ R ^ 2 := le_trans (le_abs_self c) hcUpper
  have hnegc_le : -c ≤ R ^ 2 := le_trans (neg_le_abs c) hcUpper
  have he_mul_upper : e * R ^ 3 ≤ 9 * R ^ 4 := by
    nlinarith
  have he_mul_lower : -(e * R ^ 3) ≤ 9 * R ^ 4 := by
    nlinarith
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  rw [abs_le]
  constructor
  · have hcancel : (-9 * R) * R ^ 3 ≤ e * R ^ 3 := by
      nlinarith
    exact le_of_mul_le_mul_right (by linarith only [hcancel]) hR3
  · have hcancel : e * R ^ 3 ≤ (9 * R) * R ^ 3 := by
      nlinarith
    exact le_of_mul_le_mul_right hcancel hR3

/-- The same two-scale calculation controls the linear coefficient at the
coarser `R³` scale. -/
theorem linear_coefficient_coarse_bound_of_quartic_nonnegative {a b c e R : ℝ}
    (hR : 0 < R) (haUpper : a ≤ R ^ 4) (hcUpper : |c| ≤ R ^ 2)
    (hpoly :
      ∀ t : ℝ, 0 ≤ a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6) :
    |b| ≤ 4 * R ^ 3 := by
  have hpR := hpoly R
  have hmR := hpoly (-R)
  have hp2R := hpoly (2 * R)
  have hm2R := hpoly (-(2 * R))
  have hc_le : c ≤ R ^ 2 := le_trans (le_abs_self c) hcUpper
  have hnegc_le : -c ≤ R ^ 2 := le_trans (neg_le_abs c) hcUpper
  have he_mul_upper : e * R ^ 3 ≤ 9 * R ^ 4 := by
    nlinarith
  have he_mul_lower : -(e * R ^ 3) ≤ 9 * R ^ 4 := by
    nlinarith
  have hb_mul_upper : b * R ≤ 4 * R ^ 4 := by
    nlinarith
  have hb_mul_lower : -(b * R) ≤ 4 * R ^ 4 := by
    nlinarith
  rw [abs_le]
  constructor
  · have hcancel : (-4 * R ^ 3) * R ≤ b * R := by
      nlinarith
    exact le_of_mul_le_mul_right (by linarith only [hcancel]) hR
  · have hcancel : b * R ≤ (4 * R ^ 3) * R := by
      nlinarith
    exact le_of_mul_le_mul_right hcancel hR

/-- At a positive constant term, evaluating at the finer scale
`sqrt a / R` improves the coarse linear estimate to the sharper
`R * sqrt a` scale. -/
theorem linear_coefficient_refined_bound_of_quartic_nonnegative {a b c e R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (haUpper : a ≤ R ^ 4) (hcUpper : |c| ≤ R ^ 2)
    (hpoly :
      ∀ t : ℝ, 0 ≤ a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6) :
    |b| ≤ 4 * R * Real.sqrt a := by
  have ha0 : 0 ≤ a := le_of_lt ha
  have hRne : R ≠ 0 := ne_of_gt hR
  have heBound : |e| ≤ 9 * R :=
    cubic_coefficient_bound_of_quartic_nonnegative hR haUpper hcUpper hpoly
  let s : ℝ := Real.sqrt a / R
  have hspos : 0 < s := div_pos (Real.sqrt_pos.2 ha) hR
  have hs0 : 0 ≤ s := le_of_lt hspos
  have hs2 : s ^ 2 = a / R ^ 2 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt ha0]
  have hR2ne : R ^ 2 ≠ 0 := pow_ne_zero _ hRne
  have hR2s2 : R ^ 2 * s ^ 2 = a := by
    rw [hs2]
    exact mul_div_cancel₀ a hR2ne
  have hRs : R * s = Real.sqrt a := by
    dsimp [s]
    field_simp
  have hsqrta2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0
  have hsqrta0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsqrt_le_R2 : Real.sqrt a ≤ R ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt a + R ^ 2), sq_nonneg R]
  have hs2_le_R2 : s ^ 2 ≤ R ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    calc
      R ^ 2 * s ^ 2 = a := hR2s2
      _ ≤ R ^ 4 := haUpper
      _ = R ^ 2 * R ^ 2 := by ring
  have hs4_le_a : s ^ 4 ≤ a := by
    calc
      s ^ 4 = s ^ 2 * s ^ 2 := by ring
      _ ≤ R ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hs2_le_R2 (sq_nonneg s)
      _ = a := hR2s2
  have hsqrt_s2_le_a : Real.sqrt a * s ^ 2 ≤ a := by
    calc
      Real.sqrt a * s ^ 2 ≤ R ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right hsqrt_le_R2 (sq_nonneg s)
      _ = a := hR2s2
  have he_upper : e ≤ 9 * R := le_trans (le_abs_self e) heBound
  have he_lower : -(9 * R) ≤ e := by
    nlinarith [neg_abs_le e]
  have hscale : R * s ^ 3 ≤ a := by
    rw [show R * s ^ 3 = Real.sqrt a * s ^ 2 by rw [← hRs]; ring]
    exact hsqrt_s2_le_a
  have heS_upper : e * s ^ 3 ≤ 9 * a := by
    have hm := mul_le_mul_of_nonneg_right he_upper (pow_nonneg hs0 3)
    nlinarith
  have heS_lower : -(9 * a) ≤ e * s ^ 3 := by
    have hm := mul_le_mul_of_nonneg_right he_lower (pow_nonneg hs0 3)
    nlinarith
  have hc_upper : c ≤ R ^ 2 := le_trans (le_abs_self c) hcUpper
  have hcS_upper : c * s ^ 2 ≤ a := by
    calc
      c * s ^ 2 ≤ R ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right hc_upper (sq_nonneg s)
      _ = a := hR2s2
  have hp := hpoly s
  have hm := hpoly (-s)
  have hbS_upper : b * s ≤ 4 * a := by
    nlinarith
  have hbS_lower : -(4 * a) ≤ b * s := by
    nlinarith
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hspos
    have heq : 4 * R * Real.sqrt a * s = 4 * a := by
      calc
        _ = 4 * (R * s) * Real.sqrt a := by ring
        _ = 4 * a := by rw [hRs]; nlinarith
    linarith only [heq,hbS_lower]
  · apply le_of_mul_le_mul_right _ hspos
    have heq : 4 * R * Real.sqrt a * s = 4 * a := by
      calc
        _ = 4 * (R * s) * Real.sqrt a := by ring
        _ = 4 * a := by rw [hRs]; nlinarith
    linarith only [heq,hbS_upper]

/-- If the constant coefficient vanishes, nonnegativity forces the linear
coefficient to vanish. This is the division-free edge case in the refined
linear estimate. -/
theorem linear_coefficient_eq_zero_of_quartic_nonnegative {b c e : ℝ}
    (hpoly : ∀ t : ℝ, 0 ≤ b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6) :
    b = 0 := by
  let p : ℝ → ℝ := fun t => b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6
  have hp0 : p 0 = 0 := by simp [p]
  have hmin : IsLocalMin p 0 := by
    filter_upwards [] with t
    rw [hp0]
    exact hpoly t
  have hpderiv : HasDerivAt p b 0 := by
    have hlinear := hasDerivAt_const_mul (x := (0 : ℝ)) b
    have hquadratic := (hasDerivAt_pow 2 (0 : ℝ)).const_smul (c / 2)
    have hcubic := (hasDerivAt_pow 3 (0 : ℝ)).const_smul (e / 6)
    have hquartic := (hasDerivAt_pow 4 (0 : ℝ)).const_smul (1 / 6 : ℝ)
    convert ((hlinear.add hquadratic).add hcubic).add hquartic using 1 <;> try rfl
    all_goals simp [p, smul_eq_mul] <;> ext t <;> simp [smul_eq_mul] <;> ring
  exact hmin.hasDerivAt_eq_zero hpderiv

/-- The cubic coefficient bound remains valid at the degenerate scale
`R = 0`. In that case nonnegativity successively forces the constant, linear,
quadratic, and cubic coefficients to vanish. -/
theorem cubic_coefficient_bound_of_quartic_nonnegative_of_nonneg {a b c e R : ℝ}
    (hR : 0 ≤ R) (haUpper : a ≤ R ^ 4) (hcUpper : |c| ≤ R ^ 2)
    (hpoly :
      ∀ t : ℝ, 0 ≤ a + b * t + c * t ^ 2 / 2 + e * t ^ 3 / 6 + t ^ 4 / 6) :
    |e| ≤ 9 * R := by
  rcases hR.eq_or_lt with rfl | hRpos
  · have ha0 : a = 0 := by
      have := hpoly 0
      norm_num at this haUpper
      linarith
    have hc0 : c = 0 := by
      norm_num at hcUpper
      exact hcUpper
    have hb0 : b = 0 :=
      linear_coefficient_eq_zero_of_quartic_nonnegative (b := b) (c := 0) (e := e) (by
        intro t
        simpa [ha0, hc0] using hpoly t)
    have heval := hpoly (-e / 2)
    rw [ha0, hb0, hc0] at heval
    ring_nf at heval
    have he4 : e ^ 4 = 0 := by
      nlinarith [sq_nonneg (e ^ 2)]
    have he0 : e = 0 := eq_zero_of_pow_eq_zero he4
    simp [he0]
  · exact cubic_coefficient_bound_of_quartic_nonnegative hRpos haUpper hcUpper hpoly

/-- Global `C⁴` form of the Taylor bound with the first four coefficients
written explicitly. The positive endpoint convention is later applied to
both `v` and `-v`. -/
theorem abs_sub_explicit_taylor_three_le {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 4 f) (hfourth : ∀ t, ‖iteratedDeriv 4 f t‖ ≤ 1) :
    |f T - (f 0 + deriv f 0 * T + iteratedDeriv 2 f 0 * T ^ 2 / 2 +
      iteratedDeriv 3 f 0 * T ^ 3 / 6)| ≤ T ^ 4 / 6 := by
  have hud : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hzero : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hwithin (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k f (Icc 0 T) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hud
      (hf.contDiffAt.of_le (by exact_mod_cast hk)) hzero
  have hrem := abs_sub_taylorWithinEval_three_le (f := f) (a := 0) (b := T) (x := T)
    hT.le hf.contDiffOn ⟨hT.le, le_rfl⟩ (by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hf.contDiffAt hy]
      exact hfourth y)
  rw [taylor_within_apply] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hrem
  rw [hwithin 0 (by norm_num), hwithin 1 (by norm_num), hwithin 2 (by norm_num),
    hwithin 3 (by norm_num)] at hrem
  norm_num [iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul, Nat.factorial] at hrem
  convert hrem using 1; ring_nf
end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.JetBounds
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/JetBounds.lean

  Nonnegative jets and the intrinsic fourth-order scale used by the
  scale-resolved atom construction.
-/








open Set

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A normalized compactly supported nonnegative `C⁶` function on Euclidean space. -/
structure NormalizedNonnegativeC6 {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ u x
  contDiff : ContDiff ℝ 6 u
  compact_support : HasCompactSupport u
  iteratedFDeriv_le_one : ∀ j, j ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ 1

/-- A positive common bound on all derivatives through order six gives the normalized input used
by the Euclidean atom theorem after division by that bound. -/
def normalizedNonnegativeC6_of_bound {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hsmooth : ContDiff ℝ 6 u) (hcompact : HasCompactSupport u)
    (M : ℝ) (hM : 0 < M)
    (hderiv : ∀ j, j ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ M) :
    NormalizedNonnegativeC6 (fun x ↦ M⁻¹ * u x) where
  nonnegative := by
    intro x
    exact mul_nonneg (inv_nonneg.mpr hM.le) (hu x)
  contDiff := hsmooth.const_smul M⁻¹
  compact_support := by
    change HasCompactSupport ((fun _ ↦ M⁻¹) * u)
    exact hcompact.smul_left (f := fun _ ↦ M⁻¹)
  iteratedFDeriv_le_one := by
    intro j hj x
    have hsmoothAt : ContDiffAt ℝ j u x :=
      (hsmooth.of_le (by exact_mod_cast hj)).contDiffAt
    change ‖iteratedFDeriv ℝ j (M⁻¹ • u) x‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply hsmoothAt, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hM.le)]
    calc
      M⁻¹ * ‖iteratedFDeriv ℝ j u x‖ ≤ M⁻¹ * M :=
        mul_le_mul_of_nonneg_left (hderiv j hj x) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
/-- Contracting the spatial variables by a factor in `(0,1]` preserves normalized
nonnegativity, compact topological support, and all derivative bounds. -/
theorem NormalizedNonnegativeC6.comp_smul {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : NormalizedNonnegativeC6 u) {rho : ℝ} (hrho : 0 < rho) (hrho_one : rho ≤ 1) :
    NormalizedNonnegativeC6 (fun x ↦ u (rho • x)) where
  nonnegative := fun x ↦ hu.nonnegative (rho • x)
  contDiff := hu.contDiff.comp (by fun_prop)
  compact_support := hu.compact_support.comp_smul hrho.ne'
  iteratedFDeriv_le_one := by
    intro j hj x
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      rho • ContinuousLinearMap.id ℝ (Fin n → ℝ)
    have hcomp :
        iteratedFDeriv ℝ j (u ∘ L) x =
          (iteratedFDeriv ℝ j u (L x)).compContinuousLinearMap (fun _ ↦ L) :=
      L.iteratedFDeriv_comp_right hu.contDiff x (by exact_mod_cast hj)
    change ‖iteratedFDeriv ℝ j (u ∘ L) x‖ ≤ 1
    rw [hcomp]
    have hL : ‖L‖ ≤ rho := by
      calc
        ‖L‖ ≤ ‖rho‖ * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ :=
          norm_smul_le rho (ContinuousLinearMap.id ℝ (Fin n → ℝ))
        _ ≤ rho * 1 := by
          rw [Real.norm_of_nonneg hrho.le]
          gcongr
          exact ContinuousLinearMap.norm_id_le
        _ = rho := mul_one rho
    calc
      ‖(iteratedFDeriv ℝ j u (L x)).compContinuousLinearMap (fun _ ↦ L)‖ ≤
          ‖iteratedFDeriv ℝ j u (L x)‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * ∏ _ : Fin j, ‖L‖ := by
        gcongr
        exact hu.iteratedFDeriv_le_one j hj (L x)
      _ ≤ 1 * ∏ _ : Fin j, rho := by
        gcongr
      _ = rho ^ j := by simp
      _ ≤ 1 := pow_le_one₀ hrho.le hrho_one
/-- The intrinsic scale `max {u^(1/4), ‖D²u‖^(1/2)}`, written with nested square roots. -/
def nonnegativeJetScale {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  max (Real.sqrt (Real.sqrt (u x))) (Real.sqrt ‖iteratedFDeriv ℝ 2 u x‖)

/-- The intrinsic scale of a normalized input is at most one.  This supplies the bounded-radius
hypothesis needed by Euclidean ball-selection theorems. -/
theorem nonnegativeJetScale_le_one {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : NormalizedNonnegativeC6 u) (x : Fin n → ℝ) :
    nonnegativeJetScale u x ≤ 1 := by
  have hu1 : u x ≤ 1 := by
    have h := hu.iteratedFDeriv_le_one 0 (by norm_num) x
    simpa [abs_of_nonneg (hu.nonnegative x)] using h
  have hq : Real.sqrt (Real.sqrt (u x)) ≤ 1 := by
    rw [Real.sqrt_le_one, Real.sqrt_le_one]
    exact hu1
  have hH : Real.sqrt ‖iteratedFDeriv ℝ 2 u x‖ ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hu.iteratedFDeriv_le_one 2 (by norm_num) x
  exact max_le hq hH

/-- Restricting a normalized function to a line in a vector of norm at most
one preserves the unit fourth-derivative bound. This is the analytic bridge
from the repository's Fréchet-derivative normalization to the scalar Taylor
lemmas. -/
theorem norm_iteratedDeriv_line_le_one {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : NormalizedNonnegativeC6 u) (x v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) (t : ℝ) :
    ‖iteratedDeriv 4 (fun s : ℝ => u (x + s • v)) t‖ ≤ 1 := by
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ v
  let shifted : (Fin n → ℝ) → ℝ := fun z => u (x + z)
  have hshift : ContDiff ℝ 6 shifted := by
    exact hu.contDiff.comp (contDiff_const.add contDiff_id)
  have hcomp :
      iteratedFDeriv ℝ 4 (shifted ∘ L) t =
        (iteratedFDeriv ℝ 4 shifted (L t)).compContinuousLinearMap (fun _ => L) :=
    L.iteratedFDeriv_comp_right hshift t (by norm_num)
  have htranslation :
      iteratedFDeriv ℝ 4 shifted (L t) = iteratedFDeriv ℝ 4 u (x + L t) := by
    simpa [shifted] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) 4 x (L t)
  have hnormL : ‖L‖ = ‖v‖ := by simp [L]
  have hcompNorm : ‖iteratedFDeriv ℝ 4 (shifted ∘ L) t‖ ≤ 1 := by
    rw [hcomp, htranslation]
    calc
      ‖(iteratedFDeriv ℝ 4 u (x + L t)).compContinuousLinearMap (fun _ => L)‖
          ≤ ‖iteratedFDeriv ℝ 4 u (x + L t)‖ * ∏ _ : Fin 4, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * ∏ _ : Fin 4, ‖L‖ := by
        gcongr
        exact hu.iteratedFDeriv_le_one 4 (by norm_num) (x + L t)
      _ ≤ 1 := by
        simpa [hnormL] using (pow_le_one₀ (norm_nonneg v) hv : ‖v‖ ^ 4 ≤ 1)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hline : (fun s : ℝ => u (x + s • v)) = shifted ∘ L := by
    funext s
    simp only [shifted, L, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
  rw [hline]
  exact hcompNorm

/-- The scalar Taylor coefficient of an affine line restriction is the
corresponding multivariate Fréchet derivative evaluated repeatedly on the
line direction. -/
theorem iteratedDeriv_line_zero {n k : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 6 u) (hk : k ≤ 6) (x v : Fin n → ℝ) :
    iteratedDeriv k (fun t : ℝ => u (x + t • v)) 0 =
      iteratedFDeriv ℝ k u x (fun _ => v) := by
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ v
  let shifted : (Fin n → ℝ) → ℝ := fun z => u (x + z)
  have hshift : ContDiff ℝ 6 shifted := hu.comp (contDiff_const.add contDiff_id)
  have hcomp :
      iteratedFDeriv ℝ k (shifted ∘ L) 0 =
        (iteratedFDeriv ℝ k shifted (L 0)).compContinuousLinearMap (fun _ => L) :=
    L.iteratedFDeriv_comp_right hshift 0 (by exact_mod_cast hk)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ k (shifted ∘ L) 0 (fun _ => 1) = _
  rw [hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [show iteratedFDeriv ℝ k shifted (L 0) = iteratedFDeriv ℝ k u (x + L 0) by
    simpa [shifted] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) k x (L 0)]
  simp [L]

/-- Nonnegativity and the normalized fourth derivative give the quartic
majorant whose coefficients are the directional Fréchet derivatives at the
base point. -/
theorem nonnegative_line_quartic_majorant {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : NormalizedNonnegativeC6 u) (x v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) :
    ∀ t : ℝ,
      0 ≤ u x + iteratedFDeriv ℝ 1 u x (fun _ => v) * t +
        iteratedFDeriv ℝ 2 u x (fun _ => v) * t ^ 2 / 2 +
        iteratedFDeriv ℝ 3 u x (fun _ => v) * t ^ 3 / 6 + t ^ 4 / 6 := by
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · let T : ℝ := -t
    let w : Fin n → ℝ := -v
    have hT : 0 < T := by dsimp [T]; linarith
    have hw : ‖w‖ ≤ 1 := by simpa [w] using hv
    let f : ℝ → ℝ := fun s => u (x + s • w)
    have hf : ContDiff ℝ 4 f := by
      dsimp [f]
      apply (hu.contDiff.comp ?_).of_le (by norm_num)
      fun_prop
    have hrem := abs_sub_explicit_taylor_three_le hT hf
      (fun s => norm_iteratedDeriv_line_le_one hu x w hw s)
    have hd : deriv f 0 = iteratedFDeriv ℝ 1 u x (fun _ => w) := by
      rw [← iteratedDeriv_one]
      exact iteratedDeriv_line_zero hu.contDiff (by norm_num) x w
    have htwo : iteratedDeriv 2 f 0 = iteratedFDeriv ℝ 2 u x (fun _ => w) :=
      iteratedDeriv_line_zero hu.contDiff (by norm_num) x w
    have hthree : iteratedDeriv 3 f 0 = iteratedFDeriv ℝ 3 u x (fun _ => w) :=
      iteratedDeriv_line_zero hu.contDiff (by norm_num) x w
    rw [hd, htwo, hthree] at hrem
    have hmaj := quartic_majorant_nonnegative (f := f)
      (hu.nonnegative (x + T • w)) hrem
    have hneg2 : iteratedFDeriv ℝ 2 u x (fun _ => -v) =
        iteratedFDeriv ℝ 2 u x (fun _ => v) := by
      rw [show (fun _ : Fin 2 => -v) = fun _ => (-1 : ℝ) • v by funext; simp]
      rw [(iteratedFDeriv ℝ 2 u x).map_smul_univ]
      norm_num
    have hneg3 : iteratedFDeriv ℝ 3 u x (fun _ => -v) =
        -iteratedFDeriv ℝ 3 u x (fun _ => v) := by
      rw [show (fun _ : Fin 3 => -v) = fun _ => (-1 : ℝ) • v by funext; simp]
      rw [(iteratedFDeriv ℝ 3 u x).map_smul_univ]
      norm_num
    dsimp [f] at hmaj
    have hmajFinal :
        0 ≤ u x + fderiv ℝ u x v * t +
          iteratedFDeriv ℝ 2 u x (fun _ => v) * t ^ 2 / 2 +
          iteratedFDeriv ℝ 3 u x (fun _ => v) * t ^ 3 / 6 + t ^ 4 / 6 := by
      have hmajNeg :
          0 ≤ u x + fderiv ℝ u x v * t +
            iteratedFDeriv ℝ 2 u x (fun _ => v) * t ^ 2 / 2 +
            -(iteratedFDeriv ℝ 3 u x (fun _ => v) * (-t) ^ 3) / 6 +
            (-t) ^ 4 / 6 := by
        simpa [T, w, hneg2, hneg3] using hmaj
      convert hmajNeg using 1; ring
    rw [iteratedFDeriv_one_apply]
    exact hmajFinal
  · simpa using hu.nonnegative x
  · let f : ℝ → ℝ := fun s => u (x + s • v)
    have hf : ContDiff ℝ 4 f := by
      dsimp [f]
      apply (hu.contDiff.comp ?_).of_le (by norm_num)
      fun_prop
    have hrem := abs_sub_explicit_taylor_three_le ht hf
      (fun s => norm_iteratedDeriv_line_le_one hu x v hv s)
    have hd : deriv f 0 = iteratedFDeriv ℝ 1 u x (fun _ => v) := by
      rw [← iteratedDeriv_one]
      exact iteratedDeriv_line_zero hu.contDiff (by norm_num) x v
    have htwo : iteratedDeriv 2 f 0 = iteratedFDeriv ℝ 2 u x (fun _ => v) :=
      iteratedDeriv_line_zero hu.contDiff (by norm_num) x v
    have hthree : iteratedDeriv 3 f 0 = iteratedFDeriv ℝ 3 u x (fun _ => v) :=
      iteratedDeriv_line_zero hu.contDiff (by norm_num) x v
    rw [hd, htwo, hthree] at hrem
    have hmaj := quartic_majorant_nonnegative (f := f)
      (hu.nonnegative (x + t • v)) hrem
    simpa [f] using hmaj

/-- The intrinsic jet scale is nonnegative. -/
theorem nonnegativeJetScale_nonneg {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ nonnegativeJetScale u x := by
  exact (Real.sqrt_nonneg _).trans (le_max_left _ _)

/-- The fourth-root contribution is bounded by the intrinsic scale. -/
theorem sqrt_sqrt_le_nonnegativeJetScale {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Real.sqrt (Real.sqrt (u x)) ≤ nonnegativeJetScale u x := by
  exact le_max_left _ _

/-- The Hessian contribution is bounded by the intrinsic scale. -/
theorem sqrt_iteratedFDeriv_two_le_nonnegativeJetScale {n : ℕ}
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Real.sqrt ‖iteratedFDeriv ℝ 2 u x‖ ≤ nonnegativeJetScale u x := by
  exact le_max_right _ _

/-- The value term is at most the fourth power of the intrinsic scale. -/
theorem value_le_nonnegativeJetScale_pow_four {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u) (x : Fin n → ℝ) :
    u x ≤ nonnegativeJetScale u x ^ 4 := by
  have ha0 : 0 ≤ u x := hu.nonnegative x
  have hsqrta0 : 0 ≤ Real.sqrt (u x) := Real.sqrt_nonneg _
  have hq2 : (Real.sqrt (Real.sqrt (u x))) ^ 2 = Real.sqrt (u x) :=
    Real.sq_sqrt hsqrta0
  have hsqrta2 : (Real.sqrt (u x)) ^ 2 = u x := Real.sq_sqrt ha0
  calc
    u x = (Real.sqrt (Real.sqrt (u x))) ^ 4 := by nlinarith
    _ ≤ nonnegativeJetScale u x ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_sqrt_le_nonnegativeJetScale u x) 4

/-- The Hessian norm is at most the square of the intrinsic scale. -/
theorem norm_iteratedFDeriv_two_le_nonnegativeJetScale_sq {n : ℕ}
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ nonnegativeJetScale u x ^ 2 := by
  calc
    ‖iteratedFDeriv ℝ 2 u x‖ =
        (Real.sqrt ‖iteratedFDeriv ℝ 2 u x‖) ^ 2 := by
          rw [Real.sq_sqrt (norm_nonneg _)]
    _ ≤ nonnegativeJetScale u x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_iteratedFDeriv_two_le_nonnegativeJetScale u x) 2

/-- The scalar two-scale estimate already controls every diagonal value of
the third derivative. The remaining third-derivative leaf is precisely the
polarization from this diagonal estimate to the multilinear operator norm. -/
theorem third_derivative_diagonal_bound {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : NormalizedNonnegativeC6 u) (x v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) :
    |iteratedFDeriv ℝ 3 u x (fun _ => v)| ≤ 9 * nonnegativeJetScale u x := by
  let R := nonnegativeJetScale u x
  have hpoly := nonnegative_line_quartic_majorant hu x v hv
  have hcUpper : |iteratedFDeriv ℝ 2 u x (fun _ => v)| ≤ R ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ 2 u x (fun _ => v)‖
          ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ _ : Fin 2, ‖v‖ :=
            (iteratedFDeriv ℝ 2 u x).le_opNorm _
      _ ≤ R ^ 2 * ∏ _ : Fin 2, ‖v‖ := by
        gcongr
        exact norm_iteratedFDeriv_two_le_nonnegativeJetScale_sq u x
      _ ≤ R ^ 2 := by
        have hvpow : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
        simpa using mul_le_mul_of_nonneg_left hvpow (sq_nonneg R)
  exact cubic_coefficient_bound_of_quartic_nonnegative_of_nonneg
    (nonnegativeJetScale_nonneg u x) (value_le_nonnegativeJetScale_pow_four hu x)
    hcUpper hpoly

/-- The three scale-sensitive nonnegative-jet estimates needed by the cover and split. -/
structure NonnegativeJetControl {n : ℕ} (u : (Fin n → ℝ) → ℝ) (C : ℝ) : Prop where
  constant_nonneg : 0 ≤ C
  first : ∀ x,
    ‖iteratedFDeriv ℝ 1 u x‖ ≤
      C * nonnegativeJetScale u x * Real.sqrt (u x)
  third : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ C * nonnegativeJetScale u x
  hessian_lower : ∀ x v,
    -(C * Real.sqrt (u x) * ‖v‖ ^ 2) ≤
      fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v

/-- Uniform nonnegative jet control in a fixed Euclidean dimension. -/
def HasUniformNonnegativeJetBounds (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u →
      NonnegativeJetControl u C

/-- The third Fréchet derivative is symmetric in its first two coordinates. -/
theorem iteratedFDeriv_three_swap_zero_one {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 6 u) (x a b c : Fin n → ℝ) :
    iteratedFDeriv ℝ 3 u x ![a, b, c] = iteratedFDeriv ℝ 3 u x ![b, a, c] := by
  have hfd : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ (fderiv ℝ u) x :=
    hfd.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have hsval := hs.iteratedFDeriv_cons (v := a) (w := b)
  have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L c) hsval
  have habc : Fin.init ![a, b, c] = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  have hbac : Fin.init ![b, a, c] = ![b, a] := by
    ext i
    fin_cases i <;> rfl
  simpa [iteratedFDeriv_succ_apply_right, habc, hbac] using happ

/-- The third Fréchet derivative is symmetric in its final two coordinates. -/
theorem iteratedFDeriv_three_swap_one_two {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 6 u) (x a b c : Fin n → ℝ) :
    iteratedFDeriv ℝ 3 u x ![a, b, c] = iteratedFDeriv ℝ 3 u x ![a, c, b] := by
  have hB : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 u) x :=
    (hu.differentiable_iteratedFDeriv (by norm_num)).differentiableAt
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hfun :
      (fun y => iteratedFDeriv ℝ 2 u y ![b, c]) =
        (fun y => iteratedFDeriv ℝ 2 u y ![c, b]) := by
    funext y
    have hs : IsSymmSndFDerivAt ℝ u y :=
      hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)
    exact hs.iteratedFDeriv_cons
  have htailbc : Fin.tail ![a, b, c] = ![b, c] := by
    ext i
    fin_cases i <;> simp
  have htailcb : Fin.tail ![a, c, b] = ![c, b] := by
    ext i
    fin_cases i <;> simp
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, htailbc, htailcb]
  simp only [Matrix.cons_val_zero]
  rw [← fderiv_continuousMultilinear_apply_const_apply hB ![b, c] a]
  rw [hfun]
  rw [fderiv_continuousMultilinear_apply_const_apply hB ![c, b] a]

/-- Four diagonal values recover a symmetric trilinear value. -/
theorem cubic_polarization_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E [×3]→L[ℝ] ℝ) (hs01 : ∀ a b c, T ![a, b, c] = T ![b, a, c])
    (hs12 : ∀ a b c, T ![a, b, c] = T ![a, c, b]) (a b c : E) :
    24 * T ![a, b, c] =
      T (fun _ => a + b + c) - T (fun _ => a + b - c) -
        T (fun _ => a - b + c) - T (fun _ => -a + b + c) := by
  have hadd0 (p q r s : E) :
      T ![p + q, r, s] = T ![p, r, s] + T ![q, r, s] := by
    change T.curryLeft (p + q) ![r, s] =
      T.curryLeft p ![r, s] + T.curryLeft q ![r, s]
    rw [map_add]
    rfl
  have hadd1 (p q r s : E) :
      T ![p, q + r, s] = T ![p, q, s] + T ![p, r, s] := by
    change (T.curryLeft p).curryLeft (q + r) ![s] =
      (T.curryLeft p).curryLeft q ![s] + (T.curryLeft p).curryLeft r ![s]
    rw [map_add]
    rfl
  have hadd2 (p q r s : E) :
      T ![p, q, r + s] = T ![p, q, r] + T ![p, q, s] := by
    rw [show ![p, q, r + s] = Function.update ![p, q, r] 2 (r + s) by
      ext i
      fin_cases i <;> simp]
    rw [T.map_update_add]
    congr 1 <;> apply congrArg T <;> ext i <;> fin_cases i <;> simp
  have hneg0 (p q r : E) : T ![-p, q, r] = -T ![p, q, r] := by
    change T.curryLeft (-p) ![q, r] = -T.curryLeft p ![q, r]
    rw [map_neg]
    rfl
  have hneg1 (p q r : E) : T ![p, -q, r] = -T ![p, q, r] := by
    change (T.curryLeft p).curryLeft (-q) ![r] =
      -(T.curryLeft p).curryLeft q ![r]
    rw [map_neg]
    rfl
  have hneg2 (p q r : E) : T ![p, q, -r] = -T ![p, q, r] := by
    have h := T.map_update_smul ![p, q, r] 2 (-1 : ℝ) r
    rw [show Function.update ![p, q, r] 2 ((-1 : ℝ) • r) = ![p, q, -r] by
      ext i
      fin_cases i <;> simp] at h
    rw [show Function.update ![p, q, r] 2 r = ![p, q, r] by
      ext i
      fin_cases i <;> simp] at h
    simpa using h
  have hconst (v : E) : (fun _ : Fin 3 => v) = ![v, v, v] := by
    ext i
    fin_cases i <;> rfl
  rw [hconst (a + b + c), hconst (a + b - c), hconst (a - b + c),
    hconst (-a + b + c)]
  simp only [sub_eq_add_neg, hadd0, hadd1, hadd2, hneg0, hneg1, hneg2]
  simp only [hs01, hs12]
  ring

/-- Homogeneous form of the diagonal third-derivative estimate. -/
theorem third_derivative_diagonal_bound_homogeneous {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    (x v : Fin n → ℝ) :
    |iteratedFDeriv ℝ 3 u x (fun _ => v)| ≤
      ‖v‖ ^ 3 * (9 * nonnegativeJetScale u x) := by
  let w : Fin n → ℝ := NormedSpace.normalize v
  have hw : ‖w‖ ≤ 1 := by
    by_cases hv : v = 0
    · subst v
      simp [w]
    · exact (NormedSpace.norm_normalize hv).le
  have hunit := third_derivative_diagonal_bound hu x w hw
  have hscale : iteratedFDeriv ℝ 3 u x (fun _ => v) =
      ‖v‖ ^ 3 * iteratedFDeriv ℝ 3 u x (fun _ => w) := by
    rw [show (fun _ : Fin 3 => v) = fun i => ‖v‖ • (fun _ : Fin 3 => w) i by
      funext i
      exact (NormedSpace.norm_smul_normalize v).symm]
    rw [(iteratedFDeriv ℝ 3 u x).map_smul_univ]
    simp [smul_eq_mul]
  rw [hscale, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
  exact mul_le_mul_of_nonneg_left hunit (pow_nonneg (norm_nonneg v) 3)

/-- The sharp first-derivative estimate obtained from one-dimensional nonnegativity. -/
theorem nonnegative_first_derivative_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u → ∀ x,
        ‖iteratedFDeriv ℝ 1 u x‖ ≤
          C * nonnegativeJetScale u x * Real.sqrt (u x) := by
  refine ⟨4, by norm_num, ?_⟩
  intro u hu x
  let R := nonnegativeJetScale u x
  have hR0 : 0 ≤ R := nonnegativeJetScale_nonneg u x
  have ha0 : 0 ≤ u x := hu.nonnegative x
  have hsqrta0 : 0 ≤ Real.sqrt (u x) := Real.sqrt_nonneg _
  have hq2 : (Real.sqrt (Real.sqrt (u x))) ^ 2 = Real.sqrt (u x) :=
    Real.sq_sqrt hsqrta0
  have hsqrta2 : (Real.sqrt (u x)) ^ 2 = u x := Real.sq_sqrt ha0
  have hqR : Real.sqrt (Real.sqrt (u x)) ≤ R :=
    sqrt_sqrt_le_nonnegativeJetScale u x
  have haUpper : u x ≤ R ^ 4 := by
    calc
      u x = (Real.sqrt (Real.sqrt (u x))) ^ 4 := by nlinarith
      _ ≤ R ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hqR 4
  have hsR : Real.sqrt ‖iteratedFDeriv ℝ 2 u x‖ ≤ R :=
    sqrt_iteratedFDeriv_two_le_nonnegativeJetScale u x
  have hD2Upper : ‖iteratedFDeriv ℝ 2 u x‖ ≤ R ^ 2 := by
    calc
      ‖iteratedFDeriv ℝ 2 u x‖ =
          (Real.sqrt ‖iteratedFDeriv ℝ 2 u x‖) ^ 2 := by
            rw [Real.sq_sqrt (norm_nonneg _)]
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsR 2
  rw [norm_iteratedFDeriv_one]
  change ‖fderiv ℝ u x‖ ≤ 4 * R * Real.sqrt (u x)
  apply (fderiv ℝ u x).opNorm_le_bound (by positivity)
  intro v
  by_cases hvzero : v = 0
  · subst v
    simp
  · let w : Fin n → ℝ := NormedSpace.normalize v
    have hunit : ‖w‖ = 1 := NormedSpace.norm_normalize hvzero
    have hpoly := nonnegative_line_quartic_majorant hu x w hunit.le
    have hcUpper : |iteratedFDeriv ℝ 2 u x (fun _ => w)| ≤ R ^ 2 := by
      rw [← Real.norm_eq_abs]
      calc
        ‖iteratedFDeriv ℝ 2 u x (fun _ => w)‖
            ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ _ : Fin 2, ‖w‖ :=
              (iteratedFDeriv ℝ 2 u x).le_opNorm _
        _ ≤ R ^ 2 := by simp [hunit, hD2Upper]
    have hbunit : |iteratedFDeriv ℝ 1 u x (fun _ => w)| ≤
        4 * R * Real.sqrt (u x) := by
      rcases ha0.eq_or_lt with haeq | hapos
      · have hbzero : iteratedFDeriv ℝ 1 u x (fun _ => w) = 0 :=
          linear_coefficient_eq_zero_of_quartic_nonnegative (by
            intro t
            have hux : u x = 0 := haeq.symm
            simpa [hux] using hpoly t)
        have hux : u x = 0 := haeq.symm
        rw [hbzero, hux]
        norm_num
      · exact linear_coefficient_refined_bound_of_quartic_nonnegative hapos
          (lt_of_lt_of_le (Real.sqrt_pos.2 (Real.sqrt_pos.2 hapos)) hqR)
          haUpper hcUpper hpoly
    have hfw : ‖fderiv ℝ u x w‖ ≤ 4 * R * Real.sqrt (u x) := by
      simpa [Real.norm_eq_abs] using hbunit
    calc
      ‖fderiv ℝ u x v‖ = ‖v‖ * ‖fderiv ℝ u x w‖ := by
        conv_lhs => rw [← NormedSpace.norm_smul_normalize v]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
      _ ≤ ‖v‖ * (4 * R * Real.sqrt (u x)) :=
        mul_le_mul_of_nonneg_left hfw (norm_nonneg v)
      _ = (4 * R * Real.sqrt (u x)) * ‖v‖ := by ring

/-- The third-derivative estimate obtained by restricting to lines and polarizing. -/
theorem nonnegative_third_derivative_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u → ∀ x,
        ‖iteratedFDeriv ℝ 3 u x‖ ≤ C * nonnegativeJetScale u x := by
  refine ⟨81, by norm_num, ?_⟩
  intro u hu x
  let T := iteratedFDeriv ℝ 3 u x
  let R := nonnegativeJetScale u x
  have hR : 0 ≤ R := nonnegativeJetScale_nonneg u x
  apply T.opNorm_le_bound (by positivity)
  intro m
  let w : Fin 3 → (Fin n → ℝ) := fun i => NormedSpace.normalize (m i)
  have hw (i : Fin 3) : ‖w i‖ ≤ 1 := by
    by_cases hi : m i = 0
    · simp [w, hi]
    · exact (NormedSpace.norm_normalize hi).le
  let a := w 0
  let b := w 1
  let c := w 2
  have ha : ‖a‖ ≤ 1 := hw 0
  have hb : ‖b‖ ≤ 1 := hw 1
  have hc : ‖c‖ ≤ 1 := hw 2
  have hspp : ‖a + b + c‖ ≤ 3 := by
    calc
      ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
        (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])
      _ ≤ 3 := by linarith
  have hspm : ‖a + b - c‖ ≤ 3 := by
    calc
      ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le a b]
      _ ≤ 3 := by linarith
  have hsmp : ‖a - b + c‖ ≤ 3 := by
    calc
      ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_sub_le a b]
      _ ≤ 3 := by linarith
  have hmpp : ‖-a + b + c‖ ≤ 3 := by
    calc
      ‖-a + b + c‖ ≤ ‖-a + b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖-a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (-a) b]
      _ = ‖a‖ + ‖b‖ + ‖c‖ := by rw [norm_neg]
      _ ≤ 3 := by linarith
  have hdiag (z : Fin n → ℝ) (hz : ‖z‖ ≤ 3) :
      |T (fun _ => z)| ≤ 243 * R := by
    have hp : ‖z‖ ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg z) hz 3
    calc
      |T (fun _ => z)| ≤ ‖z‖ ^ 3 * (9 * R) := by
        simpa [T, R] using third_derivative_diagonal_bound_homogeneous hu x z
      _ ≤ (3 : ℝ) ^ 3 * (9 * R) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ = 243 * R := by ring
  have hid := cubic_polarization_identity T
    (fun p q r => iteratedFDeriv_three_swap_zero_one hu.contDiff x p q r)
    (fun p q r => iteratedFDeriv_three_swap_one_two hu.contDiff x p q r) a b c
  have h24 : |24 * T ![a, b, c]| ≤ 972 * R := by
    rw [hid]
    calc
      |T (fun _ => a + b + c) - T (fun _ => a + b - c) -
          T (fun _ => a - b + c) - T (fun _ => -a + b + c)|
          ≤ |T (fun _ => a + b + c) - T (fun _ => a + b - c) -
              T (fun _ => a - b + c)| + |T (fun _ => -a + b + c)| := abs_sub _ _
      _ ≤ (|T (fun _ => a + b + c) - T (fun _ => a + b - c)| +
              |T (fun _ => a - b + c)|) + |T (fun _ => -a + b + c)| := by
            gcongr
            exact abs_sub _ _
      _ ≤ ((|T (fun _ => a + b + c)| + |T (fun _ => a + b - c)|) +
              |T (fun _ => a - b + c)|) + |T (fun _ => -a + b + c)| := by
            gcongr
            exact abs_sub _ _
      _ ≤ ((243 * R + 243 * R) + 243 * R) + 243 * R := by
            gcongr
            exacts [hdiag _ hspp, hdiag _ hspm, hdiag _ hsmp, hdiag _ hmpp]
      _ = 972 * R := by ring
  have habc : |T ![a, b, c]| ≤ 81 * R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)] at h24
    linarith
  have hwvec : w = ![a, b, c] := by
    ext i
    fin_cases i <;> rfl
  have hTw : ‖T w‖ ≤ 81 * R := by
    rw [hwvec, Real.norm_eq_abs]
    exact habc
  have hmrep : m = fun i => ‖m i‖ • w i := by
    funext i
    exact (NormedSpace.norm_smul_normalize (m i)).symm
  have hmap := T.map_smul_univ (fun i => ‖m i‖) w
  rw [← hmrep] at hmap
  rw [hmap, norm_smul]
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
  calc
    (∏ i, ‖m i‖) * ‖T w‖ ≤ (∏ i, ‖m i‖) * (81 * R) :=
      mul_le_mul_of_nonneg_left hTw (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = 81 * R * ∏ i, ‖m i‖ := by ring

/-- The lower Hessian estimate obtained from the even one-dimensional Taylor bound. -/
theorem nonnegative_hessian_lower_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u → ∀ x v,
        -(C * Real.sqrt (u x) * ‖v‖ ^ 2) ≤
          fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v := by
  refine ⟨2, by norm_num, ?_⟩
  intro u hu x v
  by_cases hvzero : v = 0
  · subst v
    simp
  · let w : Fin n → ℝ := NormedSpace.normalize v
    have hunit : ‖w‖ = 1 := by
      exact NormedSpace.norm_normalize hvzero
    have hpoly := nonnegative_line_quartic_majorant hu x w hunit.le
    have hcunit : -(2 * Real.sqrt (u x)) ≤
        iteratedFDeriv ℝ 2 u x (fun _ => w) :=
      quadratic_coefficient_lower_of_even_quartic_nonnegative (hu.nonnegative x)
        (even_quartic_nonnegative hpoly)
    have hscale : iteratedFDeriv ℝ 2 u x (fun _ => v) =
        ‖v‖ ^ 2 * iteratedFDeriv ℝ 2 u x (fun _ => w) := by
      rw [show (fun _ : Fin 2 => v) = fun _ => ‖v‖ • w by
        funext i
        exact (NormedSpace.norm_smul_normalize v).symm]
      rw [(iteratedFDeriv ℝ 2 u x).map_smul_univ]
      simp [smul_eq_mul]
    have hscaled := mul_le_mul_of_nonneg_left hcunit (sq_nonneg ‖v‖)
    have hhess : fderiv ℝ (fun y => fderiv ℝ u y v) x v =
        iteratedFDeriv ℝ 2 u x (fun _ => v) := by
      have hc : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 u) x :=
        (hu.contDiff.differentiable_iteratedFDeriv (by norm_num)).differentiableAt
      rw [show (fun y => fderiv ℝ u y v) =
          (fun y => iteratedFDeriv ℝ 1 u y (fun _ => v)) by funext y; simp]
      rw [fderiv_continuousMultilinear_apply_const hc (fun _ : Fin 1 => v)]
      rw [iteratedFDeriv_succ_apply_left (n := 1) (f := u) (x := x) (m := fun _ => v)]
      rfl
    rw [hhess, hscale]
    nlinarith

/-- Assemble the three scalar/multivariate jet leaves with one common constant. -/
theorem uniformNonnegativeJetBounds (n : ℕ) : HasUniformNonnegativeJetBounds n := by
  obtain ⟨C₁, hC₁, hfirst⟩ := nonnegative_first_derivative_bound (n := n)
  obtain ⟨C₃, hC₃, hthird⟩ := nonnegative_third_derivative_bound (n := n)
  obtain ⟨C₂, hC₂, hhessian⟩ := nonnegative_hessian_lower_bound (n := n)
  let C := max C₁ (max C₂ C₃)
  have hC₁C : C₁ ≤ C := le_max_left _ _
  have hC₂C : C₂ ≤ C := (le_max_left C₂ C₃).trans (le_max_right C₁ _)
  have hC₃C : C₃ ≤ C := (le_max_right C₂ C₃).trans (le_max_right C₁ _)
  have hC : 0 < C := hC₁.trans_le hC₁C
  refine ⟨C, hC, ?_⟩
  intro u hu
  refine {
    constant_nonneg := hC.le
    first := ?_
    third := ?_
    hessian_lower := ?_ }
  · intro x
    exact (hfirst u hu x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁C (nonnegativeJetScale_nonneg u x))
      (Real.sqrt_nonneg _))
  · intro x
    exact (hthird u hu x).trans
      (mul_le_mul_of_nonneg_right hC₃C (nonnegativeJetScale_nonneg u x))
  · intro x v
    exact (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂C (Real.sqrt_nonneg _)) (sq_nonneg ‖v‖))).trans
      (hhessian u hu x v)

end QuarticConvergence
end OptimalConvergenceRates

end
end
