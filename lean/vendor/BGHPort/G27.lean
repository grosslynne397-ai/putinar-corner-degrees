import BGHPort.G16Extra
-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G26Early
import BGHPort.G13
import Mathlib.Algebra.MvPolynomial.Funext
import BGHPort.G16
import BGHPort.G24Early
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import BGHPort.G17
import OptimalConvergenceRates.BasicNotions.SOS
import Mathlib.Data.Finset.Powerset

import BGHPort.G27Early
-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.QuadraticModuleSubstitution
section
/-
  Degree-tracked substitutions of box quadratic-module certificates.
-/




open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n m d r s : ℕ}

/-! ## Closure lemmas used by substitution -/

/-- Polynomial substitution preserves sums of squares. -/
theorem isSOS_aeval {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSOS p) (f : Fin n → MvPolynomial (Fin m) ℝ) :
    IsSOS (MvPolynomial.aeval f p) := by
  obtain ⟨N, q, rfl⟩ := hp
  exact ⟨N, fun i ↦ MvPolynomial.aeval f (q i), by
    simp only [map_sum, map_pow]⟩

/-- An SOS polynomial belongs to the box quadratic module as its free term. -/
theorem isSOS_mem_BoxQuadraticModule {p : MvPolynomial (Fin n) ℝ} {r : ℕ}
    (hp : IsSOS p) (hdegree : p.totalDegree ≤ r) :
    p ∈ BoxQuadraticModule n r := by
  refine ⟨p, 0, hp, fun _ ↦ IsSOS_zero, hdegree, fun _ ↦ by simp, ?_⟩
  simp

/-- A single SOS multiple of one box generator is a quadratic-module term. -/
theorem sos_mul_boxSemialgebraicGenerator_mem_BoxQuadraticModule
    (i : Fin n) (p : MvPolynomial (Fin n) ℝ) {r : ℕ}
    (hp : IsSOS p)
    (hdegree : (p * BoxSemialgebraicGenerator i).totalDegree ≤ r) :
    p * BoxSemialgebraicGenerator i ∈ BoxQuadraticModule n r := by
  classical
  refine ⟨0, Function.update 0 i p, IsSOS_zero, ?_, by simp, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simpa using hp
    · rw [Function.update_of_ne hji]
      exact IsSOS_zero
  · intro j
    by_cases hji : j = i
    · subst j
      simpa using hdegree
    · rw [Function.update_of_ne hji]
      simp
  · rw [zero_add, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Function.update_of_ne hji]
      simp
    · simp

/-- A finite sum of certificates at one common order is again a certificate at
that order. -/
theorem BoxQuadraticModule_sum {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin n) ℝ) {r : ℕ}
    (hp : ∀ i, p i ∈ BoxQuadraticModule n r) :
    ∑ i, p i ∈ BoxQuadraticModule n r := by
  classical
  apply Finset.sum_induction _ (· ∈ BoxQuadraticModule n r)
      (fun _ _ ha hb ↦ BoxQuadraticModule_add ha hb)
      (zero_mem_BoxQuadraticModule n r)
  intro i _
  exact hp i

/-- Multiplication by an SOS polynomial preserves the box quadratic module and
adds the SOS total degree to the certificate order. -/
theorem BoxQuadraticModule_sos_mul
    {p q : MvPolynomial (Fin n) ℝ} {r : ℕ}
    (hp : IsSOS p) (hq : q ∈ BoxQuadraticModule n r) :
    p * q ∈ BoxQuadraticModule n (r + p.totalDegree) := by
  obtain ⟨τ0, τ, hsos0, hsos, hdegree0, hdegree, hq⟩ := hq
  refine ⟨p * τ0, fun i ↦ p * τ i, IsSOS_mul hp hsos0,
    fun i ↦ IsSOS_mul hp (hsos i), ?_, ?_, ?_⟩
  · calc
      (p * τ0).totalDegree ≤ p.totalDegree + τ0.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ p.totalDegree + r := Nat.add_le_add_left hdegree0 _
      _ = r + p.totalDegree := Nat.add_comm _ _
  · intro i
    calc
      (p * τ i * BoxSemialgebraicGenerator i).totalDegree =
          (p * (τ i * BoxSemialgebraicGenerator i)).totalDegree := by ring_nf
      _ ≤ p.totalDegree + (τ i * BoxSemialgebraicGenerator i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ p.totalDegree + r := Nat.add_le_add_left (hdegree i) _
      _ = r + p.totalDegree := Nat.add_comm _ _
  · rw [hq, mul_add, Finset.mul_sum]
    simp only [mul_assoc]

/-! ## Substitution through arbitrary generator certificates -/

/-- A source box generator is nonzero. -/
theorem boxSemialgebraicGenerator_ne_zero (i : Fin n) :
    BoxSemialgebraicGenerator i ≠ (0 : MvPolynomial (Fin n) ℝ) := by
  intro hzero
  have heval := congrArg (MvPolynomial.eval fun _ : Fin n ↦ (0 : ℝ)) hzero
  simp [BoxSemialgebraicGenerator] at heval

/-- The degree of an SOS multiplier in a box quadratic-module term is bounded
by the degree of that term. -/
theorem totalDegree_le_of_mul_boxSemialgebraicGenerator_totalDegree_le
    {p : MvPolynomial (Fin n) ℝ} (i : Fin n) {r : ℕ}
    (hdegree : (p * BoxSemialgebraicGenerator i).totalDegree ≤ r) :
    p.totalDegree ≤ r := by
  by_cases hp : p = 0
  · simp [hp]
  · have hmul := MvPolynomial.totalDegree_mul_of_isDomain hp
      (boxSemialgebraicGenerator_ne_zero i)
    rw [hmul] at hdegree
    omega

/-- Substitute a bounded-degree polynomial for every source variable. If the
image of every source box generator already has a target box quadratic-module
certificate of order `s`, a source order-`r` certificate maps to target order
`s + d * r`.

This deliberately states the generator hypothesis as target module membership:
it can express localized identities more general than a single target
generator factor. -/
theorem aeval_mem_BoxQuadraticModule_of_generator_mem
    (f : Fin n → MvPolynomial (Fin m) ℝ)
    (hfdegree : ∀ i, (f i).totalDegree ≤ d)
    (hgenerator : ∀ i,
      MvPolynomial.aeval f (BoxSemialgebraicGenerator i) ∈
        BoxQuadraticModule m s)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ BoxQuadraticModule n r) :
    MvPolynomial.aeval f p ∈ BoxQuadraticModule m (s + d * r) := by
  obtain ⟨σ0, σ, hsos0, hsos, hdegree0, hdegree, hp⟩ := hp
  have hmap_degree (q : MvPolynomial (Fin n) ℝ) (hq : q.totalDegree ≤ r) :
      (MvPolynomial.aeval f q).totalDegree ≤ d * r :=
    (totalDegree_aeval_le_mul_general f hfdegree q).trans
      (Nat.mul_le_mul_left d hq)
  have hfree : MvPolynomial.aeval f σ0 ∈ BoxQuadraticModule m (s + d * r) :=
    isSOS_mem_BoxQuadraticModule (isSOS_aeval hsos0 f)
      ((hmap_degree σ0 hdegree0).trans (by omega))
  have hterm (i : Fin n) :
      MvPolynomial.aeval f (σ i) *
          MvPolynomial.aeval f (BoxSemialgebraicGenerator i) ∈
        BoxQuadraticModule m (s + d * r) := by
    have hsigma_degree : (σ i).totalDegree ≤ r :=
      totalDegree_le_of_mul_boxSemialgebraicGenerator_totalDegree_le i (hdegree i)
    have hmapped_degree : (MvPolynomial.aeval f (σ i)).totalDegree ≤ d * r :=
      hmap_degree (σ i) hsigma_degree
    exact BoxQuadraticModule_mono (by omega)
      (BoxQuadraticModule_sos_mul (isSOS_aeval (hsos i) f) (hgenerator i))
  rw [hp]
  simpa only [map_add, map_sum, map_mul] using
    BoxQuadraticModule_add hfree (BoxQuadraticModule_sum _ hterm)

/-! ## The sharp single-generator factorization case -/

/-- A sharper substitution theorem for the common case in which every source
box generator maps exactly to an SOS multiple of one selected target box
generator. Because each complete source term is mapped before its degree is
estimated, no extra additive generator order is lost: the target order is
`d * r`. The selected target coordinates need not be distinct. -/
theorem aeval_mem_BoxQuadraticModule_of_generator_sos_mul
    (f : Fin n → MvPolynomial (Fin m) ℝ)
    (hfdegree : ∀ i, (f i).totalDegree ≤ d)
    (target : Fin n → Fin m)
    (multiplier : Fin n → MvPolynomial (Fin m) ℝ)
    (hmultiplier : ∀ i, IsSOS (multiplier i))
    (hgenerator : ∀ i,
      MvPolynomial.aeval f (BoxSemialgebraicGenerator i) =
        multiplier i * BoxSemialgebraicGenerator (target i))
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ BoxQuadraticModule n r) :
    MvPolynomial.aeval f p ∈ BoxQuadraticModule m (d * r) := by
  obtain ⟨σ0, σ, hsos0, hsos, hdegree0, hdegree, hp⟩ := hp
  have hmap_degree (q : MvPolynomial (Fin n) ℝ) (hq : q.totalDegree ≤ r) :
      (MvPolynomial.aeval f q).totalDegree ≤ d * r :=
    (totalDegree_aeval_le_mul_general f hfdegree q).trans
      (Nat.mul_le_mul_left d hq)
  have hfree : MvPolynomial.aeval f σ0 ∈ BoxQuadraticModule m (d * r) :=
    isSOS_mem_BoxQuadraticModule (isSOS_aeval hsos0 f) (hmap_degree σ0 hdegree0)
  have hterm (i : Fin n) :
      MvPolynomial.aeval f (σ i) *
          MvPolynomial.aeval f (BoxSemialgebraicGenerator i) ∈
        BoxQuadraticModule m (d * r) := by
    rw [hgenerator i]
    rw [← mul_assoc]
    apply sos_mul_boxSemialgebraicGenerator_mem_BoxQuadraticModule
    · exact IsSOS_mul (isSOS_aeval (hsos i) f) (hmultiplier i)
    · rw [mul_assoc, ← hgenerator i, ← map_mul]
      exact hmap_degree _ (hdegree i)
  rw [hp]
  simpa only [map_add, map_sum, map_mul] using
    BoxQuadraticModule_add hfree (BoxQuadraticModule_sum _ hterm)

/-! ## Coordinate and selected-univariate substitutions -/

/-- Substitute the target coordinate `target i` for source coordinate `i`.
Injectivity is not required; identifying source coordinates is allowed. -/
def boxCoordinateSubstitution (target : Fin n → Fin m) :
    Fin n → MvPolynomial (Fin m) ℝ :=
  fun i ↦ X (target i)

/-- Coordinate substitution preserves the canonical box quadratic-module
order exactly. -/
theorem aeval_boxCoordinateSubstitution_mem_BoxQuadraticModule
    (target : Fin n → Fin m) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ BoxQuadraticModule n r) :
    MvPolynomial.aeval (boxCoordinateSubstitution target) p ∈
      BoxQuadraticModule m r := by
  simpa using aeval_mem_BoxQuadraticModule_of_generator_sos_mul
    (d := 1) (r := r) (boxCoordinateSubstitution target)
    (fun i ↦ by simp [boxCoordinateSubstitution]) target
    (fun _ ↦ (1 : MvPolynomial (Fin m) ℝ))
    (fun _ ↦ by simpa using IsSOS_sq (1 : MvPolynomial (Fin m) ℝ)) (fun i ↦ by
      simp [boxCoordinateSubstitution, BoxSemialgebraicGenerator]) hp

/-- Substitute a univariate polynomial into a selected target coordinate. -/
def selectedUnivariateSubstitution
    (target : Fin n → Fin m) (q : Fin n → Polynomial ℝ) :
    Fin n → MvPolynomial (Fin m) ℝ :=
  fun i ↦ embedUnivariate (target i) (q i)

/-- Selected-coordinate univariate substitution with explicit box-generator
factorizations. The factorization hypothesis is exactly the algebraic condition
needed for Putinar localization: `1 - q_i(X)^2` must be an SOS multiple of the
selected target generator. -/
theorem aeval_selectedUnivariateSubstitution_mem_BoxQuadraticModule
    (target : Fin n → Fin m) (q : Fin n → Polynomial ℝ)
    (hqdegree : ∀ i, (q i).natDegree ≤ d)
    (multiplier : Fin n → MvPolynomial (Fin m) ℝ)
    (hmultiplier : ∀ i, IsSOS (multiplier i))
    (hfactor : ∀ i,
      1 - (embedUnivariate (target i) (q i)) ^ 2 =
        multiplier i * BoxSemialgebraicGenerator (target i))
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ BoxQuadraticModule n r) :
    MvPolynomial.aeval (selectedUnivariateSubstitution target q) p ∈
      BoxQuadraticModule m (d * r) := by
  apply aeval_mem_BoxQuadraticModule_of_generator_sos_mul
      (selectedUnivariateSubstitution target q) ?_ target multiplier hmultiplier ?_ hp
  · intro i
    exact (totalDegree_embedUnivariate (target i) (q i)).trans (hqdegree i)
  · intro i
    simpa [selectedUnivariateSubstitution, BoxSemialgebraicGenerator] using hfactor i

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarPair
section
/-
  The two-factor localized-product certificate used in the Putinar conversion.
-/



open MvPolynomial Finset Polynomial

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-! ## The localized Chebyshev factors -/

/-- The manuscript parameter `μ = k⁻²`. This is an alias for the kernel parameter
`delta` already used by the matching two-variable Putinar certificate. -/
def putinarPairMu (k : ℕ) : ℝ := delta k

/-- The second-kind Chebyshev factor `U_{k-1}(X_i)`. -/
def putinarPairU (k : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ))

/-- The normalized factor `q_i = k⁻¹ U_{k-1}(X_i)`. -/
def putinarPairQ (k : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((k : ℝ)⁻¹) * putinarPairU k i

/-- The localized generator factor
`a_i = μ (1-X_i²) U_{k-1}(X_i)² = (1-X_i²) q_i²`. -/
def putinarPairFactor (k : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (putinarPairMu k) *
    (BoxSemialgebraicGenerator i * putinarPairU k i ^ 2)

/-- The normalized and unnormalized presentations of the localized factor agree. -/
theorem putinarPairFactor_eq_generator_mul_q_sq (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    putinarPairFactor k i = BoxSemialgebraicGenerator i * putinarPairQ k i ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < k))
  simp only [putinarPairFactor, putinarPairQ, putinarPairMu, delta, pow_two]
  have hscalar : 1 / ((k : ℝ) * (k : ℝ)) = (k : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
    field_simp
  rw [hscalar, MvPolynomial.C_mul]
  ring

/-! ## Pell factorization -/

/-- The Chebyshev Pell identity, lifted to one selected cube coordinate. -/
theorem one_sub_embed_chebyshevT_sq (k : ℕ) (_hk : 1 ≤ k) (i : Fin n) :
    1 - embedUnivariate i (chebyshevT k) ^ 2 =
      putinarPairU k i ^ 2 * BoxSemialgebraicGenerator i := by
  have hpell := chebyshevT_sq_add_one_sub_X_sq_mul_U_sq ((k : ℤ) - 1)
  have hpell' :
      chebyshevT k ^ 2 + (1 - Polynomial.X ^ 2) *
          Polynomial.Chebyshev.U ℝ (k - 1 : ℤ) ^ 2 = 1 := by
    rw [chebyshevT_eq_T_nat]
    simpa [show ((k : ℤ) - 1 + 1) = (k : ℤ) by omega,
      show ((k : ℤ) - 1) = (k - 1 : ℤ) by omega] using hpell
  have hlift := congrArg (embedUnivariate i) hpell'
  simp only [map_add, map_mul, map_one, map_pow] at hlift
  rw [embedUnivariate_one_sub_sq] at hlift
  unfold putinarPairU
  linear_combination -hlift

/-- The multiplier in the lifted Pell identity is an explicit square. -/
theorem putinarPairU_sq_isSOS (k : ℕ) (i : Fin n) :
    IsSOS (putinarPairU k i ^ 2) :=
  IsSOS_sq _

/-! ## The specialized two-variable template -/

/-- At `m = 1`, the matching two-variable certificate has no `E` repair term.
This explicit certificate avoids appealing to general univariate positivity-to-SOS. -/
theorem f_eps_one_mem_BoxQuadraticModule :
    f_eps 1 ∈ BoxQuadraticModule 2 4 := by
  let σ0 : MvPolynomial (Fin 2) ℝ := (X 0 * X 1) ^ 2
  let σ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 1
  refine ⟨σ0, σ, IsSOS_sq _, fun _ ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · simpa [σ] using IsSOS_sq (1 : MvPolynomial (Fin 2) ℝ)
  · dsimp [σ0]
    calc
      ((X 0 * X 1) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ 2 * (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ ≤ 2 * ((X 0 : MvPolynomial (Fin 2) ℝ).totalDegree +
          (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree) := by
        exact Nat.mul_le_mul_left 2 (MvPolynomial.totalDegree_mul _ _)
      _ = 4 := by simp
  · simp only [σ, one_mul]
    exact BoxSemialgebraicGenerator_totalDegree_le_two i |>.trans (by omega)
  · rw [f_eps_eq_gen_prod_add]
    simp only [σ0, σ, Fin.sum_univ_two]
    simp [BoxSemialgebraicGenerator]
    ring

/-! ## Substitution and the localized pair certificate -/

/-- Substitute `T_k` into two selected target coordinates. The selected coordinates need not
be distinct; the intended localized-product use has two distinct coordinates. -/
def putinarPairSubstitution (k : ℕ) (i j : Fin n) :
    Fin 2 → MvPolynomial (Fin n) ℝ
  | 0 => embedUnivariate i (chebyshevT k)
  | 1 => embedUnivariate j (chebyshevT k)

/-- Substituting `T_k` into the explicit `m = 1` template costs exactly a factor `k`
in canonical total-degree order. -/
theorem aeval_f_eps_one_putinarPairSubstitution_mem
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin n) :
    MvPolynomial.aeval (putinarPairSubstitution k i j) (f_eps 1) ∈
      BoxQuadraticModule n (4 * k) := by
  let target : Fin 2 → Fin n := ![i, j]
  let q : Fin 2 → Polynomial ℝ := fun _ ↦ chebyshevT k
  let multiplier : Fin 2 → MvPolynomial (Fin n) ℝ :=
    fun t ↦ putinarPairU k (target t) ^ 2
  have hsub : putinarPairSubstitution k i j = selectedUnivariateSubstitution target q := by
    funext t
    fin_cases t <;> rfl
  rw [hsub]
  have hcert := aeval_selectedUnivariateSubstitution_mem_BoxQuadraticModule
    (d := k) (r := 4) target q (fun _ ↦ by simp [q, natDegree_chebyshevT]) multiplier
    (fun t ↦ putinarPairU_sq_isSOS k (target t))
    (fun t ↦ by
      simpa [q, multiplier] using one_sub_embed_chebyshevT_sq k hk (target t))
    f_eps_one_mem_BoxQuadraticModule
  simpa [Nat.mul_comm] using hcert

/-- Evaluation-free polynomial form of the substituted two-variable corner polynomial. -/
theorem aeval_f_eps_one_putinarPairSubstitution (k : ℕ) (hk : 1 ≤ k)
    (i j : Fin n) :
    MvPolynomial.aeval (putinarPairSubstitution k i j) (f_eps 1) =
      (BoxSemialgebraicGenerator i * putinarPairU k i ^ 2) *
        (BoxSemialgebraicGenerator j * putinarPairU k j ^ 2) + 1 := by
  rw [f_eps_eq_gen_prod_add]
  simp only [map_add, map_mul, map_one]
  simp only [BoxSemialgebraicGenerator, map_sub, map_one, map_pow, MvPolynomial.aeval_X,
    putinarPairSubstitution]
  rw [one_sub_embed_chebyshevT_sq k hk i, one_sub_embed_chebyshevT_sq k hk j]
  simp only [BoxSemialgebraicGenerator]
  ring

/-- The manuscript's `|J| = 2` localized-product certificate:

`a_i a_j + μ²` belongs to the canonical box quadratic module at order `4k`.

The proof starts from the explicit `m = 1` two-variable certificate, substitutes
Chebyshev `T_k` into the two selected coordinates, and scales by `μ²`. -/
theorem putinarPairFactor_mul_add_mu_sq_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin n) :
    putinarPairFactor k i * putinarPairFactor k j +
        MvPolynomial.C (putinarPairMu k ^ 2) ∈
      BoxQuadraticModule n (4 * k) := by
  have hsub := aeval_f_eps_one_putinarPairSubstitution_mem k hk i j
  have hscaled := BoxQuadraticModule_nonneg_scale (putinarPairMu k ^ 2)
    (sq_nonneg (putinarPairMu k)) hsub
  rw [aeval_f_eps_one_putinarPairSubstitution k hk i j] at hscaled
  convert hscaled using 1
  simp only [putinarPairFactor]
  rw [MvPolynomial.C_pow]
  ring

/-- The same pair certificate in the manuscript's normalized notation
`a_i = (1-X_i²) q_i²`. -/
theorem generator_mul_putinarPairQ_sq_pair_add_mu_sq_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin n) :
    (BoxSemialgebraicGenerator i * putinarPairQ k i ^ 2) *
          (BoxSemialgebraicGenerator j * putinarPairQ k j ^ 2) +
        MvPolynomial.C (putinarPairMu k ^ 2) ∈
      BoxQuadraticModule n (4 * k) := by
  rw [← putinarPairFactor_eq_generator_mul_q_sq k hk i,
    ← putinarPairFactor_eq_generator_mul_q_sq k hk j]
  exact putinarPairFactor_mul_add_mu_sq_mem_BoxQuadraticModule k hk i j

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarSplit
section
/-
  The explicit one-variable Chebyshev splitting used by the Putinar conversion.

  The sum of squares is stored as a triangular double sum.  Thus the square
  with second-kind Chebyshev index `q` occurs exactly `k - 1 - q` times, which
  is the manuscript coefficient without introducing square roots of scalars.
-/



open MvPolynomial Finset Polynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-! ## A finite univariate Chebyshev identity -/

/-- The prefix sum `∑_{q < k} U_q²`. -/
private def chebyshevUSqPrefix (k : ℕ) : Polynomial ℝ :=
  ∑ q ∈ Finset.range k, Polynomial.Chebyshev.U ℝ (q : ℤ) ^ 2

private theorem chebyshevUSqPrefix_succ (m : ℕ) :
    chebyshevUSqPrefix (m + 1) =
      chebyshevUSqPrefix m + Polynomial.Chebyshev.U ℝ (m : ℤ) ^ 2 := by
  simp [chebyshevUSqPrefix, Finset.sum_range_succ]

/-- The triangular square sum.  The term `U_q²` occurs once for each
`t` with `q ≤ t < k - 1`, hence with multiplicity `k - 1 - q`. -/
private def chebyshevSplitTriangularSum (k : ℕ) : Polynomial ℝ :=
  ∑ t ∈ Finset.range (k - 1), chebyshevUSqPrefix (t + 1)

/-- The determinant-one identity for two consecutive second-kind Chebyshev
polynomials. -/
private theorem chebyshevU_pair_pell (m : ℕ) :
    Polynomial.Chebyshev.U ℝ (m : ℤ) ^ 2 +
        Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1) ^ 2 -
      2 * Polynomial.X * Polynomial.Chebyshev.U ℝ (m : ℤ) *
        Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1) = 1 := by
  have hpell := chebyshevT_sq_add_one_sub_X_sq_mul_U_sq ((m : ℤ) - 1)
  have hTU := Polynomial.Chebyshev.T_eq_U_sub_X_mul_U (ℝ) (m : ℤ)
  rw [show (m : ℤ) - 1 + 1 = m by omega] at hpell
  rw [hTU] at hpell
  linear_combination (norm := ring_nf) hpell

/-- The first-difference identity driving the triangular square decomposition. -/
private theorem chebyshevU_sq_difference_add_prefix (m : ℕ) :
    Polynomial.Chebyshev.U ℝ (m : ℤ) ^ 2 -
        Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1) ^ 2 +
      4 * (1 - Polynomial.X ^ 2) * chebyshevUSqPrefix m =
        Polynomial.C ((2 * m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero =>
      simp [chebyshevUSqPrefix, Polynomial.Chebyshev.U_zero,
        Polynomial.Chebyshev.U_neg_one]
  | succ m ih =>
      have hrec := Polynomial.Chebyshev.U_add_two (ℝ) ((m : ℤ) - 1)
      have hpell := chebyshevU_pair_pell m
      rw [show (m : ℤ) - 1 + 2 = (m + 1 : ℕ) by omega,
        show (m : ℤ) - 1 + 1 = m by omega] at hrec
      have hindex : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [chebyshevUSqPrefix_succ, hindex, hrec]
      have hconst :
          Polynomial.C (((2 * (m + 1) + 1 : ℕ) : ℝ)) =
            Polynomial.C (((2 * m + 1 : ℕ) : ℝ)) + 2 := by
        norm_num [Nat.cast_add, Nat.cast_mul, Polynomial.C_ofNat]
        ring
      rw [hconst]
      linear_combination (norm := ring_nf) ih + 2 * hpell

/-- Recurrence for the triangular sum. -/
private theorem chebyshevSplitTriangularSum_succ (k : ℕ) (hk : 1 ≤ k) :
    chebyshevSplitTriangularSum (k + 1) =
      chebyshevSplitTriangularSum k + chebyshevUSqPrefix k := by
  simp only [chebyshevSplitTriangularSum]
  change (∑ t ∈ Finset.range k, chebyshevUSqPrefix (t + 1)) =
    (∑ t ∈ Finset.range (k - 1), chebyshevUSqPrefix (t + 1)) +
      chebyshevUSqPrefix k
  rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
  simp [Nat.sub_add_cancel hk]

/-- Explicit finite square decomposition of `k² - U_{k-1}²`. -/
private theorem chebyshev_sq_sub_U_sq_eq_triangular (k : ℕ) (hk : 1 ≤ k) :
    Polynomial.C ((k : ℝ) ^ 2) -
        Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ) ^ 2 =
      4 * (1 - Polynomial.X ^ 2) * chebyshevSplitTriangularSum k := by
  induction k, hk using Nat.le_induction with
  | base => simp [chebyshevSplitTriangularSum, Polynomial.Chebyshev.U_zero]
  | succ k hk ih =>
      have hdiff := chebyshevU_sq_difference_add_prefix k
      have htri := chebyshevSplitTriangularSum_succ k hk
      rw [htri]
      rw [show k + 1 - 1 = k by omega]
      have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hkm1] at ih
      have hscalar : ((k + 1 : ℕ) : ℝ) ^ 2 =
          (k : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) := by
        norm_num [Nat.cast_add, Nat.cast_mul, Polynomial.C_ofNat]
        ring
      rw [hscalar, map_add]
      linear_combination (norm := ring_nf) ih - hdiff

/-! ## The multivariate split -/

/-- The normalized first-kind Chebyshev factor `c_i = k⁻¹ T_k(X_i)`. -/
def putinarSplitC (k : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((k : ℝ)⁻¹) * embedUnivariate i (chebyshevT k)

/-- The residual factor `s_i = g_i - a_i`. -/
def putinarSplitS (k : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  BoxSemialgebraicGenerator i - putinarPairFactor k i

/-- A root in the explicit triangular SOS decomposition of `s_i`. -/
def putinarSplitRoot (i : Fin n) (q : ℕ) : MvPolynomial (Fin n) ℝ :=
  BoxSemialgebraicGenerator i *
    embedUnivariate i (Polynomial.Chebyshev.U ℝ (q : ℤ))

/-- The explicit triangular sum of squares for the residual factor. -/
def putinarSplitSquareSum (k : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ t ∈ Finset.range (k - 1), ∑ q ∈ Finset.range (t + 1), putinarSplitRoot i q ^ 2

/-- The split is definitionally exhaustive: `g_i = s_i + a_i`. -/
theorem boxGenerator_eq_putinarSplitS_add_factor (k : ℕ) (i : Fin n) :
    BoxSemialgebraicGenerator i = putinarSplitS k i + putinarPairFactor k i := by
  simp [putinarSplitS]

/-- The complementary localized factor is the explicit square `c_i²`. -/
theorem putinarPairMu_sub_factor_eq_putinarSplitC_sq
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    MvPolynomial.C (putinarPairMu k) - putinarPairFactor k i =
      putinarSplitC k i ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < k))
  have hpell := one_sub_embed_chebyshevT_sq k hk i
  simp only [putinarSplitC, putinarPairFactor, putinarPairMu, delta]
  have hscalar : 1 / (k : ℝ) ^ 2 = (k : ℝ)⁻¹ ^ 2 := by
    field_simp
  rw [hscalar]
  rw [show BoxSemialgebraicGenerator i * putinarPairU k i ^ 2 =
      1 - embedUnivariate i (chebyshevT k) ^ 2 by
        rw [hpell]
        ring]
  rw [MvPolynomial.C_pow]
  ring


private theorem embed_chebyshevSplitTriangularSum (k : ℕ) (i : Fin n) :
    embedUnivariate i (chebyshevSplitTriangularSum k) =
      ∑ t ∈ Finset.range (k - 1),
        ∑ q ∈ Finset.range (t + 1),
          embedUnivariate i (Polynomial.Chebyshev.U ℝ (q : ℤ)) ^ 2 := by
  simp [chebyshevSplitTriangularSum, chebyshevUSqPrefix]

/-- The triangular square sum is the generator square times the lifted
univariate triangular sum. -/
theorem putinarSplitSquareSum_eq_generator_sq_mul (k : ℕ) (i : Fin n) :
    putinarSplitSquareSum k i =
      BoxSemialgebraicGenerator i ^ 2 *
        embedUnivariate i (chebyshevSplitTriangularSum k) := by
  rw [embed_chebyshevSplitTriangularSum]
  unfold putinarSplitSquareSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  unfold putinarSplitRoot
  ring

/-- The residual has the explicit finite triangular SOS decomposition. -/
theorem putinarSplitS_eq_scaled_squareSum
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    putinarSplitS k i =
      MvPolynomial.C (4 * putinarPairMu k) * putinarSplitSquareSum k i := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < k))
  have huni := chebyshev_sq_sub_U_sq_eq_triangular k hk
  have hembedfour :
      embedUnivariate i (4 : Polynomial ℝ) = (4 : MvPolynomial (Fin n) ℝ) :=
    map_ofNat (embedUnivariate i) 4
  have hlift :
      MvPolynomial.C ((k : ℝ) ^ 2) -
          embedUnivariate i (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)) ^ 2 =
        (4 : MvPolynomial (Fin n) ℝ) * BoxSemialgebraicGenerator i *
          embedUnivariate i (chebyshevSplitTriangularSum k) := by
    simpa [embedUnivariate_one_sub_sq, hembedfour] using congrArg (embedUnivariate i) huni
  have hscalar : (1 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = 1 := by field_simp
  have hCscalar :
      (MvPolynomial.C (1 / (k : ℝ) ^ 2) : MvPolynomial (Fin n) ℝ) *
        MvPolynomial.C ((k : ℝ) ^ 2) = 1 := by
    rw [← MvPolynomial.C_mul, hscalar, MvPolynomial.C_1]
  have hCfour :
      (4 : MvPolynomial (Fin n) ℝ) * MvPolynomial.C (1 / (k : ℝ) ^ 2) =
        MvPolynomial.C (4 * (1 / (k : ℝ) ^ 2)) := by
    change MvPolynomial.C 4 * MvPolynomial.C (1 / (k : ℝ) ^ 2) = _
    rw [← MvPolynomial.C_mul]
  rw [putinarSplitSquareSum_eq_generator_sq_mul]
  simp only [putinarSplitS, putinarPairFactor, putinarPairMu, delta]
  unfold putinarPairU
  calc
    BoxSemialgebraicGenerator i -
        MvPolynomial.C (1 / (k : ℝ) ^ 2) *
          (BoxSemialgebraicGenerator i *
            embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)) ^ 2) =
        MvPolynomial.C (1 / (k : ℝ) ^ 2) * BoxSemialgebraicGenerator i *
          (MvPolynomial.C ((k : ℝ) ^ 2) -
            embedUnivariate i (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)) ^ 2) := by
      rw [show (k - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) by omega]
      linear_combination (norm := ring_nf) -BoxSemialgebraicGenerator i * hCscalar
    _ = MvPolynomial.C (1 / (k : ℝ) ^ 2) * BoxSemialgebraicGenerator i *
          ((4 : MvPolynomial (Fin n) ℝ) * BoxSemialgebraicGenerator i *
            embedUnivariate i (chebyshevSplitTriangularSum k)) := by rw [hlift]
    _ = MvPolynomial.C (4 * (1 / (k : ℝ) ^ 2)) *
          (BoxSemialgebraicGenerator i ^ 2 *
            embedUnivariate i (chebyshevSplitTriangularSum k)) := by
      linear_combination (norm := ring_nf)
        (BoxSemialgebraicGenerator i ^ 2 *
          embedUnivariate i (chebyshevSplitTriangularSum k)) * hCfour


/-- Every root occurring in the triangular decomposition has degree at most `k`. -/
theorem putinarSplitRoot_totalDegree_le
    (k : ℕ) (i : Fin n) (t q : ℕ)
    (ht : t ∈ Finset.range (k - 1)) (hq : q ∈ Finset.range (t + 1)) :
    (putinarSplitRoot i q).totalDegree ≤ k := by
  have hqk : q + 2 ≤ k := by
    simp only [Finset.mem_range] at ht hq
    omega
  unfold putinarSplitRoot
  calc
    (BoxSemialgebraicGenerator i *
        embedUnivariate i (Polynomial.Chebyshev.U ℝ (q : ℤ))).totalDegree ≤
        (BoxSemialgebraicGenerator i).totalDegree +
          (embedUnivariate i (Polynomial.Chebyshev.U ℝ (q : ℤ))).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 2 + q := by
      gcongr
      · exact boxSemialgebraicGenerator_totalDegree_le_two i
      · exact (totalDegree_embedUnivariate i _).trans_eq
          (Polynomial.Chebyshev.natDegree_U_natCast ℝ q)
    _ ≤ k := by omega

/-- The normalized first-kind factor has degree at most `k`. -/
theorem putinarSplitC_totalDegree_le (k : ℕ) (i : Fin n) :
    (putinarSplitC k i).totalDegree ≤ k := by
  unfold putinarSplitC
  calc
    (MvPolynomial.C ((k : ℝ)⁻¹) * embedUnivariate i (chebyshevT k)).totalDegree ≤
        (MvPolynomial.C ((k : ℝ)⁻¹)).totalDegree +
          (embedUnivariate i (chebyshevT k)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + k := by
      gcongr
      · simp
      · exact (totalDegree_embedUnivariate i _).trans_eq (natDegree_chebyshevT k)
    _ = k := by omega

/-- The localized factor `a_i` has degree at most `2k`. -/
theorem putinarPairFactor_totalDegree_le
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    (putinarPairFactor k i).totalDegree ≤ 2 * k := by
  unfold putinarPairFactor putinarPairU
  have hU :
      (embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ))).totalDegree ≤ k - 1 := by
    apply totalDegree_embedUnivariate i _ |>.trans
    rw [Polynomial.Chebyshev.natDegree_U]
    have hcast : ((k - 1 : ℤ) + 1).natAbs = k := by
      rw [show (k - 1 : ℤ) + 1 = (k : ℤ) by omega]
      exact Int.natAbs_natCast k
    rw [hcast]
  calc
    (MvPolynomial.C (putinarPairMu k) *
        (BoxSemialgebraicGenerator i *
          embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)) ^ 2)).totalDegree ≤
        (MvPolynomial.C (putinarPairMu k)).totalDegree +
          (BoxSemialgebraicGenerator i *
            embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)) ^ 2).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (2 + 2 * (k - 1)) := by
      apply Nat.add_le_add
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (boxSemialgebraicGenerator_totalDegree_le_two i)
            ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hU)))
    _ = 2 * k := by omega

/-- The residual factor `s_i` has degree at most `2k`. -/
theorem putinarSplitS_totalDegree_le
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    (putinarSplitS k i).totalDegree ≤ 2 * k := by
  unfold putinarSplitS
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (boxSemialgebraicGenerator_totalDegree_le_two i |>.trans (by omega))
      (putinarPairFactor_totalDegree_le k hk i))

/-- The explicit triangular square sum is an SOS. -/
theorem putinarSplitSquareSum_isSOS (k : ℕ) (i : Fin n) :
    IsSOS (putinarSplitSquareSum k i) := by
  unfold putinarSplitSquareSum
  apply IsSOS_sum_finset
  intro t ht
  apply IsSOS_sum_finset
  intro q hq
  exact IsSOS_sq _

/-- The residual factor is SOS by the explicit finite Chebyshev decomposition;
no univariate nonnegativity-to-SOS theorem is used. -/
theorem putinarSplitS_isSOS
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) : IsSOS (putinarSplitS k i) := by
  rw [putinarSplitS_eq_scaled_squareSum k hk i]
  apply IsSOS_nonneg_scale (putinarSplitSquareSum_isSOS k i)
  unfold putinarPairMu delta
  positivity

/-- The complete explicit SOS polynomial has degree at most `2k`. -/
theorem putinarSplitSquareSum_totalDegree_le
    (k : ℕ) (i : Fin n) : (putinarSplitSquareSum k i).totalDegree ≤ 2 * k := by
  unfold putinarSplitSquareSum
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t ht
  apply MvPolynomial.totalDegree_finsetSum_le
  intro q hq
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left 2 (putinarSplitRoot_totalDegree_le k i t q ht hq))


/-- The manuscript weighted square sum, with zero-based Chebyshev index `q`. -/
def putinarSplitWeightedSquareSum (k : ℕ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ q ∈ Finset.range (k - 1),
    MvPolynomial.C ((k - 1 - q : ℕ) : ℝ) * putinarSplitRoot i q ^ 2

private def putinarSplitWeightedAux (m : ℕ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ q ∈ Finset.range m,
    MvPolynomial.C ((m - q : ℕ) : ℝ) * putinarSplitRoot i q ^ 2

private theorem putinarSplitWeightedAux_succ (m : ℕ) (i : Fin n) :
    putinarSplitWeightedAux (m + 1) i =
      putinarSplitWeightedAux m i +
        ∑ q ∈ Finset.range (m + 1), putinarSplitRoot i q ^ 2 := by
  unfold putinarSplitWeightedAux
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rw [show m + 1 - m = 1 by omega]
  simp only [Nat.cast_one, MvPolynomial.C_1, one_mul]
  rw [← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hqm : q < m := Finset.mem_range.mp hq
  have hsub : m + 1 - q = (m - q) + 1 := by omega
  rw [hsub, Nat.cast_add, Nat.cast_one, map_add, MvPolynomial.C_1]
  ring

private theorem putinarSplitTriangularSum_eq_weightedAux
    (m : ℕ) (i : Fin n) :
    (∑ t ∈ Finset.range m,
      ∑ q ∈ Finset.range (t + 1), putinarSplitRoot i q ^ 2) =
        putinarSplitWeightedAux m i := by
  induction m with
  | zero => simp [putinarSplitWeightedAux]
  | succ m ih =>
      rw [Finset.sum_range_succ, putinarSplitWeightedAux_succ, ih]

/-- The triangular implementation is exactly the manuscript weighted sum:
the root with index `q` has multiplicity `k - 1 - q`. -/
theorem putinarSplitSquareSum_eq_weightedSquareSum (k : ℕ) (i : Fin n) :
    putinarSplitSquareSum k i = putinarSplitWeightedSquareSum k i := by
  unfold putinarSplitSquareSum putinarSplitWeightedSquareSum
  exact putinarSplitTriangularSum_eq_weightedAux (k - 1) i

/-- Literal weighted form of the explicit Chebyshev split:
`(4/k²) ∑_{q<k-1} (k-1-q) (g_i U_q(X_i))²`. -/
theorem putinarSplitS_eq_weighted_squareSum
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    putinarSplitS k i =
      MvPolynomial.C (4 * putinarPairMu k) * putinarSplitWeightedSquareSum k i := by
  rw [putinarSplitS_eq_scaled_squareSum k hk i,
    putinarSplitSquareSum_eq_weightedSquareSum]


/-- The normalized second-kind factor has degree at most `k - 1`. -/
theorem putinarPairQ_totalDegree_le
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    (putinarPairQ k i).totalDegree ≤ k - 1 := by
  unfold putinarPairQ putinarPairU
  have hind : (k - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
  calc
    (MvPolynomial.C (k : ℝ)⁻¹ *
        embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ))).totalDegree ≤
      (MvPolynomial.C (k : ℝ)⁻¹).totalDegree +
        (embedUnivariate i (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ))).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (k - 1) := by
      apply Nat.add_le_add
      · simp
      · rw [hind]
        exact (totalDegree_embedUnivariate i _).trans_eq
          (Polynomial.Chebyshev.natDegree_U_natCast ℝ (k - 1))
    _ = k - 1 := by omega

/-- On the cube, the localized and residual factors satisfy the manuscript
bounds `0 ≤ a_i ≤ μ` and `0 ≤ s_i ≤ g_i`. -/
theorem putinarSplit_bounds_on_hypercube
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    0 ≤ MvPolynomial.eval x (putinarPairFactor k i) ∧
      MvPolynomial.eval x (putinarPairFactor k i) ≤ putinarPairMu k ∧
      0 ≤ MvPolynomial.eval x (putinarSplitS k i) ∧
      MvPolynomial.eval x (putinarSplitS k i) ≤
        MvPolynomial.eval x (BoxSemialgebraicGenerator i) := by
  have hg : 0 ≤ MvPolynomial.eval x (BoxSemialgebraicGenerator i) :=
    BoxSemialgebraicGenerator_nonneg_on_hypercube i x hx
  have ha : 0 ≤ MvPolynomial.eval x (putinarPairFactor k i) := by
    rw [putinarPairFactor_eq_generator_mul_q_sq k hk i]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow]
    positivity
  have hs : 0 ≤ MvPolynomial.eval x (putinarSplitS k i) :=
    IsSOS_nonneg _ (putinarSplitS_isSOS k hk i) x (Set.mem_univ x)
  have ha_le : MvPolynomial.eval x (putinarPairFactor k i) ≤ putinarPairMu k := by
    have hcomp := congrArg (MvPolynomial.eval x)
      (putinarPairMu_sub_factor_eq_putinarSplitC_sq k hk i)
    simp only [map_sub, MvPolynomial.eval_C, map_pow] at hcomp
    nlinarith [sq_nonneg (MvPolynomial.eval x (putinarSplitC k i))]
  have hs_le : MvPolynomial.eval x (putinarSplitS k i) ≤
      MvPolynomial.eval x (BoxSemialgebraicGenerator i) := by
    have hsplit := congrArg (MvPolynomial.eval x)
      (boxGenerator_eq_putinarSplitS_add_factor k i)
    simp only [map_add] at hsplit
    linarith
  exact ⟨ha, ha_le, hs, hs_le⟩


/-- The manuscript formula in literal zero-based notation:
`(4/k²) g_i² ∑_{q < k-1} (k-1-q) U_q(X_i)²`. -/
theorem putinarSplitS_eq_explicit_chebyshev_sum
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    putinarSplitS k i =
      MvPolynomial.C (4 * putinarPairMu k) * BoxSemialgebraicGenerator i ^ 2 *
        ∑ q ∈ Finset.range (k - 1),
          MvPolynomial.C ((k - 1 - q : ℕ) : ℝ) *
            embedUnivariate i (Polynomial.Chebyshev.U ℝ (q : ℤ)) ^ 2 := by
  rw [putinarSplitS_eq_weighted_squareSum k hk i]
  have hweighted :
      putinarSplitWeightedSquareSum k i = BoxSemialgebraicGenerator i ^ 2 *
        ∑ q ∈ Finset.range (k - 1),
          MvPolynomial.C ((k - 1 - q : ℕ) : ℝ) *
            embedUnivariate i (Polynomial.Chebyshev.U ℝ (q : ℤ)) ^ 2 := by
    unfold putinarSplitWeightedSquareSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    unfold putinarSplitRoot
    ring
  rw [hweighted]
  ring

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarLocalizedProducts
section
/-
  Localized-product certificates for the Putinar extension.

  This file formalizes the finite auxiliary-cube identity from the manuscript
  and substitutes the localized Chebyshev factors into it.  The result works
  for an arbitrary finite family of coordinates and records canonical total
  certificate degree.
-/



open MvPolynomial Finset Polynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n j : ℕ}

/-! ## The finite auxiliary-cube certificate -/

/-- The square-free coordinate monomial indexed by `L`. -/
def cubeVariableProduct (L : Finset (Fin j)) : MvPolynomial (Fin j) ℝ :=
  ∏ i ∈ L, X i

/-- The product of the coordinates of `L` preceding `i` in the canonical
linear order. -/
def cubeVariablePrefix (L : Finset (Fin j)) (i : Fin j) :
    MvPolynomial (Fin j) ℝ :=
  ∏ t ∈ L.filter (fun t ↦ t < i), X t

/-- The coordinate monomial has degree at most the size of its support. -/
theorem cubeVariableProduct_totalDegree_le_card (L : Finset (Fin j)) :
    (cubeVariableProduct L).totalDegree ≤ L.card := by
  unfold cubeVariableProduct
  calc
    (∏ i ∈ L, (X i : MvPolynomial (Fin j) ℝ)).totalDegree ≤
        ∑ i ∈ L, (X i : MvPolynomial (Fin j) ℝ).totalDegree :=
      MvPolynomial.totalDegree_finsetProd L _
    _ = L.card := by simp

/-- The ordered telescoping identity for a square-free coordinate monomial. -/
theorem one_sub_cubeVariableProduct_sq (L : Finset (Fin j)) :
    1 - cubeVariableProduct L ^ 2 =
      ∑ i ∈ L,
        cubeVariablePrefix L i ^ 2 * BoxSemialgebraicGenerator i := by
  classical
  have h := Finset.prod_one_sub_ordered L
    (fun i ↦ (1 - (X i : MvPolynomial (Fin j) ℝ) ^ 2))
  simp only [sub_sub_cancel] at h
  unfold cubeVariableProduct cubeVariablePrefix BoxSemialgebraicGenerator
  simp_rw [← Finset.prod_pow]
  have hsum :
      ∑ i ∈ L, (1 - (X i : MvPolynomial (Fin j) ℝ) ^ 2) *
          ∏ t ∈ L.filter (fun t ↦ t < i), X t ^ 2 =
        ∑ i ∈ L, (∏ t ∈ L.filter (fun t ↦ t < i), X t ^ 2) *
          (1 - X i ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [← hsum, h]
  ring

/-- For every square-free monomial `z_L`, the polynomial `1 + z_L` has an
explicit quadratic-module certificate of canonical order `2j`. -/
theorem one_add_cubeVariableProduct_mem_BoxQuadraticModule
    (L : Finset (Fin j)) :
    1 + cubeVariableProduct L ∈ BoxQuadraticModule j (2 * j) := by
  classical
  let z := cubeVariableProduct L
  let free : MvPolynomial (Fin j) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * (1 + z) ^ 2
  let term : Fin j → MvPolynomial (Fin j) ℝ := fun i ↦
    if i ∈ L then
      MvPolynomial.C (1 / 2 : ℝ) *
        (cubeVariablePrefix L i ^ 2 * BoxSemialgebraicGenerator i)
    else 0
  have hzdegree : z.totalDegree ≤ j := by
    exact (cubeVariableProduct_totalDegree_le_card L).trans (by
      simpa using Finset.card_le_card (Finset.subset_univ L))
  have hfree_degree : free.totalDegree ≤ 2 * j := by
    dsimp [free]
    have hadd : (1 + z).totalDegree ≤ j := by
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by simp) hzdegree)
    have hpow : ((1 + z) ^ 2).totalDegree ≤ 2 * j :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hadd)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hpow)
  have hfree : free ∈ BoxQuadraticModule j (2 * j) := by
    apply isSOS_mem_BoxQuadraticModule
    · dsimp [free]
      exact IsSOS_nonneg_scale (IsSOS_sq _) (1 / 2 : ℝ) (by norm_num)
    · exact hfree_degree
  have hterm (i : Fin j) : term i ∈ BoxQuadraticModule j (2 * j) := by
    by_cases hi : i ∈ L
    · rw [show term i = MvPolynomial.C (1 / 2 : ℝ) *
          (cubeVariablePrefix L i ^ 2 * BoxSemialgebraicGenerator i) by
            simp [term, hi]]
      have hprefix :
          (cubeVariablePrefix L i).totalDegree ≤
            (L.filter (fun t ↦ t < i)).card := by
        simpa [cubeVariablePrefix, cubeVariableProduct] using
          cubeVariableProduct_totalDegree_le_card
            (L.filter (fun t ↦ t < i))
      have hprefix_sq :
          (cubeVariablePrefix L i ^ 2).totalDegree ≤
            2 * (L.filter (fun t ↦ t < i)).card :=
        (MvPolynomial.totalDegree_pow _ _).trans
          (Nat.mul_le_mul_left 2 hprefix)
      have hmultiplier :
          (MvPolynomial.C (1 / 2 : ℝ) *
            cubeVariablePrefix L i ^ 2).totalDegree ≤
              2 * (L.filter (fun t ↦ t < i)).card :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hprefix_sq)
      have hproper : (L.filter (fun t ↦ t < i)).card < L.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, hi, by simp⟩)
      have hLj : L.card ≤ j := by
        simpa using Finset.card_le_card (Finset.subset_univ L)
      have hdegree :
          ((MvPolynomial.C (1 / 2 : ℝ) * cubeVariablePrefix L i ^ 2) *
            BoxSemialgebraicGenerator i).totalDegree ≤ 2 * j := by
        calc
          ((MvPolynomial.C (1 / 2 : ℝ) * cubeVariablePrefix L i ^ 2) *
              BoxSemialgebraicGenerator i).totalDegree ≤
              (MvPolynomial.C (1 / 2 : ℝ) *
                cubeVariablePrefix L i ^ 2).totalDegree +
                (BoxSemialgebraicGenerator i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ 2 * (L.filter (fun t ↦ t < i)).card + 2 :=
            Nat.add_le_add hmultiplier
              (boxSemialgebraicGenerator_totalDegree_le_two i)
          _ ≤ 2 * j := by omega
      have hmem := sos_mul_boxSemialgebraicGenerator_mem_BoxQuadraticModule i
        (MvPolynomial.C (1 / 2 : ℝ) * cubeVariablePrefix L i ^ 2)
        (IsSOS_nonneg_scale (IsSOS_sq _) (1 / 2 : ℝ) (by norm_num)) hdegree
      simpa only [mul_assoc] using hmem
    · simp [term, hi, zero_mem_BoxQuadraticModule]
  have hsum : ∑ i, term i ∈ BoxQuadraticModule j (2 * j) :=
    BoxQuadraticModule_sum term hterm
  have hadd := BoxQuadraticModule_add hfree hsum
  have hidentity : free + ∑ i, term i = 1 + z := by
    have hsumterm :
        (∑ i : Fin j, if i ∈ L then
            MvPolynomial.C (1 / 2 : ℝ) *
              (cubeVariablePrefix L i ^ 2 * BoxSemialgebraicGenerator i)
          else 0) =
          MvPolynomial.C (1 / 2 : ℝ) *
            ∑ i ∈ L, cubeVariablePrefix L i ^ 2 *
              BoxSemialgebraicGenerator i := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    dsimp [free, term]
    rw [hsumterm, ← one_sub_cubeVariableProduct_sq L]
    dsimp [z]
    have hc :
        MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C 2 =
          (1 : MvPolynomial (Fin j) ℝ) := by
      rw [← MvPolynomial.C_mul]
      norm_num
    ring_nf
    change MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C 2 +
      MvPolynomial.C (1 / 2 : ℝ) * z * MvPolynomial.C 2 = 1 + z
    calc
      _ = (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C 2) +
          (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C 2) * z := by ring
      _ = 1 + z := by rw [hc]; ring
  rw [hidentity] at hadd
  exact hadd

/-- The auxiliary polynomial used for localized products. -/
def putinarAuxiliaryPolynomial (j : ℕ) : MvPolynomial (Fin j) ℝ :=
  1 + MvPolynomial.C ((2 : ℝ)⁻¹ ^ j) * ∏ i : Fin j, (1 + X i)

/-- The finite auxiliary-cube identity is a quadratic-module certificate of
canonical order `2j`. -/
theorem putinarAuxiliaryPolynomial_mem_BoxQuadraticModule (j : ℕ) :
    putinarAuxiliaryPolynomial j ∈ BoxQuadraticModule j (2 * j) := by
  have hsum :
      (∑ L : Finset (Fin j), (1 + cubeVariableProduct L)) ∈
        BoxQuadraticModule j (2 * j) :=
    BoxQuadraticModule_sum _ (fun L ↦
      one_add_cubeVariableProduct_mem_BoxQuadraticModule L)
  have hscaled := BoxQuadraticModule_nonneg_scale ((2 : ℝ)⁻¹ ^ j)
    (by positivity) hsum
  have hidentity :
      MvPolynomial.C ((2 : ℝ)⁻¹ ^ j) *
          (∑ L : Finset (Fin j), (1 + cubeVariableProduct L)) =
        putinarAuxiliaryPolynomial j := by
    rw [Finset.sum_add_distrib]
    rw [show (∑ _L : Finset (Fin j), (1 : MvPolynomial (Fin j) ℝ)) =
        (2 : MvPolynomial (Fin j) ℝ) ^ j by simp]
    rw [show (∑ L : Finset (Fin j), cubeVariableProduct L) =
        ∏ i : Fin j, (1 + X i : MvPolynomial (Fin j) ℝ) by
          rw [Finset.prod_one_add]
          simp [cubeVariableProduct]]
    unfold putinarAuxiliaryPolynomial
    rw [mul_add]
    have hcoeff : (2 : ℝ)⁻¹ ^ j * 2 ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    have htwoPoly : (2 : MvPolynomial (Fin j) ℝ) ^ j =
        MvPolynomial.C ((2 : ℝ) ^ j) := by
      change MvPolynomial.C 2 ^ j = MvPolynomial.C (2 ^ j)
      rw [map_pow]
    rw [htwoPoly, ← MvPolynomial.C_mul, hcoeff]
    simp
  rw [hidentity] at hscaled
  exact hscaled

/-! ## Localized Chebyshev substitution -/

/-- The auxiliary variable `z_t` is replaced by `1 - 2 T_k(X_{i_t})²`. -/
def putinarLocalizedSubstitution (k : ℕ) (target : Fin j → Fin n) :
    Fin j → MvPolynomial (Fin n) ℝ := fun t ↦
  1 - MvPolynomial.C 2 * embedUnivariate (target t) (chebyshevT k) ^ 2

/-- Each localized substitution polynomial has degree at most `2k`. -/
theorem putinarLocalizedSubstitution_totalDegree_le
    (k : ℕ) (target : Fin j → Fin n) (t : Fin j) :
    (putinarLocalizedSubstitution k target t).totalDegree ≤ 2 * k := by
  unfold putinarLocalizedSubstitution
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp
  · have hT :
        (embedUnivariate (target t) (chebyshevT k)).totalDegree ≤ k := by
      exact (totalDegree_embedUnivariate _ _).trans (by
        rw [natDegree_chebyshevT])
    have hpow :
        (embedUnivariate (target t) (chebyshevT k) ^ 2).totalDegree ≤
          2 * k :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hT)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hpow)

/-- Each source generator maps to an explicit SOS multiple of the selected
target generator. -/
theorem aeval_generator_putinarLocalizedSubstitution
    (k : ℕ) (hk : 1 ≤ k) (target : Fin j → Fin n) (t : Fin j) :
    MvPolynomial.aeval (putinarLocalizedSubstitution k target)
        (BoxSemialgebraicGenerator t) =
      (MvPolynomial.C 4 *
          (embedUnivariate (target t) (chebyshevT k) *
            putinarPairU k (target t)) ^ 2) *
        BoxSemialgebraicGenerator (target t) := by
  simp only [BoxSemialgebraicGenerator, map_sub, map_one, map_pow,
    MvPolynomial.aeval_X]
  change
    1 - (1 - 2 * embedUnivariate (target t) (chebyshevT k) ^ 2) ^ 2 =
      (4 * (embedUnivariate (target t) (chebyshevT k) *
        putinarPairU k (target t)) ^ 2) *
        (1 - X (target t) ^ 2)
  have hpell := one_sub_embed_chebyshevT_sq k hk (target t)
  simp only [BoxSemialgebraicGenerator] at hpell
  calc
    1 - (1 - 2 * embedUnivariate (target t) (chebyshevT k) ^ 2) ^ 2 =
        4 * embedUnivariate (target t) (chebyshevT k) ^ 2 *
          (1 - embedUnivariate (target t) (chebyshevT k) ^ 2) := by ring
    _ = (4 * (embedUnivariate (target t) (chebyshevT k) *
          putinarPairU k (target t)) ^ 2) * (1 - X (target t) ^ 2) := by
      rw [hpell]
      ring

/-- The left side of the substituted auxiliary certificate is exactly the
localized product plus its correction. -/
theorem scale_aeval_putinarAuxiliaryPolynomial
    (k : ℕ) (hk : 1 ≤ k) (target : Fin j → Fin n) :
    MvPolynomial.C (putinarPairMu k ^ j) *
        MvPolynomial.aeval (putinarLocalizedSubstitution k target)
          (putinarAuxiliaryPolynomial j) =
      (∏ t : Fin j, putinarPairFactor k (target t)) +
        MvPolynomial.C (putinarPairMu k ^ j) := by
  let b : Fin j → MvPolynomial (Fin n) ℝ := fun t ↦
    BoxSemialgebraicGenerator (target t) * putinarPairU k (target t) ^ 2
  have hone (t : Fin j) :
      1 + putinarLocalizedSubstitution k target t = MvPolynomial.C 2 * b t := by
    change 1 + (1 - 2 * embedUnivariate (target t) (chebyshevT k) ^ 2) =
      2 * (BoxSemialgebraicGenerator (target t) *
        putinarPairU k (target t) ^ 2)
    have hpell := one_sub_embed_chebyshevT_sq k hk (target t)
    calc
      1 + (1 - 2 * embedUnivariate (target t) (chebyshevT k) ^ 2) =
          2 * (1 - embedUnivariate (target t) (chebyshevT k) ^ 2) := by ring
      _ = 2 * (BoxSemialgebraicGenerator (target t) *
          putinarPairU k (target t) ^ 2) := by rw [hpell]; ring
  have hprod_one :
      (∏ t : Fin j, (1 + putinarLocalizedSubstitution k target t)) =
        MvPolynomial.C ((2 : ℝ) ^ j) * ∏ t : Fin j, b t := by
    calc
      (∏ t : Fin j, (1 + putinarLocalizedSubstitution k target t)) =
          ∏ t : Fin j, (MvPolynomial.C 2 * b t) := by
        apply Finset.prod_congr rfl
        intro t ht
        exact hone t
      _ = (∏ _t : Fin j, (MvPolynomial.C 2 : MvPolynomial (Fin n) ℝ)) *
          ∏ t : Fin j, b t := Finset.prod_mul_distrib
      _ = MvPolynomial.C ((2 : ℝ) ^ j) * ∏ t : Fin j, b t := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [MvPolynomial.C_pow]
  have hprod_factor :
      (∏ t : Fin j, putinarPairFactor k (target t)) =
        MvPolynomial.C (putinarPairMu k ^ j) * ∏ t : Fin j, b t := by
    simp only [putinarPairFactor]
    change (∏ t : Fin j, MvPolynomial.C (putinarPairMu k) * b t) = _
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [MvPolynomial.C_pow]
  simp only [putinarAuxiliaryPolynomial, map_add, map_one, map_mul, map_prod,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  rw [hprod_one, hprod_factor]
  have hcoeff : (2 : ℝ)⁻¹ ^ j * 2 ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hcoeffC :
      MvPolynomial.C ((2 : ℝ)⁻¹ ^ j) * MvPolynomial.C ((2 : ℝ) ^ j) =
        (1 : MvPolynomial (Fin n) ℝ) := by
    rw [← MvPolynomial.C_mul, hcoeff]
    simp
  calc
    MvPolynomial.C (putinarPairMu k ^ j) *
        (1 + MvPolynomial.C ((2 : ℝ)⁻¹ ^ j) *
          (MvPolynomial.C ((2 : ℝ) ^ j) * ∏ t : Fin j, b t)) =
      MvPolynomial.C (putinarPairMu k ^ j) +
        MvPolynomial.C (putinarPairMu k ^ j) *
          (MvPolynomial.C ((2 : ℝ)⁻¹ ^ j) *
            MvPolynomial.C ((2 : ℝ) ^ j)) * ∏ t : Fin j, b t := by ring
    _ = MvPolynomial.C (putinarPairMu k ^ j) * ∏ t : Fin j, b t +
        MvPolynomial.C (putinarPairMu k ^ j) := by rw [hcoeffC]; ring

/-- The manuscript's arbitrary finite localized-product certificate.

For `j ≥ 2`, this is `A_J + μ^j ∈ Q` with every complete certificate
term of total degree at most `4jk`.  The proof actually holds for every `j`;
the lower bound is retained in the public statement to match its downstream
use, where empty and singleton products are handled more sharply. -/
theorem putinarLocalizedProduct_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (target : Fin j → Fin n) (_hj : 2 ≤ j) :
    (∏ t : Fin j, putinarPairFactor k (target t)) +
        MvPolynomial.C (putinarPairMu k ^ j) ∈
      BoxQuadraticModule n (4 * j * k) := by
  let multiplier : Fin j → MvPolynomial (Fin n) ℝ := fun t ↦
    MvPolynomial.C 4 *
      (embedUnivariate (target t) (chebyshevT k) *
        putinarPairU k (target t)) ^ 2
  have hmapped :
      MvPolynomial.aeval (putinarLocalizedSubstitution k target)
          (putinarAuxiliaryPolynomial j) ∈
        BoxQuadraticModule n ((2 * k) * (2 * j)) := by
    apply aeval_mem_BoxQuadraticModule_of_generator_sos_mul
      (d := 2 * k) (r := 2 * j) (putinarLocalizedSubstitution k target)
      (putinarLocalizedSubstitution_totalDegree_le k target) target multiplier
    · intro t
      dsimp [multiplier]
      exact IsSOS_nonneg_scale (IsSOS_sq _) 4 (by norm_num)
    · intro t
      exact aeval_generator_putinarLocalizedSubstitution k hk target t
    · exact putinarAuxiliaryPolynomial_mem_BoxQuadraticModule j
  have hmu : 0 ≤ putinarPairMu k ^ j := by
    unfold putinarPairMu delta
    positivity
  have hscaled := BoxQuadraticModule_nonneg_scale (putinarPairMu k ^ j)
    hmu hmapped
  rw [scale_aeval_putinarAuxiliaryPolynomial k hk target] at hscaled
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hscaled

/-- Finite-set form of the localized-product certificate.  This is the form
used by the preordering-to-quadratic-module conversion: for every coordinate
set `J` of size at least two, `A_J + μ^{|J|}` has canonical order
`4 * |J| * k`. -/
theorem putinarLocalizedProduct_finset_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (J : Finset (Fin n)) (hJ : 2 ≤ J.card) :
    (∏ i ∈ J, putinarPairFactor k i) +
        MvPolynomial.C (putinarPairMu k ^ J.card) ∈
      BoxQuadraticModule n (4 * J.card * k) := by
  let e : Fin J.card ≃ {i // i ∈ J} := (J.orderIsoOfFin rfl).toEquiv
  let target : Fin J.card → Fin n := fun t ↦ (e t).1
  have hcert := putinarLocalizedProduct_mem_BoxQuadraticModule k hk target hJ
  have hprod :
      (∏ t : Fin J.card, putinarPairFactor k (target t)) =
        ∏ i ∈ J, putinarPairFactor k i := by
    calc
      (∏ t : Fin J.card, putinarPairFactor k (target t)) =
          ∏ x : {i // i ∈ J}, putinarPairFactor k x.1 := by
        apply Fintype.prod_equiv e
        intro t
        rfl
      _ = ∏ i ∈ J, putinarPairFactor k i := by
        symm
        exact Finset.prod_subtype J (fun _ ↦ Iff.rfl) _
  rw [hprod] at hcert
  exact hcert

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarConversion
section
/-
  Conversion of a root-preserving box-preordering certificate to the box
  quadratic module, retaining the polynomial correction from the manuscript.
-/




open MvPolynomial Finset Polynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n R r : ℕ}

/-! ## Algebraic pieces of the conversion -/

/-- The residual product `S_L = ∏_{i∈L} s_i`. -/
def putinarSplitSetProduct (k : ℕ) (L : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ L, putinarSplitS k i

/-- The localized product `A_L = ∏_{i∈L} a_i`. -/
def putinarFactorSetProduct (k : ℕ) (L : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ L, putinarPairFactor k i

/-- The correction attached to one generator set `I`.  The conditional sum
is exactly the finite sum over `J ⊆ I` with `2 ≤ |J|`. -/
def putinarCorrectionInner (k : ℕ) (I : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ J ∈ I.powerset, if 2 ≤ J.card then
    MvPolynomial.C (putinarPairMu k ^ J.card) *
      putinarSplitSetProduct k (I \ J)
  else 0

/-- Correction weighted by an SOS multiplier `τ`. -/
def putinarCorrectionForMultiplier (k : ℕ) (I : Finset (Fin n))
    (τ : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  τ * putinarCorrectionInner k I

/-- The converted summand indexed by `J ⊆ I`. -/
def putinarConvertedSubsetTerm (k : ℕ) (I J : Finset (Fin n))
    (τ : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  τ * putinarSplitSetProduct k (I \ J) *
    (putinarFactorSetProduct k J +
      if 2 ≤ J.card then MvPolynomial.C (putinarPairMu k ^ J.card) else 0)

/-- Every residual product is SOS. -/
theorem putinarSplitSetProduct_isSOS
    (k : ℕ) (hk : 1 ≤ k) (L : Finset (Fin n)) :
    IsSOS (putinarSplitSetProduct k L) := by
  unfold putinarSplitSetProduct
  apply IsSOS_finset_prod
  intro i hi
  exact putinarSplitS_isSOS k hk i

/-- Degree of a residual product. -/
theorem putinarSplitSetProduct_totalDegree_le
    (k : ℕ) (hk : 1 ≤ k) (L : Finset (Fin n)) :
    (putinarSplitSetProduct k L).totalDegree ≤ 2 * k * L.card := by
  unfold putinarSplitSetProduct
  calc
    (∏ i ∈ L, putinarSplitS k i).totalDegree ≤
        ∑ i ∈ L, (putinarSplitS k i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd L _
    _ ≤ ∑ _i ∈ L, 2 * k := by
      apply Finset.sum_le_sum
      intro i hi
      exact putinarSplitS_totalDegree_le k hk i
    _ = 2 * k * L.card := by simp [Nat.mul_comm]

/-- The inner correction is SOS. -/
theorem putinarCorrectionInner_isSOS
    (k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n)) :
    IsSOS (putinarCorrectionInner k I) := by
  unfold putinarCorrectionInner
  apply IsSOS_sum_finset
  intro J hJ
  by_cases hcard : 2 ≤ J.card
  · simp only [hcard, ↓reduceIte]
    apply IsSOS_nonneg_scale (putinarSplitSetProduct_isSOS k hk (I \ J))
    unfold putinarPairMu delta
    positivity
  · simp only [hcard, ↓reduceIte]
    exact IsSOS_zero

/-- A correction weighted by an SOS multiplier is SOS. -/
theorem putinarCorrectionForMultiplier_isSOS
    (k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n))
    {τ : MvPolynomial (Fin n) ℝ} (hτ : IsSOS τ) :
    IsSOS (putinarCorrectionForMultiplier k I τ) := by
  exact IsSOS_mul hτ (putinarCorrectionInner_isSOS k hk I)

/-- Degree of the inner correction, uniformly over all `I ⊆ Fin n`. -/
theorem putinarCorrectionInner_totalDegree_le
    (k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n)) :
    (putinarCorrectionInner k I).totalDegree ≤ 2 * n * k := by
  unfold putinarCorrectionInner
  apply MvPolynomial.totalDegree_finsetSum_le
  intro J hJ
  have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
  have hdiff : (I \ J).card ≤ n := by
    simpa using Finset.card_le_univ (I \ J)
  by_cases hcard : 2 ≤ J.card
  · simp only [hcard, ↓reduceIte]
    calc
      (MvPolynomial.C (putinarPairMu k ^ J.card) *
          putinarSplitSetProduct k (I \ J)).totalDegree ≤
          (MvPolynomial.C (putinarPairMu k ^ J.card)).totalDegree +
            (putinarSplitSetProduct k (I \ J)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 2 * k * (I \ J).card := by
        exact Nat.add_le_add (by rw [MvPolynomial.totalDegree_C])
          (putinarSplitSetProduct_totalDegree_le k hk (I \ J))
      _ ≤ 2 * n * k := by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.mul_le_mul_left (2 * k) hdiff
  · simp [hcard]

/-- Expanding `g_i = a_i + s_i` over a finite generator set. -/
theorem boxSemialgebraicGeneratorProd_eq_sum_factor_split
    (k : ℕ) (I : Finset (Fin n)) :
    BoxSemialgebraicGeneratorProd I =
      ∑ J ∈ I.powerset,
        putinarFactorSetProduct k J * putinarSplitSetProduct k (I \ J) := by
  unfold BoxSemialgebraicGeneratorProd
  simp_rw [boxGenerator_eq_putinarSplitS_add_factor k, add_comm]
  rw [Finset.prod_add]
  rfl

/-- Polynomial identity underlying the conversion: expansion plus the
retained correction is the sum of the converted subset terms. -/
theorem mul_generatorProd_add_correction_eq_sum_converted
    (k : ℕ) (I : Finset (Fin n)) (τ : MvPolynomial (Fin n) ℝ) :
    τ * BoxSemialgebraicGeneratorProd I +
        putinarCorrectionForMultiplier k I τ =
      ∑ J ∈ I.powerset, putinarConvertedSubsetTerm k I J τ := by
  rw [boxSemialgebraicGeneratorProd_eq_sum_factor_split k I]
  unfold putinarCorrectionForMultiplier putinarCorrectionInner
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J hJ
  unfold putinarConvertedSubsetTerm
  by_cases hcard : 2 ≤ J.card
  · simp only [hcard, ↓reduceIte]
    ring
  · simp only [hcard, ↓reduceIte, add_zero]
    ring


/-- A single localized factor belongs to the canonical quadratic module at
total certificate degree `2k`. -/
theorem putinarPairFactor_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    putinarPairFactor k i ∈ BoxQuadraticModule n (2 * k) := by
  have hdegree := putinarPairFactor_totalDegree_le k hk i
  rw [putinarPairFactor_eq_generator_mul_q_sq k hk i] at hdegree
  have hcert := sos_mul_boxSemialgebraicGenerator_mem_BoxQuadraticModule
    i (putinarPairQ k i ^ 2) (IsSOS_sq _) (by simpa [mul_comm] using hdegree)
  simpa [putinarPairFactor_eq_generator_mul_q_sq k hk i, mul_comm] using hcert

/-- A finite sum of same-order quadratic-module certificates. -/
theorem BoxQuadraticModule_finset_sum
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) {d : ℕ}
    (hf : ∀ i ∈ s, f i ∈ BoxQuadraticModule n d) :
    ∑ i ∈ s, f i ∈ BoxQuadraticModule n d := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero_mem_BoxQuadraticModule n d
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact BoxQuadraticModule_add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- One converted subset term has the uniform canonical total-degree order
`2R + 4nk` when `τ` is SOS of degree at most `2R`. -/
theorem putinarConvertedSubsetTerm_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (I J : Finset (Fin n)) (hJI : J ⊆ I)
    (τ : MvPolynomial (Fin n) ℝ) (hτ : IsSOS τ) (hτdegree : τ.totalDegree ≤ 2 * R) :
    putinarConvertedSubsetTerm k I J τ ∈
      BoxQuadraticModule n (2 * R + 4 * n * k) := by
  let p := τ * putinarSplitSetProduct k (I \ J)
  have hpSOS : IsSOS p :=
    IsSOS_mul hτ (putinarSplitSetProduct_isSOS k hk (I \ J))
  have hpdegree : p.totalDegree ≤ 2 * R + 2 * k * (I \ J).card := by
    dsimp [p]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add hτdegree
        (putinarSplitSetProduct_totalDegree_le k hk (I \ J)))
  have hcards : (I \ J).card + J.card = I.card :=
    Finset.card_sdiff_add_card_eq_card hJI
  have hIcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hdouble : 2 * k * (I \ J).card ≤ 4 * k * (I \ J).card := by
    exact Nat.mul_le_mul_right (I \ J).card
      (Nat.mul_le_mul_right k (by omega))
  have horder :
      4 * J.card * k + (2 * R + 2 * k * (I \ J).card) ≤
        2 * R + 4 * n * k := by
    calc
      4 * J.card * k + (2 * R + 2 * k * (I \ J).card) =
          2 * R + 4 * k * J.card + 2 * k * (I \ J).card := by ring
      _ ≤ 2 * R + 4 * k * J.card + 4 * k * (I \ J).card :=
        Nat.add_le_add_left hdouble (2 * R + 4 * k * J.card)
      _ = 2 * R + 4 * k * ((I \ J).card + J.card) := by ring
      _ = 2 * R + 4 * k * I.card := by rw [hcards]
      _ ≤ 2 * R + 4 * k * n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (4 * k) hIcard) (2 * R)
      _ = 2 * R + 4 * n * k := by ring
  by_cases hlarge : 2 ≤ J.card
  · have hloc := putinarLocalizedProduct_finset_mem_BoxQuadraticModule
      k hk J hlarge
    have hmul := BoxQuadraticModule_sos_mul hpSOS hloc
    have hmono : 4 * J.card * k + p.totalDegree ≤ 2 * R + 4 * n * k :=
      (Nat.add_le_add_left hpdegree (4 * J.card * k)).trans horder
    have hout := BoxQuadraticModule_mono hmono hmul
    simpa [putinarConvertedSubsetTerm, putinarFactorSetProduct, p, hlarge] using hout
  · have hcard : J.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hzero | hone
    · have hJ : J = ∅ := Finset.card_eq_zero.mp hzero
      have hpdegreeTarget : p.totalDegree ≤ 2 * R + 4 * n * k := by
        apply hpdegree.trans
        calc
          2 * R + 2 * k * (I \ J).card ≤
              4 * J.card * k + (2 * R + 2 * k * (I \ J).card) := by omega
          _ ≤ 2 * R + 4 * n * k := horder
      have hfree := isSOS_mem_BoxQuadraticModule hpSOS hpdegreeTarget
      simpa [putinarConvertedSubsetTerm, putinarFactorSetProduct, p, hlarge, hJ] using hfree
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
      have hfactor := putinarPairFactor_mem_BoxQuadraticModule k hk i
      have hmul := BoxQuadraticModule_sos_mul hpSOS hfactor
      have hmono : 2 * k + p.totalDegree ≤ 2 * R + 4 * n * k := by
        calc
          2 * k + p.totalDegree ≤
              2 * k + (2 * R + 2 * k * (I \ {i}).card) :=
            Nat.add_le_add_left hpdegree (2 * k)
          _ ≤ 4 * ({i} : Finset (Fin n)).card * k +
              (2 * R + 2 * k * (I \ {i}).card) := by simp; omega
          _ ≤ 2 * R + 4 * n * k := horder
      have hout := BoxQuadraticModule_mono hmono hmul
      simpa [putinarConvertedSubsetTerm, putinarFactorSetProduct, p, hlarge] using hout


/-! ## One preordering summand -/

/-- Conversion of one preordering summand, retaining its explicit correction. -/
theorem mul_generatorProd_add_correction_mem_BoxQuadraticModule
    (k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n))
    (τ : MvPolynomial (Fin n) ℝ) (hτ : IsSOS τ)
    (hτdegree : τ.totalDegree ≤ 2 * R) :
    τ * BoxSemialgebraicGeneratorProd I +
        putinarCorrectionForMultiplier k I τ ∈
      BoxQuadraticModule n (2 * R + 4 * n * k) := by
  rw [mul_generatorProd_add_correction_eq_sum_converted]
  apply BoxQuadraticModule_finset_sum
  intro J hJ
  exact putinarConvertedSubsetTerm_mem_BoxQuadraticModule k hk I J
    (Finset.mem_powerset.mp hJ) τ hτ hτdegree

/-! ## Root-preserving conversion -/

/-- The SOS multiplier represented by the roots over one generator set. -/
def boxPreorderingRootMultiplier
    {q : MvPolynomial (Fin n) ℝ}
    (w : BoxPreorderingRootWitness q r) (I : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, (w.root I j) ^ 2

/-- The root multiplier is SOS by construction. -/
theorem boxPreorderingRootMultiplier_isSOS
    {q : MvPolynomial (Fin n) ℝ}
    (w : BoxPreorderingRootWitness q r) (I : Finset (Fin n)) :
    IsSOS (boxPreorderingRootMultiplier w I) := by
  exact ⟨w.N I, w.root I, rfl⟩

/-- A uniform bound on root degree gives twice that bound for the multiplier. -/
theorem boxPreorderingRootMultiplier_totalDegree_le
    {q : MvPolynomial (Fin n) ℝ}
    (w : BoxPreorderingRootWitness q r)
    (hroot : ∀ I j, (w.root I j).totalDegree ≤ R)
    (I : Finset (Fin n)) :
    (boxPreorderingRootMultiplier w I).totalDegree ≤ 2 * R := by
  unfold boxPreorderingRootMultiplier
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  exact (MvPolynomial.totalDegree_pow (w.root I j) 2).trans
    (Nat.mul_le_mul_left 2 (hroot I j))

/-- The manuscript correction
E_k = sum_I tau_I sum_(J subset I, 2 <= |J|) mu_k^|J| S_(I minus J). -/
def putinarConversionCorrection
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (w : BoxPreorderingRootWitness q r) :
    MvPolynomial (Fin n) ℝ :=
  ∑ I ∈ Finset.univ.powerset,
    putinarCorrectionForMultiplier k I
      (boxPreorderingRootMultiplier w I)

/-- The retained correction is SOS. -/
theorem putinarConversionCorrection_isSOS
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (hk : 1 ≤ k) (w : BoxPreorderingRootWitness q r) :
    IsSOS (putinarConversionCorrection k w) := by
  unfold putinarConversionCorrection
  apply IsSOS_sum_finset
  intro I hI
  exact putinarCorrectionForMultiplier_isSOS k hk I
    (boxPreorderingRootMultiplier_isSOS w I)

/-- The retained correction has total degree at most 2R + 2nk. -/
theorem putinarConversionCorrection_totalDegree_le
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (hk : 1 ≤ k) (w : BoxPreorderingRootWitness q r)
    (hroot : ∀ I j, (w.root I j).totalDegree ≤ R) :
    (putinarConversionCorrection k w).totalDegree ≤
      2 * R + 2 * n * k := by
  unfold putinarConversionCorrection
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  unfold putinarCorrectionForMultiplier
  calc
    (boxPreorderingRootMultiplier w I *
        putinarCorrectionInner k I).totalDegree ≤
        (boxPreorderingRootMultiplier w I).totalDegree +
          (putinarCorrectionInner k I).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 2 * R + 2 * n * k :=
      Nat.add_le_add
        (boxPreorderingRootMultiplier_totalDegree_le w hroot I)
        (putinarCorrectionInner_totalDegree_le k hk I)

/-- Root-preserving preordering conversion with the polynomial correction
retained. If every stored root has degree at most R, then q + E_k
belongs to the canonical box quadratic module at repository total-degree
order 2R + 4nk. -/
theorem BoxPreorderingRootWitness.add_putinarConversionCorrection_mem
    {q : MvPolynomial (Fin n) ℝ}
    (w : BoxPreorderingRootWitness q r)
    (hroot : ∀ I j, (w.root I j).totalDegree ≤ R)
    (k : ℕ) (hk : 1 ≤ k) :
    q + putinarConversionCorrection k w ∈
      BoxQuadraticModule n (2 * R + 4 * n * k) := by
  simp only [w.decomp]
  unfold putinarConversionCorrection
  rw [← Finset.sum_add_distrib]
  apply BoxQuadraticModule_finset_sum
  intro I hI
  exact mul_generatorProd_add_correction_mem_BoxQuadraticModule k hk I
    (boxPreorderingRootMultiplier w I)
    (boxPreorderingRootMultiplier_isSOS w I)
    (boxPreorderingRootMultiplier_totalDegree_le w hroot I)

/-- Existential form of the conversion proposition. The witness is the
explicit correction above, not an abstract nonnegative-univariate SOS. -/
theorem BoxPreorderingRootWitness.exists_sos_correction_putinar
    {q : MvPolynomial (Fin n) ℝ}
    (w : BoxPreorderingRootWitness q r)
    (hroot : ∀ I j, (w.root I j).totalDegree ≤ R)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : MvPolynomial (Fin n) ℝ,
      IsSOS E ∧
      E.totalDegree ≤ 2 * R + 2 * n * k ∧
      q + E ∈ BoxQuadraticModule n (2 * R + 4 * n * k) := by
  refine ⟨putinarConversionCorrection k w,
    putinarConversionCorrection_isSOS k hk w,
    putinarConversionCorrection_totalDegree_le k hk w hroot, ?_⟩
  exact w.add_putinarConversionCorrection_mem hroot k hk

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarCorrectionBounds
section
/-
  Pointwise bounds for the explicit correction in the preordering-to-Putinar
  conversion.  The weighted generator factors are deliberately retained.
-/


open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n r : ℕ}

/-- On the cube, a product of Chebyshev residual factors lies between zero
and the corresponding product of canonical box generators. -/
theorem eval_putinarSplitSetProduct_nonneg_le
    (k : ℕ) (hk : 1 ≤ k) (L : Finset (Fin n))
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    0 ≤ MvPolynomial.eval x (putinarSplitSetProduct k L) ∧
      MvPolynomial.eval x (putinarSplitSetProduct k L) ≤
        MvPolynomial.eval x (BoxSemialgebraicGeneratorProd L) := by
  simp only [putinarSplitSetProduct, BoxSemialgebraicGeneratorProd,
    map_prod]
  constructor
  · apply Finset.prod_nonneg
    intro i hi
    exact (putinarSplit_bounds_on_hypercube k hk i x hx).2.2.1
  · apply Finset.prod_le_prod
    · intro i hi
      exact (putinarSplit_bounds_on_hypercube k hk i x hx).2.2.1
    · intro i hi
      exact (putinarSplit_bounds_on_hypercube k hk i x hx).2.2.2

/-- The exact weighted expression controlling the conversion correction at a
cube point.  Terms with fewer than two localized coordinates vanish. -/
def putinarConversionCorrectionMajorant
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (w : BoxPreorderingRootWitness q r)
    (x : Fin n → ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.powerset,
    ∑ J ∈ I.powerset, if 2 ≤ J.card then
      putinarPairMu k ^ J.card *
        MvPolynomial.eval x
          (BoxSemialgebraicGeneratorProd (I \ J) *
            boxPreorderingRootMultiplier w I)
    else 0

/-- A single multiplier correction is nonnegative and is bounded by the
same multiplier with every residual product replaced by its canonical
generator product. -/
theorem eval_putinarCorrectionForMultiplier_nonneg_le
    (k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n))
    (τ : MvPolynomial (Fin n) ℝ) (hτ : IsSOS τ)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    0 ≤ MvPolynomial.eval x (putinarCorrectionForMultiplier k I τ) ∧
      MvPolynomial.eval x (putinarCorrectionForMultiplier k I τ) ≤
        ∑ J ∈ I.powerset, if 2 ≤ J.card then
          putinarPairMu k ^ J.card *
            MvPolynomial.eval x
              (BoxSemialgebraicGeneratorProd (I \ J) * τ)
        else 0 := by
  have hτeval : 0 ≤ MvPolynomial.eval x τ :=
    IsSOS_nonneg _ hτ x (Set.mem_univ x)
  have hmu : 0 ≤ putinarPairMu k := by
    unfold putinarPairMu delta
    positivity
  unfold putinarCorrectionForMultiplier putinarCorrectionInner
  rw [map_mul, map_sum]
  constructor
  · apply mul_nonneg hτeval
    apply Finset.sum_nonneg
    intro J hJ
    by_cases hcard : 2 ≤ J.card
    · simp only [hcard, if_pos, map_mul, MvPolynomial.eval_C]
      exact mul_nonneg (pow_nonneg hmu _)
        (eval_putinarSplitSetProduct_nonneg_le k hk (I \ J) x hx).1
    · simp [hcard]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J hJ
    by_cases hcard : 2 ≤ J.card
    · simp only [hcard, if_pos, map_mul, MvPolynomial.eval_C]
      have hs := eval_putinarSplitSetProduct_nonneg_le
        k hk (I \ J) x hx
      calc
        MvPolynomial.eval x τ *
            (putinarPairMu k ^ J.card *
              MvPolynomial.eval x (putinarSplitSetProduct k (I \ J))) =
            putinarPairMu k ^ J.card *
              (MvPolynomial.eval x (putinarSplitSetProduct k (I \ J)) *
                MvPolynomial.eval x τ) := by ring
        _ ≤ putinarPairMu k ^ J.card *
              (MvPolynomial.eval x (BoxSemialgebraicGeneratorProd (I \ J)) *
                MvPolynomial.eval x τ) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs.2 hτeval) (pow_nonneg hmu _)
    · simp [hcard]

/-- The full conversion correction is nonnegative on the cube and bounded by
the explicit weighted multiplier majorant. -/
theorem eval_putinarConversionCorrection_nonneg_le_majorant
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (hk : 1 ≤ k) (w : BoxPreorderingRootWitness q r)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    0 ≤ MvPolynomial.eval x (putinarConversionCorrection k w) ∧
      MvPolynomial.eval x (putinarConversionCorrection k w) ≤
        putinarConversionCorrectionMajorant k w x := by
  unfold putinarConversionCorrection putinarConversionCorrectionMajorant
  simp only [map_sum]
  constructor
  · apply Finset.sum_nonneg
    intro I hI
    exact (eval_putinarCorrectionForMultiplier_nonneg_le k hk I
      (boxPreorderingRootMultiplier w I)
      (boxPreorderingRootMultiplier_isSOS w I) x hx).1
  · apply Finset.sum_le_sum
    intro I hI
    exact (eval_putinarCorrectionForMultiplier_nonneg_le k hk I
      (boxPreorderingRootMultiplier w I)
      (boxPreorderingRootMultiplier_isSOS w I) x hx).2

/-- A supplied bound for every weighted multiplier term immediately bounds
the whole correction, without losing or altering its `mu^|J|` weights. -/
theorem eval_putinarConversionCorrection_le_of_weighted
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (hk : 1 ≤ k) (w : BoxPreorderingRootWitness q r)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n)
    (B : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hweighted : ∀ I ∈ Finset.univ.powerset, ∀ J ∈ I.powerset,
      2 ≤ J.card →
      MvPolynomial.eval x
          (BoxSemialgebraicGeneratorProd (I \ J) *
            boxPreorderingRootMultiplier w I) ≤ B I J) :
    MvPolynomial.eval x (putinarConversionCorrection k w) ≤
      ∑ I ∈ Finset.univ.powerset,
        ∑ J ∈ I.powerset, if 2 ≤ J.card then
          putinarPairMu k ^ J.card * B I J
        else 0 := by
  apply (eval_putinarConversionCorrection_nonneg_le_majorant
    k hk w x hx).2.trans
  unfold putinarConversionCorrectionMajorant
  apply Finset.sum_le_sum
  intro I hI
  apply Finset.sum_le_sum
  intro J hJ
  by_cases hcard : 2 ≤ J.card
  · simp only [hcard, if_pos]
    exact mul_le_mul_of_nonneg_left (hweighted I hI J hJ hcard)
      (pow_nonneg (by unfold putinarPairMu delta; positivity) _)
  · simp [hcard]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarCorrectionRate
section
/-
  Finite-dimensional aggregation and quartic decay for the explicit
  preordering-to-Putinar correction.
-/




open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n r R : ℕ}

/-! ## Counting nested subsets -/

/-- Exact aggregation of a function of `|J|` over pairs `J ⊆ I ⊆ Fin n`.
The factor `2^(n-j)` counts the possible supersets `I` of a fixed `J`. -/
theorem sum_powerset_sum_powerset_apply_card
    (f : ℕ → ℝ) :
    (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∑ J ∈ I.powerset, f J.card) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) * f j := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have hUcard : U.card = n := by simp [U]
  calc
    (∑ I ∈ U.powerset, ∑ J ∈ I.powerset, f J.card) =
        ∑ I ∈ U.powerset, ∑ J ∈ U.powerset,
          if J ⊆ I then f J.card else 0 := by
      apply Finset.sum_congr rfl
      intro I hI
      have hIU : I ⊆ U := Finset.mem_powerset.mp hI
      have hpowerset : I.powerset = U.powerset.filter fun J ↦ J ⊆ I := by
        ext J
        simp only [Finset.mem_powerset, Finset.mem_filter]
        constructor
        · intro hJI
          exact ⟨hJI.trans hIU, hJI⟩
        · exact fun h ↦ h.2
      rw [hpowerset, Finset.sum_filter]
    _ = ∑ J ∈ U.powerset, ∑ I ∈ U.powerset,
          if J ⊆ I then f J.card else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ J ∈ U.powerset,
          (2 : ℝ) ^ (n - J.card) * f J.card := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hJU : J ⊆ U := Finset.mem_powerset.mp hJ
      rw [← Finset.sum_filter]
      rw [← Finset.Icc_eq_filter_powerset J U]
      rw [Finset.sum_const, Finset.card_Icc_finset hJU, nsmul_eq_mul]
      rw [hUcard]
      norm_cast
    _ = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) * f j := by
      have hgroup := Finset.sum_powerset_apply_card
        (fun j ↦ (2 : ℝ) ^ (n - j) * f j) (x := U)
      rw [hUcard] at hgroup
      simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using hgroup

/-! ## The finite-dimensional aggregation factor -/

/-- The exact dimension-dependent factor left after applying a weighted
bound of the form `H * M^(2j-4)` to every term with `j = |J|`. -/
def putinarCorrectionScaleFactor (n k : ℕ) (M : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) *
      (if 2 ≤ j then putinarPairMu k ^ j * M ^ (2 * j - 4) else 0)

/-- The aggregation factor is nonnegative at a nonnegative scale. -/
theorem putinarCorrectionScaleFactor_nonneg
    (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ putinarCorrectionScaleFactor n k M := by
  unfold putinarCorrectionScaleFactor
  apply Finset.sum_nonneg
  intro j hj
  by_cases htwo : 2 ≤ j
  · simp only [htwo, if_pos]
    have hmu : 0 ≤ putinarPairMu k := by
      unfold putinarPairMu delta
      positivity
    positivity
  · simp [htwo]

/-- Pointwise aggregation of all weighted correction terms.  The hypothesis
retains the full generator product and the complete SOS multiplier. -/
theorem eval_putinarConversionCorrection_nonneg_le_scaleFactor
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (hk : 1 ≤ k) (w : BoxPreorderingRootWitness q r)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) (H M : ℝ)
    (hweighted : ∀ I ∈ Finset.univ.powerset, ∀ J ∈ I.powerset,
      2 ≤ J.card →
      MvPolynomial.eval x
          (BoxSemialgebraicGeneratorProd (I \ J) *
            boxPreorderingRootMultiplier w I) ≤
        H * M ^ (2 * J.card - 4)) :
    0 ≤ MvPolynomial.eval x (putinarConversionCorrection k w) ∧
      MvPolynomial.eval x (putinarConversionCorrection k w) ≤
        H * putinarCorrectionScaleFactor n k M := by
  constructor
  · exact (eval_putinarConversionCorrection_nonneg_le_majorant
      k hk w x hx).1
  · have hupper := eval_putinarConversionCorrection_le_of_weighted
      k hk w x hx (fun _ J ↦ H * M ^ (2 * J.card - 4)) hweighted
    apply hupper.trans_eq
    rw [sum_powerset_sum_powerset_apply_card
      (n := n) (fun j ↦ if 2 ≤ j then
        putinarPairMu k ^ j * (H * M ^ (2 * j - 4)) else 0)]
    unfold putinarCorrectionScaleFactor
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases htwo : 2 ≤ j
    · simp only [htwo, if_pos]
      ring
    · simp [htwo]

/-! ## Quartic specialization -/

/-- The dimension-only coefficient after the scale is specialized to
`M = B k`. -/
def putinarCorrectionRateConstant (n : ℕ) (B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) *
      (if 2 ≤ j then B ^ (2 * j - 4) else 0)

/-- The dimension-only rate coefficient is nonnegative for a nonnegative
scale constant. -/
theorem putinarCorrectionRateConstant_nonneg
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ putinarCorrectionRateConstant n B := by
  unfold putinarCorrectionRateConstant
  apply Finset.sum_nonneg
  intro j hj
  by_cases htwo : 2 ≤ j
  · simp only [htwo, if_pos]
    positivity
  · simp [htwo]

/-- Each retained `μ^j` weight cancels all but four powers of `k` from a
weighted estimate at scale `B k`. -/
theorem putinarPairMu_pow_mul_scaled_pow
    (k j : ℕ) (hk : 1 ≤ k) (B : ℝ) (hj : 2 ≤ j) :
    putinarPairMu k ^ j * (B * (k : ℝ)) ^ (2 * j - 4) =
      B ^ (2 * j - 4) / (k : ℝ) ^ 4 := by
  have hk0 : (k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hexp : 2 * j = (2 * j - 4) + 4 := by omega
  unfold putinarPairMu delta
  rw [div_pow, one_pow, mul_pow, ← pow_mul]
  rw [hexp, pow_add]
  field_simp [hk0]
  have hcancel : 2 * j - 4 + 4 - 4 = 2 * j - 4 := by omega
  rw [hcancel]
  ring

/-- At scale `M = B k`, the exact finite-dimensional aggregation factor is
the dimension-only coefficient divided by `k⁴`. -/
theorem putinarCorrectionScaleFactor_scaled_eq
    (n k : ℕ) (hk : 1 ≤ k) (B : ℝ) :
    putinarCorrectionScaleFactor n k (B * (k : ℝ)) =
      putinarCorrectionRateConstant n B / (k : ℝ) ^ 4 := by
  unfold putinarCorrectionScaleFactor putinarCorrectionRateConstant
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases htwo : 2 ≤ j
  · simp only [htwo, if_pos]
    rw [putinarPairMu_pow_mul_scaled_pow k j hk B htwo]
    ring
  · simp [htwo]

/-- Explicit quartic pointwise rate for the retained correction.  The only
analytic input is the supplied bound on each complete weighted multiplier
term; no estimate on the number or the unweighted size of roots is used. -/
theorem eval_putinarConversionCorrection_nonneg_le_quartic
    {q : MvPolynomial (Fin n) ℝ}
    (k : ℕ) (hk : 1 ≤ k) (w : BoxPreorderingRootWitness q r)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) (H B : ℝ)
    (hweighted : ∀ I ∈ Finset.univ.powerset, ∀ J ∈ I.powerset,
      2 ≤ J.card →
      MvPolynomial.eval x
          (BoxSemialgebraicGeneratorProd (I \ J) *
            boxPreorderingRootMultiplier w I) ≤
        H * (B * (k : ℝ)) ^ (2 * J.card - 4)) :
    0 ≤ MvPolynomial.eval x (putinarConversionCorrection k w) ∧
      MvPolynomial.eval x (putinarConversionCorrection k w) ≤
        putinarCorrectionRateConstant n B * H / (k : ℝ) ^ 4 := by
  have haggregate := eval_putinarConversionCorrection_nonneg_le_scaleFactor
    k hk w x hx H (B * (k : ℝ)) hweighted
  refine ⟨haggregate.1, haggregate.2.trans_eq ?_⟩
  rw [putinarCorrectionScaleFactor_scaled_eq n k hk B]
  ring

/-- Certificate-compatible package: the same explicit correction is SOS,
has the established total-degree bound, performs the canonical Putinar
conversion, and satisfies the quartic pointwise estimate. -/
theorem BoxPreorderingRootWitness.putinarCorrection_quarticRate
    {q : MvPolynomial (Fin n) ℝ}
    (w : BoxPreorderingRootWitness q r)
    (hroot : ∀ I j, (w.root I j).totalDegree ≤ R)
    (k : ℕ) (hk : 1 ≤ k)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) (H B : ℝ)
    (hweighted : ∀ I ∈ Finset.univ.powerset, ∀ J ∈ I.powerset,
      2 ≤ J.card →
      MvPolynomial.eval x
          (BoxSemialgebraicGeneratorProd (I \ J) *
            boxPreorderingRootMultiplier w I) ≤
        H * (B * (k : ℝ)) ^ (2 * J.card - 4)) :
    IsSOS (putinarConversionCorrection k w) ∧
      (putinarConversionCorrection k w).totalDegree ≤ 2 * R + 2 * n * k ∧
      q + putinarConversionCorrection k w ∈
        BoxQuadraticModule n (2 * R + 4 * n * k) ∧
      0 ≤ MvPolynomial.eval x (putinarConversionCorrection k w) ∧
      MvPolynomial.eval x (putinarConversionCorrection k w) ≤
        putinarCorrectionRateConstant n B * H / (k : ℝ) ^ 4 := by
  refine ⟨putinarConversionCorrection_isSOS k hk w,
    putinarConversionCorrection_totalDegree_le k hk w hroot,
    w.add_putinarConversionCorrection_mem hroot k hk, ?_⟩
  exact eval_putinarConversionCorrection_nonneg_le_quartic
    k hk w x hx H B hweighted

end QuarticConvergence
end OptimalConvergenceRates

end
end

