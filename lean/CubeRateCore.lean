import HDBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Statement of the uniform-dimensional cube input

CubeCert uses the grouped degree convention of the box quadratic module.
CubeRate is a proposition, not an assumption built into any definition of
multivariate certificates.
-/

noncomputable section
namespace HD
open MvPolynomial

def CubeSOS {n : ℕ} (p : Poly (Fin n)) : Prop :=
  ∃ (m : ℕ) (q : Fin m → Poly (Fin n)), p = ∑ i : Fin m, (q i)^2

def CubeCert (n d : ℕ) (p : Poly (Fin n)) : Prop :=
  ∃ (σ₀ : Poly (Fin n)) (σ : Fin n → Poly (Fin n)),
    CubeSOS σ₀ ∧ (∀ i, CubeSOS (σ i)) ∧ σ₀.totalDegree ≤ d ∧
    (∀ i, (σ i * (1-(X i)^2)).totalDegree ≤ d) ∧
    p = σ₀ + ∑ i : Fin n, σ i * (1-(X i)^2)

def CubeRate (n : ℕ) : Prop :=
  ∀ p : Poly (Fin n),
    (∀ v : Fin n → ℝ, (∀ i, -1 ≤ v i ∧ v i ≤ 1) → 0 ≤ MvPolynomial.eval v p) →
      ∃ L : ℕ, ∀ N : ℕ, 1 ≤ N → CubeCert n (L*N) (p + C (1/(N:ℝ)^4))

end HD

