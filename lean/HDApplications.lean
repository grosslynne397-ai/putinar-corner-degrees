import HDMain
import HDPolynomial
import HDProducts

/-! Theorems for the exact product family and for arbitrary polynomials
nonnegative on a simplex. No estimate on the cube is taken as an input. -/
namespace HD
open MvPolynomial
variable {ι τ : Type} [Fintype τ] {n : ℕ}
variable {h : τ → Poly ι} {g : Fin n → Poly ι} {E : Fin n → Fin n → Prop}
  {o : ι → ℝ} {V : Fin n → ι → ℝ} {A : Mat (Fin n)}

/-- Selected products of active constraints, arbitrary positive
auxiliaries, and the conventional Archimedean ball certificate. -/
theorem productDichotomy [Fintype ι] (b : τ → Poly ι) (Δ : Finset (Finset (Fin n)))
    (chart : Chart o V g) (aux : ∀ j, 0 < eval o (b j))
    (ball : ∃ N : ℝ, InMod (Set.range (productFamily g b Δ)) (C N - ∑ i : ι,(X i)^2))
    (hs : Symm A) (ha : Copositive A) :
    Dichotomy (productFamily g b Δ) g (productEdges Δ) A :=
  cornerDichotomy (products_corner Δ chart aux ball) hs ha

/-- Nonhomogeneous objectives are allowed. The quadratic part alone need
not agree with the full polynomial away from the selected corner. -/
theorem simplexPolynomial (hn : 0<n) (s : Corner h g E o V)
    (ht : InMod (Set.range h) (1-total g))
    (hs : Symm A) (bad : ¬ InCone E A) (p : Poly (Fin n))
    (hp : ∀ v : Fin n → ℝ, (∀ i,0 ≤ v i) → (∑ i,v i) ≤ 1 → 0 ≤ eval v p)
    (h0 : eval 0 p = 0) (hlin : ∀ v, (path 0 spike v p).coeff 1 = 0)
    (hquad : ∀ v, (path 0 spike v p).coeff 2 = form A v) :
    PolynomialRate h g p :=
  polynomial_of_cube hn (cubeRate (Nat.succ_pos _)) s ht hs bad p hp h0 hlin hquad

#print axioms productDichotomy
#print axioms simplexPolynomial
end HD
