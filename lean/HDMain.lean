import HDDichotomy
import HDGeneralTransfer
import HDObstruction
import HDExample
import HDHigher
import CubeSource

/-! Public entry points. The external analytic input is proved by the
vendored cube development and is not a premise of any theorem below. -/
noncomputable section
namespace HD
open MvPolynomial
variable {ι τ : Type} [Fintype τ] {n : ℕ}
variable {h : τ → Poly ι} {g : Fin n → Poly ι} {E : Fin n → Fin n → Prop}
  {o : ι → ℝ} {V : Fin n → ι → ℝ} {A : Mat (Fin n)}

/-- Theorem 1. See HD.Dichotomy for the grouped, fully quantified minimum.
The case with no active constraints is immediate. -/
theorem cornerDichotomy (s : Corner h g E o V) (hs : Symm A) (cop : Copositive A) :
    Dichotomy h g E A := by
  by_cases hn : 0 < n
  · exact dichotomy_of_cube (cubeRate hn) s hs cop
  have z : n = 0 := by omega
  subst n
  have mem : InCone E A := by
    refine ⟨A,hs,fun v => ?_,fun _ _ => by simp,fun _ _ _ => by simp⟩
    simp [form]
  obtain ⟨d,hd⟩ := fixed_uniform s mem
  exact ⟨(exists_congr (fun _ => grouped_iff s.one)).trans (fixed_iff s hs),
    Or.inl ⟨mem,d,fun e δ he hδ => (grouped_iff s.one).mpr (hd e δ he hδ)⟩⟩

theorem higherOrder (hn : 0 < n) (s : Corner h g E o V) (hs : Symm A)
    (cop : Copositive A) (bad : ¬ InCone E A)
    (r : Poly ι) (hr : InMod (Set.range h) r) (hz : VanishesThroughTwo o V r) :
    HigherRate h g A r :=
  higher_of_cube (cubeRate hn) s hs cop bad r hr hz

/-- For all sufficiently large d, two degree-dependent regimes for the
minimum extra constant. The second case is attained with constant zero. -/
theorem relaxationWindow (hn : 0 < n) (s : Corner h g E o V) (hs : Symm A)
    (cop : Copositive A) (bad : ¬ InCone E A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 1 ≤ d ∧
      (∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → (d:ℝ)^2*e ≤ c → Grouped h d (target g A e δ) →
        c^2 < (d:ℝ)^4*δ) ∧
      (∀ e : ℝ, 0 ≤ e → Grouped h d (target g A e (C^2/(d:ℝ)^4))) ∧
      (∀ e : ℝ, C ≤ (d:ℝ)^2*e → Grouped h d (target g A e 0)) :=
  phase (cubeRate hn) s hs cop bad

/-- All square-free products of simplex inequalities, including the slack. -/
theorem hornRate : ExactOrder (Set.range (simplexFamily 5)) X horn :=
  horn_exact (cubeRate (by decide))

theorem hornCubic : HigherRate (simplexFamily 5) X horn ((total X)^3) :=
  cubic_of_cube (cubeRate (by decide)) (simplex_corner 5) horn_symm horn_cop horn_out

#print axioms OptimalConvergenceRates.QuarticConvergence.putinarExplicitRate_certificate
#print axioms cubeRate
#print axioms cornerDichotomy
#print axioms generalObstruction
#print axioms idealTransfer
#print axioms idealTransferRate
#print axioms grouped_iff
#print axioms bounded_iff_ball
#print axioms higherOrder
#print axioms relaxationWindow
#print axioms horn_no_certificate
#print axioms hornRate
#print axioms hornCubic
end HD
