import CubeBridgeRecipe
import OptimalConvergenceRates.QuarticConvergence.PutinarCube.PutinarGeneralRate

/-! Direct adapter for Theorem 2.10 of Blomenhofer et al., arXiv:2610.24638.
The imported endpoint states a uniform estimate on the cube [-1,1]^n.
The source bound uses total degree on each entire weighted sum of squares. -/
noncomputable section
namespace HD
open MvPolynomial OptimalConvergenceRates
theorem cubeRate {n : ℕ} (hn : 0 < n) : CubeRate n := by
  obtain ⟨A,c,_,_,bound⟩ :=
    OptimalConvergenceRates.QuarticConvergence.putinarExplicitRate_certificate hn
  apply cubeRateOfQuartic
  intro p hp
  have hcube : IsNonnegOn p (Hypercube n) := by
    intro v hv
    exact hp v (fun i => hv i (Set.mem_univ i))
  refine ⟨A * ((max p.totalDegree 1 : ℕ) : ℝ)^6 * polySupNorm p,
          c * max p.totalDegree 1, ?_⟩
  intro r hr
  exact bound p p.totalDegree r le_rfl hcube hr

#print axioms cubeRate
end HD
