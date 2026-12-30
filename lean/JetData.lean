import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Real.Basic
noncomputable section
open Polynomial
namespace P13.Jet
structure Data {ι : Type*} (h : ι → ℝ[X]) (f T : ℝ[X]) (b K : ℝ) : Prop where
  hb : 0 < b
  hb1 : b ≤ 1
  hK : 1 ≤ K
  h0 : ∀ i, 0 ≤ (h i).coeff 0
  h1 : ∀ i, (h i).coeff 0 = 0 → 0 ≤ (h i).coeff 1
  pos : ∀ i s, 0 ≤ s → s ≤ b → 0 ≤ (h i).eval s
  inact : ∀ i, 0 < (h i).coeff 0 → ∀ s, 0 ≤ s → s ≤ b → 1 ≤ K * (h i).eval s
  act : ∀ i, (h i).coeff 0 = 0 → 0 < (h i).coeff 1 → ∀ s, 0 ≤ s → s ≤ b → s ≤ K * (h i).eval s
  fb : ∀ s, 0 ≤ s → s ≤ b → |f.eval s| ≤ K * s^2
  tb : ∀ s, 0 ≤ s → s ≤ b → |T.eval s| ≤ K * s
  f0 : f.coeff 0 = 0
  f1 : f.coeff 1 = 0
  t0 : T.coeff 0 = 0
  t1 : |T.coeff 1| ≤ K
  t2 : |T.coeff 2| ≤ K
  hm : ∀ i j, j ≤ 2 → |(h i).coeff j| ≤ K
  h1b : ∀ i, (h i).coeff 0 = 0 → 0 < (h i).coeff 1 → 1 ≤ K * (h i).coeff 1
end P13.Jet
