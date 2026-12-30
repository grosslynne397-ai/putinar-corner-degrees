import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A degree-filtered quadratic module on any set of real polynomial constraints. -/
noncomputable section
namespace HD
open MvPolynomial
abbrev Poly (ι : Type) := MvPolynomial ι ℝ
variable {ι : Type}
inductive Cert (G : Set (Poly ι)) : ℕ → Poly ι → Prop where
  | one : Cert G 0 1
  | gen (p : Poly ι) (hp : p ∈ G) : Cert G p.totalDegree p
  | add {m n : ℕ} {p q : Poly ι} (hp : Cert G m p) (hq : Cert G n q) : Cert G (max m n) (p+q)
  | scale {n : ℕ} {p : Poly ι} (c : ℝ) (hc : 0 ≤ c) (h : Cert G n p) : Cert G n (C c * p)
  | mulSq {m : ℕ} {p : Poly ι} (h : Cert G m p) (q : Poly ι) :
      Cert G (m + 2*q.totalDegree) (p*q^2)
  | mono {m n : ℕ} {p : Poly ι} (h : Cert G m p) (le : m ≤ n) : Cert G n p

def InMod (G : Set (Poly ι)) (p : Poly ι) : Prop := ∃ n, Cert G n p
def Bounded (G : Set (Poly ι)) : Prop :=
  ∀ p : Poly ι, ∃ B : ℝ, 0 < B ∧ InMod G (C B - p)
end HD
