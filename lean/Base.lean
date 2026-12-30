import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Truncated quadratic module for the quarter disk, in a proof-tree presentation.
The index bounds the degree of each individual generator times its square.
A positive scalar just rescales the square. -/
noncomputable section
namespace P13
open MvPolynomial
abbrev R := MvPolynomial (Fin 2) ℝ
def x : R := X 0
def y : R := X 1
def ball : R := 1-x^2-y^2
def obj (e : ℝ) : R := x*y + x^3 + y^3 + C e * (x+y)
inductive QM : ℕ → R → Prop where
  | one : QM 0 1
  | x : QM 1 P13.x
  | y : QM 1 P13.y
  | ball : QM 2 P13.ball
  | add {m n : ℕ} {p q : R} (hp : QM m p) (hq : QM n q) : QM (max m n) (p+q)
  | scale {n : ℕ} {p : R} (c : ℝ) (hc : 0 ≤ c) (h : QM n p) : QM n (C c * p)
  | mulSq {m : ℕ} {p : R} (h : QM m p) (q : R) : QM (m + 2*q.totalDegree) (p*q^2)
  | mono {m n : ℕ} {p : R} (h : QM m p) (le : m ≤ n) : QM n p
end P13
