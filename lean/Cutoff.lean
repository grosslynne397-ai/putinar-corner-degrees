import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic cutoff certificates on the unit interval

The recursive cutoff and the remainder in the transfer identity are
certified in a degree-filtered preordering. The proof only uses polynomial
ring identities, and does not require a factorization theorem for positive
univariate polynomials.
-/

noncomputable section
namespace P13.Cutoff
open Polynomial

/-- An interval preordering with a bound on every intermediate degree. -/
inductive UnitCert : ℕ → ℝ[X] → Prop where
  | one : UnitCert 0 1
  | left : UnitCert 1 X
  | right : UnitCert 1 (1-X)
  | sq (p : ℝ[X]) : UnitCert (2*p.natDegree) (p^2)
  | scale {m : ℕ} {p : ℝ[X]} (r : ℝ) (hr : 0 ≤ r) (h : UnitCert m p) :
      UnitCert m (C r*p)
  | add {m n : ℕ} {p q : ℝ[X]} (h : UnitCert m p) (g : UnitCert n q) :
      UnitCert (max m n) (p+q)
  | mul {m n : ℕ} {p q : ℝ[X]} (h : UnitCert m p) (g : UnitCert n q) :
      UnitCert (m+n) (p*q)
  | mono {m n : ℕ} {p : ℝ[X]} (h : UnitCert m p) (le : m ≤ n) : UnitCert n p

theorem UnitCert.deg {m : ℕ} {p : ℝ[X]} (h : UnitCert m p) :
    p.natDegree ≤ m := by
  induction h with
  | one => simp
  | left => simp
  | right => exact (natDegree_sub_le _ _).trans (by simp)
  | sq => exact natDegree_pow_le
  | scale _ _ _ ih => exact (natDegree_C_mul_le _ _).trans ih
  | add _ _ ih ig => exact (natDegree_add_le _ _).trans (max_le_max ih ig)
  | mul _ _ ih ig => exact natDegree_mul_le.trans (Nat.add_le_add ih ig)
  | mono _ le ih => exact ih.trans le

theorem UnitCert.nonneg {m : ℕ} {p : ℝ[X]} (h : UnitCert m p)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ p.eval t := by
  induction h with
  | one => simp
  | left => simpa using ht
  | right => simpa using hu
  | sq => rw [eval_pow]; exact sq_nonneg _
  | scale r hr _ ih => rw [eval_mul, eval_C]; exact mul_nonneg hr ih
  | add _ _ ih ig => rw [eval_add]; exact add_nonneg ih ig
  | mul _ _ ih ig => rw [eval_mul]; exact mul_nonneg ih ig
  | mono _ _ ih => exact ih

/-- For N = 2^k this recursion gives (1-T_N(1-2X))/(2N²X). -/
def F : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => F k * (1-C ((2:ℝ)^(2*k))*X*F k)

def tail (k : ℕ) (a c e : ℝ) : ℝ[X] :=
  C e*X - C (a^2)*(1-F k^2)^2 - C c*(2*F k^2+F k^4)*(C a*X+C (1/(4*a))*X^3)

private theorem uZero : UnitCert 0 0 := by
  simpa using UnitCert.scale 0 le_rfl UnitCert.one

private theorem uConst (a : ℝ) (ha : 0 ≤ a) : UnitCert 0 (C a) := by
  simpa using UnitCert.scale a ha UnitCert.one

private theorem uTwo : UnitCert 0 2 := by
  simpa only [map_ofNat] using uConst 2 (by norm_num)

private theorem uThree : UnitCert 0 3 := by
  simpa only [map_ofNat] using uConst 3 (by norm_num)

private theorem uSquare {m : ℕ} {p : ℝ[X]} (h : UnitCert m p) :
    UnitCert (2*m) (p^2) :=
  (UnitCert.sq p).mono (Nat.mul_le_mul_left _ h.deg)

private theorem uOneSubSq {m : ℕ} {p : ℝ[X]} (h : UnitCert m p) (g : UnitCert m (1-p)) :
    UnitCert (2*m) (1-p^2) := by
  rw [show 1 - p^2 = (1-p)*(1+p) by ring]
  exact (g.mul (UnitCert.one.add h)).mono (by omega)

/-- At step N we keep the three certificates F, 1-F, 1-N²XF, and a last
certificate controlling the rate at which F falls away from the endpoint. -/
private structure Inv (N : ℕ) (m : ℝ) (p : ℝ[X]) : Prop where
  hn : 1 ≤ N
  hm : 0 < m
  positive : UnitCert (N-1) p
  small : UnitCert (N-1) (1-p)
  endpoint : UnitCert N (1-C m*X*p)
  near : UnitCert N (C m*X - (1-p))

private theorem start : Inv 1 1 1 := by
  refine ⟨le_rfl,zero_lt_one,UnitCert.one,?_,?_,?_⟩
  · simpa using uZero
  · simpa using UnitCert.right
  · simpa using UnitCert.left

private theorem double {N : ℕ} {m : ℝ} {p : ℝ[X]} (h : Inv N m p) :
    Inv (2*N) (4*m) (p*(1-C m*X*p)) := by
  have hn := h.hn
  have hu := UnitCert.scale m h.hm.le UnitCert.left
  have hs : UnitCert N (C m*X*p) :=
    (hu.mul h.positive).mono (by omega)
  refine ⟨by omega,by have := h.hm; positivity,?_,?_,?_,?_⟩
  · exact (h.positive.mul h.endpoint).mono (by omega)
  · rw [show 1 - p*(1-C m*X*p) = (1-p) + p*(C m*X*p) by ring]
    exact (h.small.add (h.positive.mul hs)).mono (by omega)
  · have deg : (1-2*(C m*X*p)).natDegree ≤ N := by
      have d := (uTwo.mul hs).deg
      exact (natDegree_sub_le _ _).trans (by simp only [natDegree_one]; omega)
    rw [map_mul,map_ofNat]
    rw [show 1 - 4*C m*X*(p*(1-C m*X*p)) = (1-2*(C m*X*p))^2 by ring]
    exact (UnitCert.sq _).mono (Nat.mul_le_mul_left _ deg)
  · have g := uOneSubSq h.positive h.small
    rw [map_mul,map_ofNat]
    rw [show 4*C m*X - (1-p*(1-C m*X*p)) =
      (C m*X - (1-p)) + 2*(C m*X) + (C m*X)*(1-p^2) by ring]
    exact ((h.near.add (uTwo.mul hu)).add (hu.mul g)).mono (by omega)

private theorem iter (k : ℕ) : Inv (2^k) ((2:ℝ)^(2*k)) (F k) := by
  induction k with
  | zero => simpa [F] using start
  | succ k ih =>
    rw [F,show (2:ℕ)^(k+1)=2*2^k by rw [pow_succ, Nat.mul_comm], Nat.mul_succ, Nat.add_comm (2*k) 2,
        pow_add (2:ℝ) 2, show (2:ℝ)^2 = 4 by norm_num]
    exact double ih

theorem F_deg (k : ℕ) : (F k).natDegree + 1 ≤ 2^k := by
  have h := iter k
  have hn := h.hn
  have hd := h.positive.deg
  omega

theorem F_bounds (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ (F k).eval t ∧ (F k).eval t ≤ 1 ∧
    (2:ℝ)^(2*k)*t*(F k).eval t ≤ 1 ∧ 1-(F k).eval t ≤ (2:ℝ)^(2*k)*t := by
  have h := iter k
  refine ⟨h.positive.nonneg t ht hu,?_,?_,?_⟩
  · simpa using h.small.nonneg t ht hu
  · simpa using h.endpoint.nonneg t ht hu
  · simpa using h.near.nonneg t ht hu

theorem tail_deg (k : ℕ) (a c e : ℝ) :
    (tail k a c e).natDegree ≤ 4*2^k := by
  have h := F_deg k
  have h1 : (C e * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (1-F k^2).natDegree ≤ 2*(F k).natDegree :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_pow_le)
  have h3 := (natDegree_C_mul_le (a^2) _).trans (natDegree_pow_le_of_le 2 h2)
  have h4 := (uTwo.mul (uSquare (iter k).positive)).deg
  have h5 : (2*F k^2+F k^4).natDegree ≤ 4*(2^k-1) := by
    apply (natDegree_add_le _ _).trans
    have h6 := (natDegree_pow_le (p := F k) (n := 4))
    omega
  have h7 : (C a*X+C (1/(4*a))*X^3).natDegree ≤ 3 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have h8 := natDegree_mul_le_of_le ((natDegree_C_mul_le c _).trans h5) h7
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le (by omega) (by omega))) (by omega))

private lemma liftCut {N : ℕ} {m a : ℝ} {p : ℝ[X]} (h : Inv N m p)
    (ha : 0 < a) (hm : a*m = 1) :
    UnitCert (4*N) (C (4*a)*X - C (a^2)*(1-p^2)^2) := by
  have hn := h.hn
  have t := UnitCert.scale (2*a) (by positivity) UnitCert.left
  have d := (uTwo.mul h.near).add (uSquare h.small)
  have v := (uSquare h.positive).mul (uOneSubSq h.positive h.small)
  have q := t.add (UnitCert.scale (a^2) (sq_nonneg _) (d.add v))
  have hm' : (C a : ℝ[X])*C m = 1 := by rw [← map_mul,hm,map_one]
  have eq :
      C (4*a)*X - C (a^2)*(1-p^2)^2 =
        C (2*a)*X + C (a^2) *
        (2*(C m*X-(1-p))+(1-p)^2+p^2*(1-p^2)) := by
    rw [map_mul, map_mul, map_ofNat, map_ofNat, map_pow]
    calc
      _ = 2*C a*X + C a^2 * (2*(C m*X-(1-p))+(1-p)^2+p^2*(1-p^2)) +
            2*C a*X*(1-C a*C m) := by ring
      _ = _ := by rw [hm',sub_self,mul_zero,add_zero]
  rw [eq]
  exact q.mono (by omega)

private lemma liftCube {N : ℕ} {m a : ℝ} {p : ℝ[X]} (h : Inv N m p)
    (ha : 0 < a) (hm : a*m = 1) :
    UnitCert (4*N-2) (3*C (a^2) - X^2*(2*p^2+p^4)) := by
  have hn := h.hn
  have hm' : (C a : ℝ[X])*C m = 1 := by rw [← map_mul,hm,map_one]
  have hp : UnitCert N (C a-X*p) := by
    have eq : (C a-X*p : ℝ[X]) = C a*(1-C m*X*p) := by
      rw [mul_sub,mul_one,← mul_assoc,← mul_assoc,hm',one_mul]
    rw [eq]
    exact UnitCert.scale a ha.le h.endpoint
  have g := uThree.mul (hp.mul ((uConst a ha.le).add (UnitCert.left.mul h.positive)))
  have f := ((uSquare UnitCert.left).mul (uSquare h.positive)).mul
    (uOneSubSq h.positive h.small)
  rw [map_pow,show (3*C a^2-X^2*(2*p^2+p^4) : ℝ[X]) =
    3*((C a-X*p)*(C a+X*p))+X^2*p^2*(1-p^2) by ring]
  exact (g.add f).mono (by omega)

private lemma liftMajorant {N : ℕ} {m a : ℝ} {p : ℝ[X]} (h : Inv N m p)
    (ha : 0 < a) (hm : a*m = 1) :
    UnitCert (4*N)
      (C (15*a/4)*X - (2*p^2+p^4)*(C a*X+C (1/(4*a))*X^3)) := by
  have hn := h.hn
  have h3 : UnitCert (4*(N-1)) (3-(2*p^2+p^4)) := by
    rw [show 3-(2*p^2+p^4) = (1-p^2)*(3+p^2) by ring]
    exact ((uOneSubSq h.positive h.small).mul
      (uThree.add (uSquare h.positive))).mono (by omega)
  have g := (UnitCert.scale a ha.le UnitCert.left).mul h3
  have f := (UnitCert.scale (1/(4*a)) (by positivity) UnitCert.left).mul
    (liftCube h ha hm)
  have id : 15*a/4 = 3*a + 1/(4*a)*(3*a^2) := by field_simp; ring
  have hi : (C (15*a/4) : ℝ[X]) = 3*C a + C (1/(4*a))*(3*C (a^2)) := by
    rw [id,map_add,map_mul,map_ofNat,map_mul,map_mul,map_ofNat]
  rw [hi,show
      (3*C a + C (1/(4*a))*(3*C (a^2)))*X - (2*p^2+p^4)*(C a*X+C (1/(4*a))*X^3) =
        C a*X*(3-(2*p^2+p^4))+C (1/(4*a))*X*(3*C (a^2)-X^2*(2*p^2+p^4)) by ring]
  exact (g.add f).mono (by omega)

/-- A fully explicit interval certificate for the last line of identity (11). -/
theorem tail_cert (k : ℕ) (a c e : ℝ) (ha : a * (2:ℝ)^(2*k) = 1)
    (hc : 0 ≤ c) (he : (4+15*c/4)*a ≤ e) :
    UnitCert (4*2^k) (tail k a c e) := by
  have ha' : 0 < a := pos_of_mul_pos_left (show 0 < a * (2:ℝ)^(2*k) by rw [ha]; norm_num) (by positivity)
  have hu : 0 ≤ e - 4*a - c*(15*a/4) := by linarith only [he]
  have h := iter k
  have hn := h.hn
  have hfirst := UnitCert.scale _ hu UnitCert.left
  have hsecond := liftCut h ha' ha
  have hthird := UnitCert.scale c hc (liftMajorant h ha' ha)
  have eq : tail k a c e =
      C (e - 4*a - c*(15*a/4))*X +
      (C (4*a)*X - C (a^2)*(1-F k^2)^2) +
      C c*(C (15*a/4)*X - (2*F k^2+F k^4)*(C a*X+C (1/(4*a))*X^3)) := by
    unfold tail
    rw [map_sub,map_sub,map_mul C c]
    ring
  rw [eq]
  exact ((hfirst.add hsecond).add hthird).mono (by omega)

theorem tail_nonneg (k : ℕ) (a c e t : ℝ) (ha : a * (2:ℝ)^(2*k) = 1)
    (hc : 0 ≤ c) (he : (4+15*c/4)*a ≤ e) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ (tail k a c e).eval t := (tail_cert k a c e ha hc he).nonneg _ ht hu

#print axioms F_deg
#print axioms F_bounds
#print axioms tail_deg
#print axioms tail_cert
#print axioms tail_nonneg

end P13.Cutoff

