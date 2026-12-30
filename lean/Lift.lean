import Cutoff
import HDBase
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Substitution of interval certificates

For fixed t, four simultaneous quadratic-module certificates suffice to lift
products in the univariate preordering. The proof does not use closure under
products of two arbitrary elements of a quadratic module.
-/

noncomputable section
namespace HD
open Polynomial
variable {ι : Type}

theorem degEval (t : Poly ι) (p : ℝ[X]) :
    ((Polynomial.aeval t) p).totalDegree ≤ t.totalDegree * p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply Finset.sum_induction _ (fun q : Poly ι => q.totalDegree ≤ t.totalDegree * p.natDegree)
  · exact fun _ _ ha hb => (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
  · simp
  · intro i hi
    rw [map_mul,aeval_C,aeval_X_pow,MvPolynomial.algebraMap_eq]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    apply (MvPolynomial.totalDegree_pow t i).trans
    rw [Nat.mul_comm i]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

variable {G : Set (Poly ι)} {m n b : ℕ} {t r s : Poly ι}

private structure Four (G : Set (Poly ι)) (t : Poly ι) (m : ℕ) (r : Poly ι) : Prop where
  body : Cert G m r
  left : Cert G m (t*r)
  right : Cert G m ((1-t)*r)
  both : Cert G m (t*((1-t)*r))

private theorem Four.mono (h : Four G t m r) (l : m ≤ n) : Four G t n r :=
  ⟨h.body.mono l,h.left.mono l,h.right.mono l,h.both.mono l⟩

private theorem Four.add (h : Four G t m r) (g : Four G t n s) :
    Four G t (max m n) (r+s) := by
  refine ⟨h.body.add g.body,?_,?_,?_⟩
  · rw [mul_add]; exact h.left.add g.left
  · rw [mul_add]; exact h.right.add g.right
  · rw [mul_add,mul_add]; exact h.both.add g.both

private theorem Four.scale (h : Four G t m r) (c : ℝ) (hc : 0 ≤ c) :
    Four G t m (MvPolynomial.C c*r) := by
  refine ⟨Cert.scale _ hc h.body,?_,?_,?_⟩
  · rw [mul_left_comm]; exact Cert.scale _ hc h.left
  · rw [mul_left_comm]; exact Cert.scale _ hc h.right
  · rw [mul_left_comm (1-t),mul_left_comm t]
    exact Cert.scale _ hc h.both

private theorem Four.mulSq (h : Four G t m r) (q : Poly ι) :
    Four G t (m+2*q.totalDegree) (r*q^2) := by
  refine ⟨h.body.mulSq q,?_,?_,?_⟩
  · rw [← mul_assoc]; exact h.left.mulSq q
  · rw [← mul_assoc]; exact h.right.mulSq q
  · rw [← mul_assoc (1-t),← mul_assoc t]; exact h.both.mulSq q

private theorem degRight (t : Poly ι) : (1-t).totalDegree ≤ t.totalDegree := by
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

private theorem Four.mulLeft (h : Four G t m r) :
    Four G t (m+2*t.totalDegree) (t*r) := by
  refine ⟨h.left.mono (by omega),?_,?_,?_⟩
  · rw [show t*(t*r) = r*t^2 by ring]
    exact h.body.mulSq t
  · rw [mul_left_comm]
    exact h.both.mono (by omega)
  · rw [show t*((1-t)*(t*r)) = (1-t)*r*t^2 by ring]
    exact h.right.mulSq t

private theorem Four.mulRight (h : Four G t m r) :
    Four G t (m+2*t.totalDegree) ((1-t)*r) := by
  have hd := degRight t
  refine ⟨h.right.mono (by omega),h.both.mono (by omega),?_,?_⟩
  · rw [show (1-t)*((1-t)*r) = r*(1-t)^2 by ring]
    exact (h.body.mulSq (1-t)).mono (by omega)
  · rw [show t*((1-t)*((1-t)*r)) = t*r*(1-t)^2 by ring]
    exact (h.left.mulSq (1-t)).mono (by omega)

private theorem Four.start (ht : Cert G b t) (hu : Cert G b (1-t)) :
    Four G t (b+2*t.totalDegree) 1 := by
  have hd := degRight t
  refine ⟨Cert.one.mono (by omega),?_,?_,?_⟩
  · rw [mul_one]; exact ht.mono (by omega)
  · rw [mul_one]; exact hu.mono (by omega)
  · rw [mul_one,show t*(1-t) = t*(1-t)^2+(1-t)*t^2 by ring]
    exact ((ht.mulSq (1-t)).add (hu.mulSq t)).mono (by omega)

private theorem lift_aux {p : ℝ[X]} (hp : P13.Cutoff.UnitCert n p) (h : Four G t m r) :
    Four G t (m+2*t.totalDegree*n) ((aeval t) p*r) := by
  induction hp generalizing m r with
  | one => simpa using h
  | left => simpa using h.mulLeft
  | right => simpa using h.mulRight
  | sq p =>
    rw [map_pow,mul_comm (_ ^ 2) r]
    have hd := degEval t p
    refine (h.mulSq ((aeval t) p)).mono ?_
    apply Nat.add_le_add (le_refl _)
    calc
      _ ≤ 2*(t.totalDegree*p.natDegree) := Nat.mul_le_mul_left _ hd
      _ ≤ 2*t.totalDegree*(2*p.natDegree) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
  | scale c hc _ ih =>
    rw [map_mul,aeval_C,MvPolynomial.algebraMap_eq,mul_assoc _ _ r]
    exact (ih h).scale _ hc
  | @add a b _ _ _ _ ih ig =>
    rw [map_add,add_mul]
    refine ((ih h).add (ig h)).mono (max_le ?_ ?_)
    · exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (le_max_left a b))
    · exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (le_max_right a b))
  | @mul a b _ _ _ _ ih ig =>
    rw [map_mul,mul_assoc _ _ r]
    apply (ih (ig h)).mono
    rw [Nat.mul_add]
    omega
  | mono _ hl ih => exact (ih h).mono (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ hl))

theorem lift {p : ℝ[X]} (ht : Cert G b t) (ht' : Cert G b (1-t))
    (hp : P13.Cutoff.UnitCert n p) :
    Cert G (b + 2*t.totalDegree*(n+1)) ((Polynomial.aeval t) p) := by
  have h := (lift_aux hp (Four.start ht ht')).body
  rw [mul_one] at h
  exact h.mono (by rw [Nat.mul_add]; omega)

#print axioms degEval
#print axioms lift
end HD

