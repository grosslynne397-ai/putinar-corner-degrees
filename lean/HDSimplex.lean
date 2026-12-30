import CubeBridge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Pow

/-!
# A polynomial passage from the box to the simplex

The sum of the augmented list of coordinates equals one. Off that
hyperplane the scalar multiplier compresses the box into the simplex.
There is no denominator depending on the polynomial variables.
-/

noncomputable section
namespace HD
open MvPolynomial
variable {ι : Type} {n : ℕ}

namespace BoxMap

/-- Elementary arithmetic-geometric mean bound for s and n copies of z. -/
theorem scalar (hn : 0 < n) (s z : ℝ) (hz : 0 ≤ z) (heq : s + (n:ℝ)*z = n+1) :
    s*z^n ≤ 1 := by
  rcases hz.eq_or_lt with h|h
  · rw [← h,zero_pow hn.ne',mul_zero]; norm_num
  have h1 : 1-z ≤ 1/z-1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ h]
    nlinarith [sq_nonneg (z-1)]
  have h2 : -2 ≤ 1/z-1 := by linarith [show 0 < 1/z by positivity]
  have h3 := one_add_mul_le_pow h2 n
  rw [show 1+(1/z-1) = 1/z by ring, div_pow,one_pow] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  apply (le_div_iff₀ (by positivity : 0 < z^n)).mp
  linarith only [heq,h3,h4]

def unitCoord (j : Fin (n+1)) : Poly (Fin (n+1)) := C (1/2:ℝ)*(X j+1)
def factor (n : ℕ) : Poly (Fin (n+1)) :=
  C (1/(n:ℝ))*(C ((n:ℝ)+1) - ∑ j : Fin (n+1), unitCoord j)
def coord (i : Fin n) : Poly (Fin (n+1)) :=
  unitCoord i.succ * (factor n)^n

theorem intoSimplex (hn : 0 < n) (v : Fin (n+1) → ℝ)
    (hv : ∀ j, -1 ≤ v j ∧ v j ≤ 1) :
    (∀ i : Fin n, 0 ≤ eval v (coord i)) ∧ (∑ i : Fin n, eval v (coord i)) ≤ 1 := by
  let a := fun j => eval v (unitCoord j)
  let s := ∑ j, a j
  let z := eval v (factor n)
  have ha (j) : 0 ≤ a j ∧ a j ≤ 1 := by
    simp only [a,unitCoord,map_mul,eval_C,map_add,eval_X,map_one]
    constructor <;> linarith only [(hv j).1,(hv j).2]
  have hs : s ≤ (n:ℝ)+1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (ha j).2)
    simpa [s] using h
  have hz : z = 1/(n:ℝ) * ((n:ℝ)+1-s) := by
    simp only [z,factor,map_mul,map_sum,map_sub,eval_C,s,a]
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hs)
  have hsum : s + (n:ℝ)*z = n+1 := by
    rw [hz,← mul_assoc,mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),one_mul]
    ring
  have hcoord (i : Fin n) : eval v (coord i) = a i.succ * z^n := by
    rw [coord,map_mul,map_pow]
  constructor
  · intro i
    rw [hcoord]
    exact mul_nonneg (ha _).1 (pow_nonneg hz0 _)
  · simp only [hcoord,← Finset.sum_mul]
    refine le_trans ?_ (scalar hn s z hz0 hsum)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz0 n)
    unfold s
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (ha _).1

def pad (u : Fin n → Poly ι) : Fin (n+1) → Poly ι := Fin.cons (1-total u) u

theorem padSum (u : Fin n → Poly ι) : (∑ j, pad u j) = 1 := by
  rw [Fin.sum_univ_succ]
  simp [pad,total]

def sub (u : Fin n → Poly ι) : Poly (Fin (n+1)) →+* Poly ι :=
  eval₂Hom C (fun j => 2*pad u j - 1)

theorem subUnit (u : Fin n → Poly ι) (j : Fin (n+1)) :
    sub u (unitCoord j) = pad u j := by
  have h : (C ((1:ℝ)/2) : Poly ι) * 2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (C : ℝ →+* Poly ι) (show (1:ℝ)/2 * 2 = 1 by norm_num)
  simp only [sub,unitCoord,map_mul,eval₂Hom_C,map_add,eval₂Hom_X',map_one,
    sub_add_cancel,← mul_assoc,h,one_mul]

theorem subFactor (hn : 0 < n) (u : Fin n → Poly ι) : sub u (factor n) = 1 := by
  simp only [factor,map_mul,map_sub,map_sum,subUnit,padSum]
  unfold sub
  rw [eval₂Hom_C,eval₂Hom_C,map_add,map_one,add_sub_cancel_right,← map_mul,
     one_div_mul_cancel (by positivity : (n:ℝ) ≠ 0),map_one]

theorem subCoord (hn : 0 < n) (u : Fin n → Poly ι) (i : Fin n) :
    sub u (coord i) = u i := by
  rw [coord,map_mul,map_pow,subFactor hn,one_pow,mul_one,subUnit]
  simp [pad]

theorem subP (hn : 0 < n) (u : Fin n → Poly ι) (p : Poly (Fin n)) :
    sub u (eval₂Hom C coord p) = eval₂Hom C u p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sub]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,eval₂Hom_X',subCoord hn]

theorem evalP (p : Poly (Fin n)) (v : Fin (n+1) → ℝ) :
    eval v (eval₂Hom C coord p) = eval (fun i => eval v (coord i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,eval₂Hom_X',eval_X]

end BoxMap

/-- A rate on the standard simplex, transferred to any list in the
quadratic module whose sum has complement in the same module. -/
theorem simplexPull (hn : 0<n) (rate : CubeRate (n+1)) {G : Set (Poly ι)}
    (u : Fin n → Poly ι) (hu : ∀ i,InMod G (u i)) (ht : InMod G (1-total u))
    (p : Poly (Fin n)) (hp : ∀ v : Fin n → ℝ,
      (∀ i,0≤v i) → (∑ i,v i)≤1 → 0≤eval v p) :
    ∃ L : ℕ, ∀ N : ℕ, 1 ≤ N →
      Cert G (L*N) (eval₂Hom C u p+C (1/(N:ℝ)^4)) := by
  have hpad (j) : InMod G (BoxMap.pad u j) := by
    cases j using Fin.cases with
    | zero => simpa [BoxMap.pad] using ht
    | succ i => simpa [BoxMap.pad] using hu i
  have hpad' (j) : InMod G (1-BoxMap.pad u j) := by
    have h := except (BoxMap.pad u) j hpad
    unfold total at h
    rwa [BoxMap.padSum] at h
  have hcube (v : Fin (n+1) → ℝ) (hv : ∀ j, -1 ≤ v j ∧ v j ≤ 1) :
      0 ≤ eval v (eval₂Hom C BoxMap.coord p) := by
    obtain ⟨h0,h1⟩ := BoxMap.intoSimplex hn v hv
    rw [BoxMap.evalP]
    exact hp _ h0 h1
  rw [← BoxMap.subP hn u p]
  exact Cube.cubePull rate _ hpad hpad' _ hcube

#print axioms BoxMap.intoSimplex
#print axioms simplexPull

end HD

