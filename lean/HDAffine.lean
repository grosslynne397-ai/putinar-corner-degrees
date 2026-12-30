import HDBase
import HDLocal
import JetBounds
import HDCone
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
namespace HD
open Polynomial P13.Jet
variable {ι κ τ : Type} [Fintype κ]

def path (o : ι → ℝ) (V : κ → ι → ℝ) (v : κ → ℝ) : Poly ι →+* ℝ[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (o i)+C (∑ j, V j i * v j)*X)

variable (o : ι → ℝ) (V : κ → ι → ℝ) (v : κ → ℝ)

@[simp] lemma path_C (c : ℝ) : path o V v (MvPolynomial.C c) = C c := by simp [path]
@[simp] lemma path_X (i : ι) : path o V v (MvPolynomial.X i) =
    C (o i)+C (∑ j, V j i * v j)*X := by simp [path]

@[simp] theorem path_zero (q : Poly ι) :
    (path o V v q).coeff 0 = MvPolynomial.eval o q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q ip iq => simp [ip,iq]
  | mul_X p i ip => simp only [map_mul,mul0,ip,path_X,coeff_add,coeff_C_mul]
                    simp

theorem path_linear (q : Poly ι) : ∃ a : κ → ℝ, ∀ w : κ → ℝ,
    (path o V w q).coeff 1 = ∑ i, a i*w i := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun w => by simp⟩
  | add p q ip iq =>
    obtain ⟨a,ha⟩ := ip
    obtain ⟨b,hb⟩ := iq
    refine ⟨fun i => a i+b i,fun w => ?_⟩
    simp only [map_add,coeff_add,ha,hb,add_mul,Finset.sum_add_distrib]
  | mul_X p i ip =>
    obtain ⟨a,ha⟩ := ip
    refine ⟨fun j => MvPolynomial.eval o p * V j i + a j * o i,fun w => ?_⟩
    rw [map_mul,mul1,path_zero,ha,path_X]
    simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X, one_ne_zero,
      if_true,if_false,add_zero,zero_add,mul_one,mul_zero,Finset.mul_sum,Finset.sum_mul,
      add_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem path_natDegree (q : Poly ι) : (path o V v q).natDegree ≤ q.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum q]
  unfold path
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (natDegree_C_mul_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  unfold Finsupp.prod Finsupp.sum
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine natDegree_pow_le.trans ?_
  have hx : (C (o i) + C (∑ j, V j i * v j) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (Nat.mul_le_mul_left _ hx).trans (Nat.mul_one _).le

/-- The active constraints vanish at o, and the columns of V are a right
inverse to the Jacobian there, specified by first coefficients on lines. -/
structure Chart (o : ι → ℝ) (V : κ → ι → ℝ) (g : κ → Poly ι) : Prop where
  vanish : ∀ i, MvPolynomial.eval o (g i) = 0
  rightInv : ∀ i w, (path o V w (g i)).coeff 1 = w i

/-- Factors that may follow three or more vanishing coordinates. -/
inductive Extra (o : ι → ℝ) (g : κ → Poly ι) : Poly ι → Prop
  | pos (q : Poly ι) (h : 0 < MvPolynomial.eval o q) : Extra o g q
  | step (i : κ) (q : Poly ι) (h : Extra o g q) : Extra o g (g i*q)

/-- Classification by the number of vanishing factors. All inactive
factors can be combined into a single factor positive at o. -/
inductive Kind (o : ι → ℝ) (g : κ → Poly ι) (E : κ → κ → Prop) : Poly ι → Prop
  | pos (q : Poly ι) (h : 0 < MvPolynomial.eval o q) : Kind o g E q
  | single (i : κ) (q : Poly ι) (h : 0 < MvPolynomial.eval o q) : Kind o g E (g i*q)
  | pair (i j : κ) (e : E i j) (q : Poly ι) (h : 0 < MvPolynomial.eval o q) :
      Kind o g E (g i*g j*q)
  | higher (i j k : κ) (q : Poly ι) (h : Extra o g q) : Kind o g E (g i*g j*g k*q)

def Near (p : ℝ[X]) : Prop := ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, 0 ≤ s → s ≤ b → 0 ≤ p.eval s

lemma Near.mul {p q : ℝ[X]} (hp : Near p) (hq : Near q) : Near (p*q) := by
  obtain ⟨a,ha,pa⟩ := hp
  obtain ⟨b,hb,pb⟩ := hq
  refine ⟨min a b,lt_min ha hb,fun s l r => ?_⟩
  rw [eval_mul]
  exact mul_nonneg (pa s l (r.trans (min_le_left _ _))) (pb s l (r.trans (min_le_right _ _)))

lemma Near.strict {q : ℝ[X]} (h : 0 < q.coeff 0) : Near q := by
  obtain ⟨b,hb,hh⟩ := nearPos q h
  exact ⟨b,hb,fun s l r => le_trans (by positivity) (hh s l r)⟩

variable {o V v} {g : κ → Poly ι} {E : κ → κ → Prop} {q : Poly ι}

theorem Chart.near (ch : Chart o V g) (hv : ∀ i, 0 < v i) (i : κ) :
    Near (path o V v (g i)) := by
  have z : (path o V v (g i)).coeff 0 = 0 := by rw [path_zero,ch.vanish]
  have d : 0 < (path o V v (g i)).divX.coeff 0 := by
    rw [coeff_divX,zero_add,ch.rightInv]
    exact hv i
  obtain ⟨b,hb,hh⟩ := Near.strict d
  refine ⟨b,hb,fun s l r => ?_⟩
  rw [← stepDiv,z,add_zero]
  exact mul_nonneg l (hh s l r)

theorem Extra.near (hq : Extra o g q) (ch : Chart o V g) (hv : ∀ i, 0 < v i) :
    Near (path o V v q) := by
  induction hq with
  | pos q h => exact Near.strict (by rw [path_zero]; exact h)
  | step i q h ih => rw [map_mul]; exact (ch.near hv i).mul ih

theorem Kind.localData (hq : Kind o g E q) (ch : Chart o V g) (hv : ∀ i, 0 < v i) :
    Near (path o V v q) ∧ 0 ≤ (path o V v q).coeff 0 ∧
    ((path o V v q).coeff 0=0 → 0 ≤ (path o V v q).coeff 1) := by
  cases hq with
  | pos q h =>
    exact ⟨Near.strict (by rw [path_zero];exact h), by simpa using h.le,
      fun he => False.elim (h.ne' (by simpa using he))⟩
  | single i q h =>
    rw [map_mul]
    refine ⟨(ch.near hv i).mul (Near.strict (by rw [path_zero];exact h)),?_,?_⟩
    · simp [ch.vanish]
    · intro
      simpa [mul1,ch.vanish,ch.rightInv] using (mul_pos (hv i) h).le
  | pair i j _ q h =>
    rw [map_mul,map_mul]
    refine ⟨((ch.near hv i).mul (ch.near hv j)).mul
      (Near.strict (by rw [path_zero];exact h)),?_,?_⟩ <;> simp [mul1,ch.vanish]
  | higher i j k q h =>
    simp only [map_mul]
    refine ⟨(((ch.near hv i).mul (ch.near hv j)).mul (ch.near hv k)).mul
      (h.near ch hv),?_,?_⟩ <;> simp [mul1,ch.vanish]
end HD
