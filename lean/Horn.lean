import HDCone
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The five-cycle Horn form. An explicit cyclic Gram witness gives a
quantitative separation from the cone with every pair permitted. -/

noncomputable section
namespace HD

/-- The matrix of (∑ xᵢ)² - 4∑ xᵢxᵢ₊₁, in cyclic order. -/
def horn : Mat (Fin 5) :=
  ![![ 1,-1, 1, 1,-1],
    ![-1, 1,-1, 1, 1],
    ![ 1,-1, 1,-1, 1],
    ![ 1, 1,-1, 1,-1],
    ![-1, 1, 1,-1, 1]]

theorem horn_symm : Symm horn := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma sum5 (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

private lemma v0 {α : Type} (a b c d e : α) : ![a,b,c,d,e] 0 = a := rfl
private lemma v1 {α : Type} (a b c d e : α) : ![a,b,c,d,e] 1 = b := rfl
private lemma v2 {α : Type} (a b c d e : α) : ![a,b,c,d,e] 2 = c := rfl
private lemma v3 {α : Type} (a b c d e : α) : ![a,b,c,d,e] 3 = d := rfl
private lemma v4 {α : Type} (a b c d e : α) : ![a,b,c,d,e] 4 = e := rfl

theorem horn_eval (v : Fin 5 → ℝ) :
    form horn v = (v 0 + v 1 + v 2 + v 3 + v 4)^2 -
      4 * (v 0*v 1 + v 1*v 2 + v 2*v 3 + v 3*v 4 + v 4*v 0) := by
  simp only [form,sum5,horn,v0,v1,v2,v3,v4]
  ring

/-- Subtract a common minimum. On the remaining four-vertex path
the two bipartition masses give one square and the missing pair
between the endpoints gives the extra product. -/
private theorem horn_at_min {a b c d e : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d) (he : a ≤ e) :
    0 ≤ (a+b+c+d+e)^2 - 4*(a*b+b*c+c*d+d*e+e*a) := by
  have hs : 0 ≤ b-a + (c-a) + (d-a) + (e-a) := by linarith only [hb,hc,hd,he]
  linarith only [sq_nonneg (b+d-c-e), mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he),
    mul_nonneg ha hs, sq_nonneg a]

theorem horn_cop : ∀ v : Fin 5 → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ form horn v := by
  intro v hv
  rw [horn_eval]
  obtain ⟨i, _, hin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have h (j : Fin 5) := hin j (Finset.mem_univ j)
  fin_cases i
  · exact horn_at_min (hv 0) (h 1) (h 2) (h 3) (h 4)
  · linarith only [horn_at_min (hv 1) (h 2) (h 3) (h 4) (h 0)]
  · linarith only [horn_at_min (hv 2) (h 3) (h 4) (h 0) (h 1)]
  · linarith only [horn_at_min (hv 3) (h 4) (h 0) (h 1) (h 2)]
  · linarith only [horn_at_min (hv 4) (h 0) (h 1) (h 2) (h 3)]

/-- The sum of outer products of these five cyclic shifts has diagonal 23,
entries 13 on adjacent pairs and zero elsewhere. It pairs with the Horn
matrix to give −15, while its entries sum to 245. -/
theorem horn_gap {B : Mat (Fin 5)} {r : ℝ} (pos : Positive B)
    (le : ∀ i j, B i j ≤ horn i j + r) : 3/49 ≤ r := by
  have h0 := pos ![3,3,2,-1,0]
  have h1 := pos ![0,3,3,2,-1]
  have h2 := pos ![-1,0,3,3,2]
  have h3 := pos ![2,-1,0,3,3]
  have h4 := pos ![3,2,-1,0,3]
  simp only [form,sum5,v0,v1,v2,v3,v4] at h0 h1 h2 h3 h4
  have w : 0 ≤
      23 * (B 0 0 + B 1 1 + B 2 2 + B 3 3 + B 4 4) +
      13 * (B 0 1 + B 1 2 + B 2 3 + B 3 4 + B 4 0 +
            B 1 0 + B 2 1 + B 3 2 + B 4 3 + B 0 4) := by
    linarith only [h0,h1,h2,h3,h4]
  have hd : B 0 0 + B 1 1 + B 2 2 + B 3 3 + B 4 4 ≤ 5*(1+r) := by
    have f (i : Fin 5) : B i i ≤ 1+r := by
      have diag : horn i i = 1 := by fin_cases i <;> rfl
      simpa only [diag] using le i i
    linarith only [f 0,f 1,f 2,f 3,f 4]
  have f (i j : Fin 5) (h : horn i j = -1) : B i j ≤ -1+r := by
    simpa only [h] using le i j
  linarith only [w,hd,f 0 1 rfl,f 1 2 rfl,f 2 3 rfl,f 3 4 rfl,f 4 0 rfl,
    f 1 0 rfl,f 2 1 rfl,f 3 2 rfl,f 4 3 rfl,f 0 4 rfl]

theorem horn_out : ¬ InCone (fun i j : Fin 5 => i ≠ j) horn := by
  rintro ⟨_,_,hp,hl,_⟩
  have h := horn_gap hp hl
  norm_num at h

#print axioms horn_symm
#print axioms horn_eval
#print axioms horn_cop
#print axioms horn_gap
#print axioms horn_out
end HD

