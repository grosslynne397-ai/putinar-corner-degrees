import HDTools
import HDCone
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The easy side of the dichotomy, including arbitrary finite real Gram matrices. -/
noncomputable section
open MvPolynomial
namespace HD

variable {ι κ : Type} [Fintype κ] {G : Set (Poly ι)} {E : κ → κ → Prop} {A : Mat κ}

private theorem gram (u : κ → Poly ι) (hs : Symm A) (hp : Positive A) :
    InMod G (∑ i, ∑ j, C (A i j) * u i * u j) := by
  classical
  let B : Matrix κ κ ℝ := Matrix.of A
  have hB : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · apply Matrix.isHermitian_iff_isSymm.mpr
      apply Matrix.ext
      intro i j
      exact hs j i
    · intro v
      have id : dotProduct (star v) (B.mulVec v) = form A v := by
        simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,form,Pi.star_apply,star_trivial]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        change v i * (A i j * v j) = _
        ring
      rw [id]
      exact hp v
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  have hA (i j : κ) : A i j = ∑ l, v l i * v l j := by
    change B i j = _
    rw [hv,Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply,star_trivial]
  have id : (∑ i, ∑ j, C (A i j) * u i * u j) =
      ∑ l, (∑ i, C (v l i) * u i)^2 := by
    simp only [hA,map_sum,map_mul,Finset.sum_mul,sq,Finset.mul_sum]
    calc
      _ = ∑ i, ∑ l, ∑ j, C (v l i) * C (v l j) * u i * u j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [id]
  exact InMod.all fun l => InMod.square _

theorem inside (u : κ → Poly ι) (pairs : ∀ i j, E i j → InMod G (u i * u j))
    (h : InCone E A) : InMod G (∑ i, ∑ j, C (A i j) * u i * u j) := by
  classical
  obtain ⟨B,hs,hp,hil,hiu⟩ := h
  have each (i j : κ) : InMod G (C (A i j - B i j) * (u i * u j)) := by
    have l : B i j ≤ A i j := by simpa using hil i j
    by_cases hij : E i j
    · exact InMod.scale _ (sub_nonneg.mpr l) (pairs i j hij)
    · have r : A i j ≤ B i j := by simpa using hiu i j hij
      rw [le_antisymm r l,sub_self,map_zero,zero_mul]
      exact ⟨0,Cert.zero⟩
  have id : (∑ i, ∑ j, C (A i j) * u i * u j) =
      (∑ i, ∑ j, C (B i j) * u i * u j) +
      (∑ i, ∑ j, C (A i j - B i j) * (u i * u j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sub]
    ring
  rw [id]
  exact (gram u hs hp).plus (InMod.all fun i => InMod.all fun j => each i j)

#print axioms inside
end HD

