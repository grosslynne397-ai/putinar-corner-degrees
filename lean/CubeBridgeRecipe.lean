import CubeRateCore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Normalization of the fixed-polynomial estimate of Theorem 2.10.
The analytic input is supplied by CubeSource.lean. -/
noncomputable section
namespace HD
open MvPolynomial
variable {n d : ℕ}

/-- Enlarge only the constant SOS, without increasing its degree bound. -/
theorem CubeCert.addMargin {p : Poly (Fin n)} (hp : CubeCert n d p)
    (t : ℝ) (ht : 0 ≤ t) : CubeCert n d (p+C t) := by
  obtain ⟨s,σ,⟨m,q,hq⟩,hs,hdeg,hterm,hp⟩ := hp
  refine ⟨s+C t,σ,?_,hs,?_,hterm,?_⟩
  · refine ⟨m+1,Fin.cons (C (Real.sqrt t)) q,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← map_pow,Real.sq_sqrt ht]
    rw [hq,add_comm]
  · exact (totalDegree_add _ _).trans (max_le hdeg (by simp))
  · rw [hp]
    ring

/-- For a fixed polynomial the numerator and the starting order are constants. -/
def CubeQuartic (n : ℕ) : Prop :=
  ∀ p : Poly (Fin n),
    (∀ v : Fin n → ℝ, (∀ i, -1 ≤ v i ∧ v i ≤ 1) → 0 ≤ MvPolynomial.eval v p) →
      ∃ (A : ℝ) (c : ℕ), ∀ r : ℕ, c ≤ r →
        CubeCert n r (p + C (A / (r:ℝ)^4))

theorem cubeRateOfQuartic (h : CubeQuartic n) : CubeRate n := by
  intro p hp
  obtain ⟨A,c,hh⟩ := h p hp
  obtain ⟨m,hm⟩ := exists_nat_gt A
  let L := m+c+1
  have hL : 1 ≤ L := by unfold L; omega
  have hR : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR0 : (0:ℝ) < L := lt_of_lt_of_le zero_lt_one hR
  have hmL : m ≤ L := by unfold L; omega
  have hA : A ≤ (L:ℝ)^4 := by
    have h' : (m:ℝ) ≤ L := by exact_mod_cast hmL
    have h'' : (L:ℝ)^1 ≤ (L:ℝ)^4 := pow_le_pow_right₀ hR (by decide)
    rw [pow_one] at h''
    exact hm.le.trans (h'.trans h'')
  refine ⟨L,?_⟩
  intro N hN
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hstart : c ≤ L*N := by
    have hc : c ≤ L := by unfold L; omega
    exact hc.trans (Nat.le_mul_of_pos_right _ hN)
  have hsmall : A / ((L*N : ℕ):ℝ)^4 ≤ 1/(N:ℝ)^4 := by
    rw [Nat.cast_mul,mul_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hsum := (hh (L*N) hstart).addMargin _ (sub_nonneg.mpr hsmall)
  rw [map_sub,add_assoc,add_sub_cancel] at hsum
  exact hsum

#print axioms cubeRateOfQuartic
end HD
