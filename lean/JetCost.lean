import JetBounds
import JetData
import Mathlib.Analysis.Real.Sqrt

/-! Weighted coefficient estimates along a single inward ray. -/

open Polynomial

noncomputable section
namespace P13.Jet

variable {ι : Type*} [Fintype ι] {N : ℕ} {b K s u w : ℝ}

/-- Young's inequality in a form that avoids square-root factors. -/
lemma polar_bound {x y a c v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hy : y ≤ a*c*v^2) (hx : x^2 ≤ 4*y) : |x| ≤ (a+c)*v := by
  have hu : |x|^2 ≤ ((a+c)*v)^2 := by
    rw [sq_abs]
    linarith only [hx,hy,mul_nonneg (sq_nonneg (a-c)) (sq_nonneg v)]
  exact le_of_sq_le_sq hu (by positivity)

def mag (b K : ℝ) : ℝ := K + cost b K

lemma mag_nonneg (b : ℝ) (hK : 0 ≤ K) : 0 ≤ mag b K :=
  add_nonneg hK (cost_nonneg b hK)

lemma active_control (p : ι → ℝ[X]) (hn : 1 ≤ N) (hb : 0 < b) (hb1 : b ≤ 1)
    (hK : 0 ≤ K) (hd : ∀ i, (p i).natDegree ≤ N)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hwu : w*(N:ℝ)^2 = u^2)
    (hzero : (∑ i, ((p i).coeff 0)^2) ≤ K*w)
    (h : ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).eval s)^2) ≤ K*s) :
    |(∑ i, (p i)^2).coeff 1| ≤ mag b K*u := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith only [hn']
  have hz : (∑ i, ((p i).coeff 0)^2) ≤ K/(N:ℝ)^2 := by
    apply hzero.trans
    rw [le_div_iff₀ (by positivity), mul_assoc, hwu]
    exact mul_le_of_le_one_right hK (pow_le_one₀ hu hu1)
  have h1 := active p hn hb hb1 hK hd hz h
  have hprod := mul_le_mul hzero h1
    (Finset.sum_nonneg fun i _ => sq_nonneg _) ((Finset.sum_nonneg fun i _ => sq_nonneg _).trans hzero)
  apply polar_bound hK (cost_nonneg b hK) hu _ ((quad1_sq p).trans_eq (by rw [mul_assoc]))
  exact hprod.trans_eq (by rw [← hwu]; ring)

lemma inactive_control (p : ι → ℝ[X]) (hn : 1 ≤ N) (hb : 0 < b) (hb1 : b ≤ 1)
    (hK : 0 ≤ K) (hd : ∀ i, (p i).natDegree ≤ N)
    (hw : 0 ≤ w) (hwn : w*(N:ℝ)^2 ≤ 1)
    (hzero : (∑ i, ((p i).coeff 0)^2) ≤ K*w^2)
    (h : ∀ s : ℝ, b / (10*(N:ℝ)^2) ≤ s → s ≤ b →
      (∑ i, ((p i).eval s)^2) ≤ K*s^2) :
    |(∑ i, (p i)^2).coeff 1| ≤ mag b K*w ∧
    |(∑ i, (p i)^2).coeff 2 - (∑ i, ((p i).coeff 1)^2)| ≤ mag b K*(w*(N:ℝ)^2) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith only [hn']
  have hz : (∑ i, ((p i).coeff 0)^2) ≤ K/(N:ℝ)^4 := by
    apply hzero.trans
    rw [le_div_iff₀ (by positivity)]
    have hw1 : (w*(N:ℝ)^2)^2 ≤ 1 := pow_le_one₀ (by positivity) hwn
    linarith only [mul_le_mul_of_nonneg_left hw1 hK]
  obtain ⟨h1,h2⟩ := inactive p hn hb hb1 hK hd hz h
  constructor
  · have hprod := mul_le_mul hzero h1 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    apply polar_bound hK (cost_nonneg b hK) hw _ ((quad1_sq p).trans_eq (by rw [mul_assoc]))
    exact hprod.trans_eq (by ring)
  · have hprod := mul_le_mul hzero h2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    apply polar_bound hK (cost_nonneg b hK) (show 0 ≤ w*(N:ℝ)^2 by positivity) _
      ((quad2_sq p).trans_eq (by rw [mul_assoc]))
    exact hprod.trans_eq (by ring)

end P13.Jet

