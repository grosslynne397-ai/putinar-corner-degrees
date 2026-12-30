import Grouped
import Rates
import Sandwich

/-! Baldi--Kočvara Problem 13. The quantifier ranges over arbitrary finite lists
of real bivariate polynomials, with degree bounds on the weighted squares. -/
namespace P13
private theorem degreeZero {n : ℕ} {p : R} (h : QM n p) (hn : n = 0) :
    valAt 1 0 p = valAt 0 0 p := by
  induction h with
  | one => simp
  | x | y | ball => omega
  | add _ _ i j =>
    rw [map_add,map_add,i (by omega),j (by omega)]
  | scale c _ _ i =>
    rw [map_mul,map_mul,valAt_C,valAt_C,i hn]
  | mulSq _ q i =>
    have hq := MvPolynomial.totalDegree_eq_zero_iff_eq_C (p:=q) |>.mp (by omega)
    rw [map_mul,map_mul,map_pow,map_pow,i (by omega),hq,valAt_C,valAt_C]
  | mono _ _ i => exact i (by omega)

theorem necessary {n : ℕ} {e : ℝ} (he : 0 ≤ e) (h : Standard n (obj e)) :
    1 < 10240000 * (n:ℝ)^2 * e := by
  apply lower _ (standard_iff.mp h)
  by_contra! hn
  have bad := degreeZero (standard_iff.mp h) (by omega)
  simp [obj] at bad
  linarith

theorem zero_not_representable (n : ℕ) : ¬ Standard n (obj 0) := by
  intro h
  have := necessary le_rfl h
  linarith

/-- Existence, minimality and matching two-sided growth for the least degree. -/
theorem sharp (e : ℝ) (he : 0 < e) (h1 : e ≤ 1) :
    ∃ d : ℕ, (∀ n : ℕ, Standard n (obj e) ↔ d ≤ n) ∧
      1 / 10240000 < (d:ℝ)^2 * e ∧ (d:ℝ)^2 * e ≤ 16 := by
  classical
  obtain ⟨k,hk,hu⟩ := upper_rate e he h1
  have h : ∃ n, QM n (obj e) := ⟨k,hk⟩
  let d := Nat.find h
  have hd : QM d (obj e) := Nat.find_spec h
  have hdk : d ≤ k := Nat.find_min' h hk
  refine ⟨d,fun n => ⟨fun g => Nat.find_min' h (standard_iff.mp g),
      fun l => standard_iff.mpr (hd.mono l)⟩,?_,?_⟩
  · linarith only [necessary he.le (standard_iff.mpr hd)]
  · have hdk' : (d:ℝ) ≤ k := by exact_mod_cast hdk
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdk' 2) he.le).trans hu

/-- The condition number expression is computed in Problem 13 of the source.
This corollary uses that explicit expression, not a formal definition of BHC. -/
theorem sharp_kappa (e : ℝ) (he : 0 < e) (h1 : e ≤ 1) :
    ∃ d : ℕ, (∀ n : ℕ, Standard n (obj e) ↔ d ≤ n) ∧
      (3+2*e)/e < 51200000 * (d:ℝ)^2 ∧ 3 * (d:ℝ)^2 ≤ 16 * ((3+2*e)/e) := by
  obtain ⟨d,hm,hl,hu⟩ := sharp e he h1
  refine ⟨d,hm,?_,?_⟩
  · rw [div_lt_iff₀ he]
    linarith only [hl,h1]
  · rw [← mul_div_assoc,le_div_iff₀ he]
    linarith only [hu,he]

/-- Problem 13 with the total-degree convention of the source, including
the unperturbed obstruction. The number d is the exact least degree. -/
theorem problem13 (e : ℝ) (he : 0 < e) (h1 : e ≤ 1) :
    ∃ d : ℕ, (∀ n : ℕ, Grouped n (obj e) ↔ d ≤ n) ∧
      1 / 10240000 < (d:ℝ)^2 * e ∧ (d:ℝ)^2 * e ≤ 16 ∧
      (3+2*e)/e < 51200000 * (d:ℝ)^2 ∧ 3 * (d:ℝ)^2 ≤ 16 * ((3+2*e)/e) ∧
      (∀ n : ℕ, ¬ Grouped n (obj 0)) := by
  obtain ⟨d,hd,hl,hu⟩ := sharp e he h1
  obtain ⟨k,hk,hkl,hku⟩ := sharp_kappa e he h1
  have hdk : d = k := le_antisymm ((hd k).mp ((hk k).mpr le_rfl))
    ((hk d).mp ((hd d).mpr le_rfl))
  subst k
  exact ⟨d,fun n => grouped_iff.trans (hd n),hl,hu,hkl,hku,
    fun n h => zero_not_representable n (grouped_iff.mp h)⟩

#print axioms grouped_iff
#print axioms problem13
#print axioms standard_iff
#print axioms extrap
#print axioms obstruction
#print axioms fence
#print axioms necessary
#print axioms zero_not_representable
#print axioms upper
#print axioms upper_rate
#print axioms sharp
#print axioms sharp_kappa
end P13

