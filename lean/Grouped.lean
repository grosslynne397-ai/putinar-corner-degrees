import Standard
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The grouped degree convention

A nonzero real sum of squares cannot lose its highest degree by cancellation.
Consequently, bounding the degree of each of the four grouped terms agrees
with bounding every generator times each individual square.
-/

noncomputable section
namespace P13

open MvPolynomial

/-- Truncate each generator times the entire sum of squares. -/
def Grouped (n : ℕ) (p : R) : Prop :=
  ∃ a b c d : List R,
    p = sumSq a + x * sumSq b + y * sumSq c + ball * sumSq d ∧
    (sumSq a).totalDegree ≤ n ∧ (x * sumSq b).totalDegree ≤ n ∧
    (y * sumSq c).totalDegree ≤ n ∧ (ball * sumSq d).totalDegree ≤ n

namespace Grouped

private lemma drop_top {m : ℕ} (hm : 0 < m) {p : R} (hp : p.totalDegree ≤ m) :
    (p - homogeneousComponent m p).totalDegree < m := by
  rw [totalDegree, Finset.sup_lt_iff hm]
  intro u hu
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hu
  by_cases h : u.degree = m
  · simp [h] at hu
  · have hu' : u ∈ p.support := mem_support_iff.mpr (by simpa [h] using hu)
    exact lt_of_le_of_ne ((le_totalDegree hu').trans hp) h

private lemma square_top {m : ℕ} (hm : 0 < m) {p : R} (hp : p.totalDegree ≤ m) :
    homogeneousComponent (2*m) (p^2) = (homogeneousComponent m p)^2 := by
  let h := homogeneousComponent m p
  have hh : h.IsHomogeneous m := homogeneousComponent_isHomogeneous m p
  have low : (p - h).totalDegree < m := drop_top hm hp
  have high : (p + h).totalDegree ≤ m :=
    (totalDegree_add _ _).trans (max_le hp hh.totalDegree_le)
  have deg : ((p - h) * (p + h)).totalDegree < 2*m := by
    have hmul := totalDegree_mul (p - h) (p + h)
    omega
  have hsq : (h^2).IsHomogeneous (2*m) := by
    rw [Nat.mul_comm]
    exact hh.pow 2
  rw [show p^2 = (p-h)*(p+h) + h^2 by ring, map_add,
    homogeneousComponent_eq_zero _ _ deg, homogeneousComponent_eq_self hsq, zero_add]

/-- Evaluate the top degree form at an arbitrary real point. Its value
bounds the square of each summand's top form. -/
private lemma leading_value {m : ℕ} (hm : 0 < m) (v : Fin 2 → ℝ)
    (a : List R) (ha : ∀ p ∈ a, p.totalDegree ≤ m) :
    0 ≤ eval v (homogeneousComponent (2*m) (sumSq a)) ∧
    ∀ p ∈ a, (eval v (homogeneousComponent m p))^2 ≤
      eval v (homogeneousComponent (2*m) (sumSq a)) := by
  induction a with
  | nil => simp [sumSq]
  | cons f fs ih =>
    obtain ⟨hn, hl⟩ := ih (fun p hp => ha p (List.mem_cons_of_mem _ hp))
    rw [sumSq, map_add, square_top hm (ha f List.mem_cons_self), map_add, map_pow]
    constructor
    · exact add_nonneg (sq_nonneg _) hn
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact le_add_of_nonneg_right hn
      · exact (hl p hp).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- In a real sum of squares every square has degree bounded by the whole sum,
with the convention that the total degree of zero is zero. -/
theorem term_degree {a : List R} {f : R} (hf : f ∈ a) :
    2*f.totalDegree ≤ (sumSq a).totalDegree := by
  classical
  by_contra! hbad
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image a.toFinset
    (fun p : R => p.totalDegree) ⟨f, List.mem_toFinset.mpr hf⟩
  have ha : ∀ q ∈ a, q.totalDegree ≤ p.totalDegree :=
    fun q hq => hmax q (List.mem_toFinset.mpr hq)
  have bound := ha f hf
  have hm : 0 < p.totalDegree := by omega
  have zero : homogeneousComponent (2*p.totalDegree) (sumSq a) = 0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  have top_zero : homogeneousComponent p.totalDegree p = 0 := by
    apply (homogeneousComponent_isHomogeneous p.totalDegree p).eq_zero_of_forall_eval_eq_zero
    intro v
    have hl := (leading_value hm v a ha).2 p (List.mem_toFinset.mp hp)
    rw [zero, map_zero] at hl
    exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))
  have hlt := drop_top hm (le_refl p.totalDegree)
  rw [top_zero, sub_zero] at hlt
  exact (lt_irrefl _) hlt

private lemma ball_deg : ball.totalDegree = 2 := by
  have dx : x.totalDegree = 1 := totalDegree_X _
  have dy : y.totalDegree = 1 := totalDegree_X _
  have h0 := totalDegree_pow x 2
  have h1 := totalDegree_pow y 2
  have h2 := totalDegree_sub (1:R) (x^2)
  have h3 := totalDegree_sub (1-x^2) (y^2)
  change ball.totalDegree ≤ _ at h3
  have h4 := term_degree (a := [x,y]) (f := x) List.mem_cons_self
  have eq : sumSq [x,y] = 1 - ball := by
    simp only [sumSq, ball]
    ring
  rw [eq] at h4
  have h5 := totalDegree_sub (1:R) ball
  rw [totalDegree_one] at h2 h5
  omega

/-- A vanishing group can be replaced by an empty list, even if the
truncation is smaller than the generator degree. -/
private lemma recover {n w : ℕ} {g : R} (hg : g ≠ 0) (dw : g.totalDegree = w)
    {a : List R} (ha : (g * sumSq a).totalDegree ≤ n) :
    ∃ b : List R, sumSq b = sumSq a ∧ Fits w n b := by
  by_cases hz : sumSq a = 0
  · exact ⟨[], by rw [hz, sumSq], by simp [Fits]⟩
  rw [totalDegree_mul_of_isDomain hg hz, dw] at ha
  refine ⟨a, rfl, ?_⟩
  intro f hf
  exact (Nat.add_le_add_left (term_degree hf) _).trans ha

private lemma combine {n w : ℕ} {g : R} (dw : g.totalDegree = w)
    {a : List R} (ha : Fits w n a) : (g * sumSq a).totalDegree ≤ n := by
  induction a with
  | nil => simp [sumSq]
  | cons p ps ih =>
    rw [sumSq, mul_add]
    apply (totalDegree_add _ _).trans
    refine max_le ?_ (ih (fun f hf => ha f (List.mem_cons_of_mem _ hf)))
    apply (totalDegree_mul _ _).trans
    rw [dw]
    exact (Nat.add_le_add_left (totalDegree_pow p 2) _).trans (ha p List.mem_cons_self)

theorem toStandard {n : ℕ} {p : R} (h : Grouped n p) : Standard n p := by
  obtain ⟨a,b,c,d,he,ha,hb,hc,hd⟩ := h
  have hball : ball ≠ 0 := by
    intro hz
    have h2 := ball_deg
    rw [hz, totalDegree_zero] at h2
    contradiction
  obtain ⟨u, eu, hu⟩ := recover (g := (1:R)) one_ne_zero totalDegree_one
    (a := a) (n := n) (by rwa [one_mul])
  obtain ⟨v, ev, hv⟩ := recover (g := x) (X_ne_zero _) (totalDegree_X _) hb
  obtain ⟨w, ew, hw⟩ := recover (g := y) (X_ne_zero _) (totalDegree_X _) hc
  obtain ⟨z, ez, hz⟩ := recover hball ball_deg hd
  exact ⟨u,v,w,z, by rwa [eu,ev,ew,ez], hu,hv,hw,hz⟩

theorem ofStandard {n : ℕ} {p : R} (h : Standard n p) : Grouped n p := by
  obtain ⟨a,b,c,d,he,ha,hb,hc,hd⟩ := h
  have h0 := combine (g := (1:R)) totalDegree_one ha
  rw [one_mul] at h0
  exact ⟨a,b,c,d, he,h0, combine (g := x) (totalDegree_X _) hb,
    combine (g := y) (totalDegree_X _) hc, combine ball_deg hd⟩

end Grouped

theorem grouped_iff {n : ℕ} {p : R} : Grouped n p ↔ Standard n p :=
  ⟨Grouped.toStandard, Grouped.ofStandard⟩

#print axioms grouped_iff

end P13

