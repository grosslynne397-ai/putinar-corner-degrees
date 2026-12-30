import Base
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite sums of squares and the proof-tree presentation

Each of the four lists indexes a finite family of polynomials. Lists allow an
empty sum and repeated summands. Bounds are imposed before addition, so
cancellation cannot conceal a term of degree above the allowed truncation.
-/

noncomputable section

namespace P13

open MvPolynomial

/-- The sum of the squares in a finite list. -/
def sumSq : List R → R
  | [] => 0
  | p :: ps => p^2 + sumSq ps

/-- Every square in the list respects the truncation after multiplication
by a generator of degree `w`. -/
def Fits (w n : ℕ) (ps : List R) : Prop :=
  ∀ p ∈ ps, w + 2*p.totalDegree ≤ n

/-- The usual four sums of squares on the quarter disk. The generator degrees
for 1, x, y and 1 - x² - y² are respectively 0, 1, 1 and 2. -/
def Standard (n : ℕ) (f : R) : Prop :=
  ∃ a b c d : List R,
    f = sumSq a + x * sumSq b + y * sumSq c + ball * sumSq d ∧
    Fits 0 n a ∧ Fits 1 n b ∧ Fits 1 n c ∧ Fits 2 n d

namespace Standard

private lemma append_eq (a b : List R) : sumSq (a ++ b) = sumSq a + sumSq b := by
  induction a with
  | nil => simp [sumSq]
  | cons p a ih => simp only [List.cons_append, sumSq, ih, add_assoc]

private lemma product_eq (a : List R) (q : R) :
    sumSq (a.map (fun p => p*q)) = sumSq a * q^2 := by
  induction a with
  | nil => simp [sumSq]
  | cons p a ih => simp only [List.map_cons, sumSq, ih, mul_pow, add_mul]

private lemma append_fits {w m n : ℕ} {a b : List R}
    (ha : Fits w m a) (hb : Fits w n b) : Fits w (max m n) (a ++ b) := by
  intro p h
  rcases List.mem_append.mp h with h | h
  · exact (ha p h).trans (le_max_left _ _)
  · exact (hb p h).trans (le_max_right _ _)

private lemma product_fits {w m : ℕ} {a : List R} (ha : Fits w m a) (q : R) :
    Fits w (m + 2*q.totalDegree) (a.map (fun p => p*q)) := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have h := ha r hr
  have hd := totalDegree_mul r q
  omega

private lemma add_cert {m n : ℕ} {f g : R} (hf : Standard m f) (hg : Standard n g) :
    Standard (max m n) (f + g) := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := hf
  obtain ⟨u, v, w, z, rfl, hu, hv, hw, hz⟩ := hg
  refine ⟨a ++ u, b ++ v, c ++ w, d ++ z, ?_, append_fits ha hu, append_fits hb hv,
    append_fits hc hw, append_fits hd hz⟩
  simp only [append_eq]
  ring

private lemma times_square {m : ℕ} {f : R} (hf : Standard m f) (q : R) :
    Standard (m + 2*q.totalDegree) (f*q^2) := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := hf
  refine ⟨a.map (fun p => p*q), b.map (fun p => p*q), c.map (fun p => p*q),
    d.map (fun p => p*q), ?_, product_fits ha q, product_fits hb q,
    product_fits hc q, product_fits hd q⟩
  simp only [product_eq]
  ring

private lemma times_scalar {n : ℕ} {f : R} (hf : Standard n f) (r : ℝ) (hr : 0 ≤ r) :
    Standard n (C r * f) := by
  have h := times_square hf (C (Real.sqrt r))
  rw [totalDegree_C, Nat.mul_zero, Nat.add_zero, ← map_pow, Real.sq_sqrt hr, mul_comm f] at h
  exact h

private lemma raise_bound {m n : ℕ} {f : R} (hf : Standard m f) (h : m ≤ n) :
    Standard n f := by
  obtain ⟨a, b, c, d, eq, ha, hb, hc, hd⟩ := hf
  exact ⟨a, b, c, d, eq, fun p hp => (ha p hp).trans h, fun p hp => (hb p hp).trans h,
    fun p hp => (hc p hp).trans h, fun p hp => (hd p hp).trans h⟩

theorem ofQM {n : ℕ} {f : R} (h : QM n f) : Standard n f := by
  induction h with
  | one =>
    refine ⟨[1], [], [], [], ?_⟩
    simp [sumSq, Fits, totalDegree_one]
  | x =>
    refine ⟨[], [1], [], [], ?_⟩
    simp [sumSq, Fits, totalDegree_one]
  | y =>
    refine ⟨[], [], [1], [], ?_⟩
    simp [sumSq, Fits, totalDegree_one]
  | ball =>
    refine ⟨[], [], [], [1], ?_⟩
    simp [sumSq, Fits, totalDegree_one]
  | add _ _ ih ik => exact add_cert ih ik
  | scale r hr _ ih => exact times_scalar ih r hr
  | mulSq _ q ih => exact times_square ih q
  | mono _ h ih => exact raise_bound ih h

private lemma add_same {n : ℕ} {f g : R} (hf : QM n f) (hg : QM n g) :
    QM n (f + g) := (hf.add hg).mono (by omega)

private lemma one_piece {m n : ℕ} {g : R} {a : List R} (hg : QM m g) (ha : Fits m n a) :
    QM n (g * sumSq a) := by
  induction a with
  | nil =>
    rw [sumSq, mul_zero]
    have h : QM 0 0 := by
      simpa only [map_zero, zero_mul] using QM.scale 0 le_rfl QM.one
    exact h.mono (Nat.zero_le _)
  | cons p ps ih =>
    rw [sumSq, mul_add]
    exact add_same ((hg.mulSq p).mono (ha p List.mem_cons_self))
      (ih (fun r hr => ha r (List.mem_cons_of_mem _ hr)))

theorem toQM {n : ℕ} {f : R} (h : Standard n f) : QM n f := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := h
  have h₀ := one_piece QM.one ha
  rw [one_mul] at h₀
  exact add_same (add_same (add_same h₀ (one_piece QM.x hb)) (one_piece QM.y hc))
    (one_piece QM.ball hd)

end Standard

theorem standard_iff {n : ℕ} {p : R} : Standard n p ↔ QM n p :=
  ⟨Standard.toQM, Standard.ofQM⟩

#print axioms standard_iff

end P13

