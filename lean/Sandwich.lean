import Rays
import Obstruction

/-! The quadratic jet extracted from a certificate.  A generator that is zero at
the corner is discarded. A square vanishing at the corner contributes a jet
of rank at most one. Only the three ray restrictions need to be stored. -/
noncomputable section
open Polynomial
namespace P13

theorem firstQuadrant {n : ℕ} {p : R} (h : QM n p)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : u^2+v^2 ≤ 1) :
    0 ≤ valAt u v p := by
  induction h with
  | one => simp
  | x => simpa using hu
  | y => simpa using hv
  | ball => simp only [ball,map_sub,map_one,map_pow,valAt_x,valAt_y]; linarith
  | add _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
  | scale c h _ ih => rw [map_mul,valAt_C]; exact mul_nonneg h ih
  | mulSq _ r ih => rw [map_mul,map_pow]; exact mul_nonneg ih (sq_nonneg _)
  | mono _ _ ih => exact ih

theorem corner {n : ℕ} {p : R} (h : QM n p) : 0 ≤ valAt 0 0 p :=
  firstQuadrant h le_rfl le_rfl (by norm_num)

def Piece (p : R) (n : ℕ) (u v : ℝ) (q : ℝ[X]) : Prop :=
  q.natDegree ≤ n ∧
  ∀ s : ℝ, 0 < s → s ≤ 1/100 →
    0 ≤ s^2*q.eval s ∧ s^2*q.eval s ≤ valAt (u*s) (v*s) p

def Fence (n : ℕ) (p : R) : Prop :=
  ∃ a b c : ℝ[X], Piece p n 1 0 a ∧ Piece p n 0 1 b ∧ Piece p n 1 1 c ∧
    c.eval 0 ≤ 2*a.eval 0 + 2*b.eval 0 ∧
    ∀ s : ℝ, s < 0 → valAt s s p ≤ s^2*c.eval s

variable {m n : ℕ} {u v : ℝ} {p q : R} {a b : ℝ[X]}

lemma Piece.mono (h : Piece p m u v a) (le : m ≤ n) : Piece p n u v a :=
  ⟨h.1.trans le,h.2⟩

lemma Piece.add (h : Piece p m u v a) (g : Piece q n u v b) :
    Piece (p+q) (max m n) u v (a+b) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max h.1 g.1), ?_⟩
  intro s hs h1
  obtain ⟨a1,a2⟩ := h.2 s hs h1
  obtain ⟨b1,b2⟩ := g.2 s hs h1
  rw [eval_add,mul_add,map_add]
  exact ⟨add_nonneg a1 b1,add_le_add a2 b2⟩

lemma Piece.scale (h : Piece p n u v a) (d : ℝ) (hd : 0 ≤ d) :
    Piece (MvPolynomial.C d * p) n u v (C d * a) := by
  refine ⟨(natDegree_C_mul_le _ _).trans h.1, ?_⟩
  intro s hs h1
  obtain ⟨a1,a2⟩ := h.2 s hs h1
  rw [eval_mul,eval_C,map_mul,valAt_C,mul_left_comm]
  exact ⟨mul_nonneg hd a1,mul_le_mul_of_nonneg_left a2 hd⟩

def times (a : ℝ[X]) (q : R) (u v : ℝ) := a * (ray q u v)^2

lemma Piece.timesSq (h : Piece p m u v a) (q : R) :
    Piece (p*q^2) (m+2*q.totalDegree) u v (times a q u v) := by
  have d : ((ray q u v)^2).natDegree ≤ 2*q.totalDegree :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (ray_deg q u v))
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add h.1 d), ?_⟩
  intro s hs h1
  obtain ⟨a1,a2⟩ := h.2 s hs h1
  rw [times,eval_mul,eval_pow,ray_eval,map_mul,map_pow,← mul_assoc]
  exact ⟨mul_nonneg a1 (sq_nonneg _),mul_le_mul_of_nonneg_right a2 (sq_nonneg _)⟩

def cut (p q : R) (u v : ℝ) := ray p u v * (ray q u v).divX^2

lemma cut_eval (p q : R) (u v : ℝ) (hz : valAt 0 0 q = 0) (s : ℝ) :
    s^2 * (cut p q u v).eval s = valAt (u*s) (v*s) (p*q^2) := by
  have h := eval_step (ray q u v) s
  rw [ray_eval, mul_zero,mul_zero,hz,add_zero,ray_eval] at h
  rw [cut,eval_mul,eval_pow,ray_eval,map_mul,map_pow,← h]
  ring

lemma cut_piece (h : QM m p) (hz : valAt 0 0 q = 0)
    (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) :
    Piece (p*q^2) (m+2*q.totalDegree) u v (cut p q u v) := by
  have hd : p.totalDegree ≤ m := by
    clear hu hv hz
    induction h with
    | one => simp
    | x => simp [x]
    | y => simp [y]
    | ball =>
      unfold ball
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_sub _ _).trans
        apply max_le
        · simp
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [x])
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [y])
    | add _ _ h1 h2 => exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max h1 h2)
    | scale _ _ _ ih => exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using ih)
    | mulSq _ r ih =>
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ih (MvPolynomial.totalDegree_pow _ _))
    | mono _ l ih => exact ih.trans l
  have d : ((ray q u v).divX^2).natDegree ≤ 2*q.totalDegree :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_divX_le.trans (ray_deg q u v)))
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add ((ray_deg p u v).trans hd) d), ?_⟩
  intro s hs h1
  rw [cut_eval p q _ _ hz]
  refine ⟨firstQuadrant (h.mulSq q) ?_ ?_ ?_,le_rfl⟩
  · rcases hu with rfl | rfl <;> simp [hs.le]
  · rcases hv with rfl | rfl <;> simp [hs.le]
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num [abs_of_pos hs] <;> nlinarith

theorem fence (h : QM n p) (hz : valAt 0 0 p = 0) : Fence n p := by
  induction h with
  | one => simp at hz
  | x =>
    refine ⟨0,0,0,?_,?_,?_,?_,?_⟩ <;> simp [Piece] <;> intros <;> linarith
  | y =>
    refine ⟨0,0,0,?_,?_,?_,?_,?_⟩ <;> simp [Piece] <;> intros <;> linarith
  | ball => simp [ball] at hz
  | add hp hq ih ig =>
    rw [map_add] at hz
    obtain ⟨a,b,c,ha,hb,hc,hz1,hn1⟩ := ih (by linarith [corner hp,corner hq])
    obtain ⟨d,e,f,hd,he,hf,hz2,hn2⟩ := ig (by linarith [corner hp,corner hq])
    refine ⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,?_,?_⟩
    · simp only [eval_add]; linarith
    · intro s hs
      rw [map_add,eval_add,mul_add]
      exact add_le_add (hn1 s hs) (hn2 s hs)
  | @scale m p d hd hp ih =>
    rw [map_mul,valAt_C] at hz
    rcases mul_eq_zero.mp hz with rfl | h0
    · refine ⟨0,0,0,?_,?_,?_,?_,?_⟩ <;> simp [Piece]
    obtain ⟨a,b,c,ha,hb,hc,hl,hn⟩ := ih h0
    refine ⟨C d*a,C d*b,C d*c,ha.scale d hd,hb.scale d hd,hc.scale d hd,?_,?_⟩
    · simp only [eval_mul,eval_C]; linarith only [mul_le_mul_of_nonneg_left hl hd]
    · intro s hs
      rw [map_mul,valAt_C,eval_mul,eval_C,mul_left_comm (s^2)]
      exact mul_le_mul_of_nonneg_left (hn s hs) hd
  | @mulSq m p hp q ih =>
    rw [map_mul,map_pow] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · obtain ⟨a,b,c,ha,hb,hc,hl,hn⟩ := ih h0
      refine ⟨_,_,_,ha.timesSq q,hb.timesSq q,hc.timesSq q,?_,?_⟩
      · simp only [times, eval_mul,eval_pow,ray_eval,mul_zero]
        linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (valAt 0 0 q))]
      · intro s hs
        simp only [times,eval_mul,eval_pow,ray_eval,one_mul,map_mul,map_pow]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hn s hs) (sq_nonneg _)
    · have hq : valAt 0 0 q = 0 := sq_eq_zero_iff.mp h0
      refine ⟨cut p q 1 0,cut p q 0 1,cut p q 1 1,cut_piece hp hq (by simp) (by simp),
        cut_piece hp hq (by simp) (by simp),cut_piece hp hq (by simp) (by simp),?_,?_⟩
      · have e0 (u v : ℝ) : (ray q u v).divX.eval 0 = (ray q u v).coeff 1 := by
          rw [← coeff_zero_eq_eval_zero, coeff_divX]
        simp only [cut,eval_mul,eval_pow,ray_eval,mul_zero,e0,ray_linear]
        linarith only [mul_nonneg (corner hp) (sq_nonneg ((ray q 1 0).coeff 1 - (ray q 0 1).coeff 1))]
      · intro s hs
        rw [cut_eval p q _ _ hq,one_mul]
  | mono h l ih =>
    obtain ⟨a,b,c,ha,hb,hc,hl,hn⟩ := ih hz
    exact ⟨a,b,c,ha.mono l,hb.mono l,hc.mono l,hl,hn⟩

theorem lower {n : ℕ} {e : ℝ} (hn : 1 ≤ n) (h : QM n (obj e)) :
    1 < 10240000 * (n : ℝ)^2 * e := by
  obtain ⟨a,b,c,ha,hb,hc,hjet,hneg⟩ := fence h (by simp [obj])
  apply obstruction hn a b c ha.1 hb.1 hc.1 hjet
  · intro s hs hu
    simpa [obj] using ha.2 s hs hu
  · intro s hs hu
    simpa [obj] using hb.2 s hs hu
  · intro s hs hu
    obtain ⟨l,u⟩ := hc.2 s hs hu
    simp only [obj,map_add,map_mul,map_pow,valAt_x,valAt_y,valAt_C,one_mul] at u
    exact ⟨l,by linarith⟩
  · intro s hs
    have u := hneg s hs
    simp only [obj,map_add,map_mul,map_pow,valAt_x,valAt_y,valAt_C] at u
    linarith
end P13
