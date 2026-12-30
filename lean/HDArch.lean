import HDTools

/-!
# The Archimedean condition

Starting with a ball witness, construct a bound for the square of every
polynomial. The proof uses the actual module operations rather than the
existence of feasible points, and the witness radius may have either sign.
-/

noncomputable section
namespace HD
open MvPolynomial

variable {ι : Type} {G : Set (Poly ι)} {p q : Poly ι}

private def SquareBound (G : Set (Poly ι)) (p : Poly ι) : Prop :=
  ∃ b : ℝ, 0 < b ∧ InMod G (C b - p^2)

private lemma SquareBound.const (c : ℝ) : SquareBound G (C c) := by
  refine ⟨c^2+1,by positivity,?_⟩
  rw [map_add,map_pow,add_sub_cancel_left]
  exact InMod.const zero_le_one

private lemma SquareBound.add (hp : SquareBound G p) (hq : SquareBound G q) :
    SquareBound G (p+q) := by
  obtain ⟨a,ha,h⟩ := hp
  obtain ⟨b,hb,g⟩ := hq
  refine ⟨2*(a+b),by positivity,?_⟩
  have t := (InMod.scale 2 (by norm_num) (h.plus g)).plus (InMod.square (p-q))
  convert t using 1
  rw [map_mul,map_add,map_ofNat]
  ring

private lemma SquareBound.mul (hp : SquareBound G p) (hq : SquareBound G q) :
    SquareBound G (p*q) := by
  obtain ⟨a,ha,h⟩ := hp
  obtain ⟨b,hb,g⟩ := hq
  refine ⟨a*b,mul_pos ha hb,?_⟩
  convert (InMod.scale a ha.le g).plus (h.mulSq q) using 1
  rw [map_mul]
  ring

private lemma SquareBound.upper (h : SquareBound G p) :
    ∃ b : ℝ, 0 < b ∧ InMod G (C b - p) := by
  obtain ⟨a,ha,hp⟩ := h
  have hb : 0 < a+1 := by positivity
  have half : (C ((1:ℝ)/2) : Poly ι)*2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (C : ℝ →+* Poly ι) (show (1:ℝ)/2 * 2 = 1 by norm_num)
  have u := (hp.plus (InMod.square (p-1))).plus (InMod.const hb.le)
  refine ⟨a+1,hb,?_⟩
  have he : C (a+1)-p = C (1/2 : ℝ)*((C a-p^2)+(p-1)^2+C (a+1)) := by
    calc
      _ = C (1/2 : ℝ)*2*(C (a+1)-p) := by rw [half,one_mul]
      _ = _ := by rw [map_add,map_one]; ring
  rw [he]
  exact InMod.scale (1/2) (by norm_num) u

variable [Fintype ι]

theorem bounded_of_ball (h : ∃ N : ℝ, InMod G (C N - ∑ i : ι, (X i)^2)) :
    Bounded G := by
  obtain ⟨N,hN⟩ := h
  let b := |N|+1
  have hb : 0 < b := by unfold b; positivity
  have hdiff : 0 ≤ b-N := by unfold b; linarith [le_abs_self N]
  have hv (j : ι) : SquareBound G (X j) := by
    have he : InMod G ((∑ i : ι,(X i)^2) - (X j)^2) :=
      except (fun i : ι => (X i)^2) j (fun _ => InMod.square _)
    refine ⟨b,hb,?_⟩
    convert (hN.plus he).plus (InMod.const hdiff) using 1
    rw [map_sub]
    ring
  intro f
  apply SquareBound.upper
  induction f using MvPolynomial.induction_on with
  | C c => exact SquareBound.const c
  | add p q a b => exact a.add b
  | mul_X p i a => exact a.mul (hv i)

theorem bounded_iff_ball :
    Bounded G ↔ ∃ N : ℝ, InMod G (C N - ∑ i : ι, (X i)^2) := by
  refine ⟨?_,bounded_of_ball⟩
  intro h
  obtain ⟨N,_,hN⟩ := h (∑ i : ι, (X i)^2)
  exact ⟨N,hN⟩

#print axioms bounded_of_ball
#print axioms bounded_iff_ball

end HD

