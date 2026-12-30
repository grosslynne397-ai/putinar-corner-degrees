import HDTools
import CubeRateCore
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Pulling constant-margin cube certificates back along a polynomial map

The input to the bridge is stated separately as CubeRate. The degree is that
of a complete SOS multiplier times its generator, as in the box theorem of
Blomenhofer et al., arXiv:2610.24638.
-/

noncomputable section
namespace HD
open MvPolynomial

namespace Cube
variable {ι κ : Type} {n m : ℕ}

/-- Components of degree at most d pull back to degree at most D*d if
each substituted coordinate has degree at most D. -/
theorem comp_deg (z : κ → Poly ι) (p : Poly κ) {D : ℕ}
    (hz : ∀ i, (z i).totalDegree ≤ D) :
    (eval₂Hom C z p).totalDegree ≤ p.totalDegree*D := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i hi
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  have h := Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree hi)
  apply le_trans _ h
  unfold Finsupp.prod Finsupp.sum
  rw [Finset.sum_mul]
  apply (totalDegree_finsetProd _ _).trans
  exact Finset.sum_le_sum (fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hz j)))

private lemma drop_top {r : ℕ} (hr : 0 < r) {p : Poly ι} (hp : p.totalDegree ≤ r) :
    (p - homogeneousComponent r p).totalDegree < r := by
  classical
  rw [totalDegree, Finset.sup_lt_iff hr]
  intro u hu
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hu
  by_cases h : u.degree = r
  · simp [h] at hu
  · have hu' : u ∈ p.support := mem_support_iff.mpr (by simpa [h] using hu)
    exact lt_of_le_of_ne ((le_totalDegree hu').trans hp) h

private lemma square_top {r : ℕ} (hr : 0 < r) {p : Poly ι} (hp : p.totalDegree ≤ r) :
    homogeneousComponent (2*r) (p^2) = (homogeneousComponent r p)^2 := by
  let h := homogeneousComponent r p
  have hh : h.IsHomogeneous r := homogeneousComponent_isHomogeneous r p
  have low : (p - h).totalDegree < r := drop_top hr hp
  have high : (p + h).totalDegree ≤ r :=
    (totalDegree_add _ _).trans (max_le hp hh.totalDegree_le)
  have deg : ((p - h) * (p + h)).totalDegree < 2*r := by
    have hmul := totalDegree_mul (p - h) (p + h)
    omega
  have hsq : (h^2).IsHomogeneous (2*r) := by
    rw [Nat.mul_comm]
    exact hh.pow 2
  rw [show p^2 = (p-h)*(p+h) + h^2 by ring, map_add,
    homogeneousComponent_eq_zero _ _ deg, homogeneousComponent_eq_self hsq, zero_add]

/-- No cancellation of the leading form among real squares. -/
theorem term_bound (q : Fin m → Poly ι) (i : Fin m) :
    2*(q i).totalDegree ≤ (∑ j, (q j)^2).totalDegree := by
  classical
  by_contra! hbad
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun a => (q a).totalDegree) ⟨i, Finset.mem_univ i⟩
  have hdeg (r : Fin m) : (q r).totalDegree ≤ (q j).totalDegree :=
    hmax r (Finset.mem_univ r)
  have bound := hdeg i
  have hm : 0 < (q j).totalDegree := by omega
  have zero : homogeneousComponent (2*(q j).totalDegree) (∑ r, (q r)^2) = 0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  rw [map_sum] at zero
  have top_zero : homogeneousComponent (q j).totalDegree (q j) = 0 := by
    apply (homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
    intro v
    have h := congrArg (eval v) zero
    rw [map_sum,map_zero] at h
    let f := fun r : Fin m => eval v (homogeneousComponent (2*(q j).totalDegree) ((q r)^2))
    have hpos (r : Fin m) (_ : r ∈ Finset.univ) : 0 ≤ f r := by
      unfold f
      rw [square_top hm (hdeg r),map_pow]
      exact sq_nonneg _
    have hl := Finset.single_le_sum (f:=f) hpos hj
    unfold f at hl
    rw [h, square_top hm (hdeg j), map_pow] at hl
    exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))
  have hlt := drop_top hm (le_refl (q j).totalDegree)
  rw [top_zero,sub_zero] at hlt
  exact (lt_irrefl _) hlt

private theorem substTerm {G : Set (Poly ι)} (z : Fin n → Poly ι)
    {d b D : ℕ} (hz : ∀ i, (z i).totalDegree ≤ D)
    {s p : Poly (Fin n)} (hs : CubeSOS s)
    (hd : (s*p).totalDegree ≤ d) (hp : Cert G b (eval₂Hom C z p)) :
    Cert G (b + d*D) (eval₂Hom C z (s*p)) := by
  by_cases he : s*p = 0
  · rw [he,map_zero]
    exact Cert.zero
  have hs' : s ≠ 0 := fun h => he (by rw [h,zero_mul])
  have hp' : p ≠ 0 := fun h => he (by rw [h,mul_zero])
  rw [totalDegree_mul_of_isDomain hs' hp'] at hd
  obtain ⟨l,q,rfl⟩ := hs
  rw [map_mul,map_sum,Finset.sum_mul]
  apply Cert.all
  intro i
  rw [map_pow,mul_comm (_^2) _]
  apply (hp.mulSq _).mono
  apply Nat.add_le_add (le_refl b)
  have ht := term_bound q i
  calc
    _ ≤ 2*((q i).totalDegree*D) :=
      Nat.mul_le_mul_left _ (comp_deg z (q i) hz)
    _ ≤ d*D := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right D (by omega)

theorem substCert {G : Set (Poly ι)} (z : Fin n → Poly ι)
    {d b D : ℕ} (hz : ∀ i, (z i).totalDegree ≤ D)
    (hb : ∀ i, Cert G b (1-(z i)^2)) {p : Poly (Fin n)}
    (hp : CubeCert n d p) : Cert G (b + d*D) (eval₂Hom C z p) := by
  obtain ⟨s₀,s,hs₀,hs,hd₀,hd,rfl⟩ := hp
  rw [map_add,map_sum]
  apply Cert.plus
  · have h1 : Cert G b (eval₂Hom C z 1) := by rw [map_one]; exact Cert.one.mono (Nat.zero_le _)
    have hr := substTerm z hz hs₀ (d:=d) (by rwa [mul_one]) h1
    rwa [mul_one] at hr
  · apply Cert.all
    intro i
    exact substTerm z hz (hs i) (hd i) (by
      rw [map_sub,map_one,map_pow,eval₂Hom_X']
      exact hb i)

private lemma generator {G : Set (Poly ι)} {p : Poly ι}
    (hp : InMod G p) (hm : InMod G (1-p)) :
    InMod G (1-(2*p-1)^2) := by
  obtain ⟨d,hd⟩ := (hp.mulSq (1-p)).plus (hm.mulSq p)
  refine ⟨d,?_⟩
  rw [show 1-(2*p-1)^2 = C (4:ℝ)*(p*(1-p)^2 + (1-p)*p^2) by rw [map_ofNat]; ring]
  exact Cert.scale _ (by norm_num) hd

private lemma half (p : Poly ι) :
    C ((1:ℝ)/2) * (2*p-1+1) = p := by
  have h : (C ((1:ℝ)/2) : Poly ι) * 2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (C : ℝ →+* Poly ι) (show (1:ℝ)/2 * 2 = 1 by norm_num)
  rw [sub_add_cancel,← mul_assoc,h,one_mul]

theorem cubePull (rate : CubeRate n) {G : Set (Poly ι)} (u : Fin n → Poly ι)
    (hu : ∀ i, InMod G (u i)) (hu' : ∀ i, InMod G (1-u i))
    (p : Poly (Fin n))
    (hp : ∀ v : Fin n → ℝ, (∀ i, -1 ≤ v i ∧ v i ≤ 1) → 0 ≤ eval v p) :
    ∃ L : ℕ, ∀ N : ℕ, 1 ≤ N →
      Cert G (L*N) (eval₂Hom C (fun i => 2*u i-1) p+C (1/(N:ℝ)^4)) := by
  classical
  let z (i : Fin n) := 2*u i-1
  have gen (i : Fin n) : InMod G (1-(z i)^2) := generator (hu i) (hu' i)
  choose m hm using gen
  let b := Finset.univ.sup m
  let D := Finset.univ.sup fun i => (z i).totalDegree
  have hb (i : Fin n) : Cert G b (1-(z i)^2) :=
    (hm i).mono (Finset.le_sup (f:=m) (Finset.mem_univ _))
  have hz (i : Fin n) : (z i).totalDegree ≤ D :=
    Finset.le_sup (f:=fun i => (z i).totalDegree) (Finset.mem_univ _)
  obtain ⟨l,hl⟩ := rate p hp
  refine ⟨b+l*D,fun N hN => ?_⟩
  have w := substCert z hz hb (hl N hN)
  rw [map_add,eval₂Hom_C] at w
  apply w.mono
  rw [Nat.add_mul, Nat.mul_assoc l N D, Nat.mul_comm N D, ← Nat.mul_assoc]
  exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left b hN) le_rfl

end Cube

theorem cubeSubst {n : ℕ} (rate : CubeRate n) {ι : Type} {G : Set (Poly ι)}
    (u : Fin n → Poly ι) (hu : ∀ i, InMod G (u i)) (hu' : ∀ i, InMod G (1-u i))
    (A : Fin n → Fin n → ℝ)
    (cop : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, A i j * v i * v j) :
    ∃ L : ℕ, ∀ N : ℕ, 1 ≤ N →
      Cert G (L*N) ((∑ i, ∑ j, C (A i j) * u i * u j) + C (1/(N:ℝ)^4)) := by
  let y (i : Fin n) : Poly (Fin n) := C ((1:ℝ)/2) * (X i+1)
  let p : Poly (Fin n) := ∑ i, ∑ j, C (A i j) * y i * y j
  have hp (v : Fin n → ℝ) (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1) : 0 ≤ eval v p := by
    simp only [p,map_sum,map_mul,eval_C]
    apply cop (fun i => eval v (y i))
    intro i
    simp only [y,map_mul,map_add,eval_C,eval_X,map_one]
    linarith only [(hv i).1]
  have h := Cube.cubePull rate u hu hu' p hp
  simpa only [p,y,map_sum,map_mul,map_add,map_one,eval₂Hom_C,eval₂Hom_X',Cube.half] using h

#print axioms Cube.term_bound
#print axioms Cube.comp_deg
#print axioms Cube.substCert
#print axioms cubeSubst
end HD

