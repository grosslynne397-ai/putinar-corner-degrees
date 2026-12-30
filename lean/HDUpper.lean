import HDTransfer
import CubeBridge
import Mathlib.Analysis.Real.Sqrt

/-!
# Joint dependence on the constant and linear lifts

The only external rate statement in this reduction is the constant-margin
cube bound. All scaling, degree bookkeeping and rounding are explicit.
-/

noncomputable section
namespace HD
open MvPolynomial

namespace Joint

private theorem choose_scale {e δ c : ℝ} (hc : 0 < c)
    (_he : 0 ≤ e) (hδ : 0 ≤ δ) (hp : 0 < e+δ) (he1 : e ≤ 1) (hδ1 : δ ≤ 1) :
    ∃ k : ℕ, 2*(1+c) ≤ (2:ℝ)^(2*k)*(e+Real.sqrt δ) ∧
      (2:ℝ)^(2*k)*(e+Real.sqrt δ) ≤ 8*(1+c) := by
  have hs := Real.sqrt_nonneg δ
  have hs2 := Real.sq_sqrt hδ
  have hs1 : Real.sqrt δ ≤ 1 := by nlinarith
  have hr : 0 < e+Real.sqrt δ := by
    have : δ ≤ Real.sqrt δ := by nlinarith
    linarith
  have hi : 1 ≤ 2*(1+c)/(e+Real.sqrt δ) := by rw [le_div_iff₀ hr]; linarith
  obtain ⟨k,lo,hi'⟩ := exists_nat_pow_near hi (show (1:ℝ) < 2^2 by norm_num)
  refine ⟨k+1,?_,?_⟩
  · rw [pow_mul]; exact ((div_lt_iff₀ hr).mp hi').le
  · rw [pow_mul,pow_succ]
    linarith only [(le_div_iff₀ hr).mp lo]

private theorem split_scale {e δ c a B M : ℝ} (hm : 0 < M) (hB : 1 ≤ B)
    (he : 0 ≤ e) (hδ : 0 ≤ δ) (ha : a*M = 1)
    (hp : 2*(1+c) ≤ M*(e+Real.sqrt δ)) (hc : 0 < c) :
    c*a ≤ e*B ∨ a^2 ≤ δ := by
  by_cases h : Real.sqrt δ ≤ e
  · left
    apply le_trans _ (le_mul_of_one_le_right he hB)
    apply le_of_mul_le_mul_right _ hm
    rw [mul_assoc,ha,mul_one]
    linarith only [mul_le_mul_of_nonneg_left h hm.le,hp]
  right
  have ha' : 0 < a := pos_of_mul_pos_left (by rw [ha]; norm_num : 0 < a*M) hm.le
  have ha'' : a ≤ Real.sqrt δ := by
    apply le_of_mul_le_mul_right _ hm
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hm.le,hp,hc]
  exact (pow_le_pow_left₀ ha'.le ha'' 2).trans (Real.sq_sqrt hδ).le

variable {ι : Type} {n : ℕ} {G : Set (Poly ι)}

private theorem normalized (rate : CubeRate n) (arch : Bounded G)
    (u : Fin n → Poly ι) (hu : ∀ i, InMod G (u i)) (hcpt : InMod G (1-total u))
    (B : ℝ) (hB : 1 ≤ B) (A : Fin n → Fin n → ℝ)
    (cop : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, A i j * v i * v j) :
    ∃ K : ℝ, 0 < K ∧ ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e ≤ 1 → δ ≤ 1 →
      ∃ d : ℕ, Cert G d ((∑ i, ∑ j, C (A i j)*u i*u j) + C (e*B)*total u + C δ) ∧
        (d:ℝ)^2*(e+Real.sqrt δ) ≤ K := by
  let p := ∑ i, ∑ j, C (A i j)*u i*u j
  have hu' (i : Fin n) : InMod G (1-u i) := by
    rw [show 1-u i = (1-total u)+(total u-u i) by ring]
    exact hcpt.plus (except u i hu)
  obtain ⟨m,hm⟩ := cubeSubst rate u hu hu' A cop
  have hmaj : Majorizes G (mass u) p := majorize arch u (fun i j => C (A i j))
  obtain ⟨c,hc,l,hl⟩ := transfer hu hcpt hmaj
  obtain ⟨b,hb⟩ := (show InMod G (total u) from InMod.all hu)
  let L := m+l+b+1
  have hpL : 0 < L := Nat.succ_pos _
  refine ⟨(L:ℝ)^2*(8*(1+c)),by positivity,?_⟩
  intro e δ he hd hpos he1 hd1
  obtain ⟨k,hmin,hmax⟩ := choose_scale hc he hd hpos he1 hd1
  let N := (2:ℕ)^k
  let M := (2:ℝ)^(2*k)
  let a := 1/M
  have hn : 1 ≤ N := Nat.one_le_pow k 2 (by decide)
  have hM : 0 < M := by unfold M; positivity
  have ha : a*M = 1 := one_div_mul_cancel hM.ne'
  have ha2 : a^2 = 1/(N:ℝ)^4 := by
    unfold a M N
    rw [div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul]
    rw [show 2*k*2=k*4 by omega]
  have hcert : Cert G (m*N) (p+C (a^2)) := by
    rw [ha2]
    exact hm N hn
  have hdeg : m*N+l*N ≤ L*N := by
    unfold L
    simp only [Nat.add_mul]
    omega
  have hbd : b ≤ L*N := by
    have haux := Nat.mul_le_mul_left b hn
    unfold L
    simp only [Nat.add_mul]
    omega
  refine ⟨L*N,?_,?_⟩
  · rcases split_scale hM hB he hd ha hmin hc with h | h
    · exact Cert.plus ((hl k a (e*B) (m*N) ha h hcert).mono hdeg) (Cert.const hd)
    · have base : Cert G (L*N) (p+C (a^2)) := hcert.mono (by omega)
      have xtra := Cert.scale (e*B) (mul_nonneg he (by linarith)) (hb.mono hbd)
      have z := Cert.plus (Cert.plus base xtra) (Cert.const (sub_nonneg.mpr h))
      change Cert G (L*N) (p+C (e*B)*total u+C δ)
      convert z using 1
      rw [map_sub]
      ring
  · calc
      _ = (L:ℝ)^2*((2:ℝ)^(2*k)*(e+Real.sqrt δ)) := by
        unfold N
        rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,
          Nat.mul_comm k 2,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (sq_nonneg _)

end Joint

theorem upperPair {ι : Type} {n : ℕ} {G : Set (Poly ι)} (rate : CubeRate n)
    (arch : Bounded G) (u : Fin n → Poly ι) (hu : ∀ i, InMod G (u i))
    (A : Fin n → Fin n → ℝ)
    (cop : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, A i j * v i * v j) :
    ∃ K : ℝ, 0 < K ∧ ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e ≤ 1 → δ ≤ 1 →
      ∃ d : ℕ, Cert G d ((∑ i, ∑ j, C (A i j)*u i*u j) + C e*total u + C δ) ∧
        (d:ℝ)^2*(e+Real.sqrt δ) ≤ K := by
  obtain ⟨B,hB,hc⟩ := arch (total u)
  let L := B+1
  have hL : 1 ≤ L := by unfold L; linarith
  have hL' : 0 < L := by linarith
  let v := fun i => C (1/L)*u i
  let A' := fun i j => L^2*A i j
  have hv (i : Fin n) : InMod G (v i) := InMod.scale _ (by positivity) (hu i)
  have hcL : (C (1/L) : Poly ι)*C L = 1 := by
    rw [← map_mul,one_div_mul_cancel hL'.ne',map_one]
  have hvm (i : Fin n) : C L*v i = u i := by
    unfold v
    rw [← mul_assoc,mul_comm (C L),hcL,one_mul]
  have htotal : C L*total v = total u := by
    unfold total
    rw [Finset.mul_sum]
    simp only [hvm]
  have h1 : InMod G (C L-total u) := by
    unfold L
    rw [map_add,show C B + C 1 - total u = C B-total u+C 1 by ring]
    exact hc.plus (InMod.const zero_le_one)
  have hct : InMod G (1-total v) := by
    convert InMod.scale (1/L) (by positivity) h1 using 1
    rw [mul_sub,hcL,← htotal,← mul_assoc,hcL,one_mul]
  have cop' (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
      0 ≤ ∑ i, ∑ j, A' i j * w i * w j := by
    simpa only [A',Finset.mul_sum,mul_assoc] using mul_nonneg (sq_nonneg L) (cop w hw)
  have hval : (∑ i, ∑ j, C (A' i j)*v i*v j) = ∑ i, ∑ j, C (A i j)*u i*u j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold A'
    rw [map_mul, map_pow,← hvm i,← hvm j]
    ring
  obtain ⟨K,hK,h⟩ := Joint.normalized rate arch v hv hct L hL A' cop'
  refine ⟨K,hK,fun e δ he hd hp he1 hd1 => ?_⟩
  have step := h e δ he hd hp he1 hd1
  rw [hval,map_mul C e L, mul_assoc (C e) (C L) (total v), htotal] at step
  exact step

#print axioms upperPair
end HD

