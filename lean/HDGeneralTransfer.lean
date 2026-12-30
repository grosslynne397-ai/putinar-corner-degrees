import HDTransfer
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-!
# Transfer at arbitrary scales

The finite-coordinate ideal square has a double-sum normal form. Rounding
down to a dyadic scale costs a factor of at most four in the perturbation
threshold, since a nonnegative constant may always be added to a certificate.
-/

noncomputable section
namespace HD
open MvPolynomial
open scoped Pointwise

variable {ι κ : Type} [Fintype κ] {G : Set (Poly ι)} {p : Poly ι}

theorem mem_ideal_sq_iff (u : κ → Poly ι) (p : Poly ι) :
    p ∈ (Ideal.span (Set.range u))^2 ↔
      ∃ w : κ → κ → Poly ι, p = ∑ i, ∑ j, w i j * u i * u j := by
  let v : κ × κ → Poly ι := fun q => u q.1 * u q.2
  have hr : Set.range u * Set.range u = Set.range v := by
    ext z
    rw [Set.mem_mul]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  rw [pow_two,Ideal.span_mul_span,hr,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨fun i j => w (i,j),?_⟩
    rw [Fintype.sum_prod_type]
    simp only [v,mul_assoc]
  · rintro ⟨w,rfl⟩
    refine ⟨fun q => w q.1 q.2,?_⟩
    rw [Fintype.sum_prod_type]
    simp only [v,mul_assoc]

theorem transferAll {u : κ → Poly ι} (hu : ∀ i, InMod G (u i))
    (hcpt : InMod G (1-total u)) (hpm : Majorizes G (mass u) p) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ (N : ℕ) (e : ℝ) (d : ℕ),
      1 ≤ N → c/(N:ℝ)^2 ≤ e → Cert G d (p+C (1/(N:ℝ)^4)) →
      Cert G (d+L*N) (p+C e*total u) := by
  obtain ⟨c,hc,L,H⟩ := transfer hu hcpt hpm
  refine ⟨4*c,by positivity,L,?_⟩
  intro N e d hn he hp
  let k := Nat.log 2 N
  have lo : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hi : N < 2 * 2^k := by
    have aux := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rwa [pow_succ, Nat.mul_comm] at aux
  let M := (2:ℝ)^k
  have lo' : M ≤ (N:ℝ) := by unfold M; exact_mod_cast lo
  have hi' : (N:ℝ) ≤ 2 * M := by unfold M; exact_mod_cast hi.le
  have hM : 0 < M := by unfold M; positivity
  let a := 1/M^2
  have hpow : a * (2:ℝ)^(2*k) = 1 := by
    rw [Nat.mul_comm 2 k, pow_mul]
    exact one_div_mul_cancel (pow_ne_zero 2 hM.ne')
  have hca : c*a ≤ e := by
    apply le_trans _ he
    unfold a
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg N) hi' 2
    linarith only [mul_le_mul_of_nonneg_left hs hc.le]
  have h0 : 1/(N:ℝ)^4 ≤ a^2 := by
    unfold a
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hM.le lo' 4)
  have hd : Cert G d (p+C (a^2)) := by
    have z := hp.plus (Cert.const (sub_nonneg.mpr h0))
    rw [map_sub] at z
    convert z using 1
    ring
  exact (H k a e d hpow hca hd).mono (Nat.add_le_add le_rfl (Nat.mul_le_mul_left L lo))

/-- The general ideal-square transfer principle at all integral scales. -/
theorem idealTransfer (arch : Bounded G) {u : κ → Poly ι}
    (hu : ∀ i, InMod G (u i)) (hcpt : InMod G (1-total u))
    (hf : p ∈ (Ideal.span (Set.range u))^2) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ (N : ℕ) (e : ℝ) (d : ℕ),
      1 ≤ N → c/(N:ℝ)^2 ≤ e → Cert G d (p+C (1/(N:ℝ)^4)) →
      Cert G (d+L*N) (p+C e*total u) := by
  obtain ⟨w,rfl⟩ := (mem_ideal_sq_iff u p).mp hf
  exact transferAll hu hcpt (majorize arch u w)

/-- An eventual constant-margin rate suffices. The minimum degree need
not be assumed attained in any limiting problem. -/
theorem idealTransferRate (arch : Bounded G) {u : κ → Poly ι}
    (hu : ∀ i, InMod G (u i)) (hcpt : InMod G (1-total u))
    (hf : p ∈ (Ideal.span (Set.range u))^2)
    (rate : ∃ A N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      Cert G (A*N) (p+C (1/(N:ℝ)^4))) :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      ∃ d : ℕ, Cert G d (p+C e*total u) ∧ (d:ℝ)^2*e ≤ K := by
  obtain ⟨A,N₀,H⟩ := rate
  obtain ⟨c,hc,L,H'⟩ := idealTransfer arch hu hcpt hf
  let R := 1+c+(N₀:ℝ)^2
  have hR : 1 ≤ R := by unfold R; nlinarith
  let M := A+L+1
  have hm : 0 < M := Nat.succ_pos _
  have hpos : 0 < R := by linarith
  refine ⟨(M:ℝ)^2 * (4*R),by positivity,?_⟩
  intro e he he1
  have h : 1 ≤ R/e := (le_div_iff₀ he).mpr (by linarith)
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near h (show (1:ℝ) < 2^2 by norm_num)
  let N := (2:ℕ)^(k+1)
  have hn : 1 ≤ N := Nat.one_le_pow _ 2 (by decide)
  have eq : (N:ℝ)^2 = ((2:ℝ)^2)^(k+1) := by
    unfold N
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm (k+1), pow_mul]
  have ha : R ≤ (N:ℝ)^2 * e := by rw [eq]; exact ((div_lt_iff₀ he).mp hi).le
  have hb : (N:ℝ)^2 * e ≤ 4*R := by
    rw [eq,pow_succ]
    linarith only [(le_div_iff₀ he).mp lo]
  have hN : N₀ ≤ N := by
    have aux : (N₀:ℝ)^2 ≤ (N:ℝ)^2 := by
      unfold R at ha
      linarith only [ha, hc, mul_le_mul_of_nonneg_left he1 (sq_nonneg (N:ℝ))]
    exact_mod_cast (show (N₀:ℝ) ≤ (N:ℝ) from le_of_sq_le_sq aux (by positivity))
  have ht : c/(N:ℝ)^2 ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    unfold R at ha
    linarith only [ha,sq_nonneg (N₀:ℝ)]
  refine ⟨M*N,(H' N e (A*N) hn ht (H N hN hn)).mono ?_,?_⟩
  · unfold M; simp only [Nat.add_mul]; omega
  · rw [Nat.cast_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

#print axioms mem_ideal_sq_iff
#print axioms transferAll
#print axioms idealTransfer
#print axioms idealTransferRate

end HD

