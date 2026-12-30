import HDTools
import Lift
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Quantitative transfer from a constant margin to a linear margin. -/
noncomputable section
namespace HD
open MvPolynomial P13.Cutoff
variable {ι κ : Type} {G : Set (Poly ι)} {n d : ℕ} {t p : Poly ι}

theorem cert_common [Fintype κ] {u : κ → Poly ι} (hu : ∀ i, InMod G (u i)) :
    ∃ b : ℕ, ∀ i, Cert G b (u i) := by
  choose a h using hu
  exact ⟨Finset.univ.sup a,fun i => (h i).mono (Finset.le_sup (f:=a) (Finset.mem_univ i))⟩

def major (a : ℝ) (t : Poly ι) := C a * t + C (1/(4*a)) * t^3

private lemma cube_aux [Fintype κ] {u : κ → Poly ι} (hu : ∀ i, InMod G (u i)) :
    InMod G ((total u)^3 - ∑ i, (u i)^3) := by
  have eq : (total u)^3 - ∑ i, (u i)^3 =
      ∑ i, (u i * (total u - u i)^2 + C (2:ℝ) * ((total u-u i)*(u i)^2)) := by
    conv_lhs => rw [pow_succ',total, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_ofNat]
    unfold total
    ring
  rw [eq]
  exact InMod.all (fun i => ((hu i).mulSq _).plus
    (InMod.scale 2 (by norm_num) ((except u i hu).mulSq _)))

theorem massBound [Fintype κ] {u : κ → Poly ι} (hu : ∀ i, InMod G (u i)) :
    ∃ b : ℕ, ∀ a : ℝ, 0 < a → Cert G b (major a (total u) - mass u) := by
  obtain ⟨d,hd⟩ := cert_common hu
  obtain ⟨l,hl⟩ := cube_aux hu
  let B := Finset.univ.sup (fun i => (u i).totalDegree)
  refine ⟨max (d+2*B) l,fun a ha => ?_⟩
  have s : Cert G (d+2*B) (∑ i, u i * (u i-C (2*a))^2) := by
    apply Cert.all
    intro i
    have eq : (u i-C (2*a)).totalDegree ≤ B :=
      (totalDegree_sub _ _).trans (max_le
        (Finset.le_sup (f:=fun j => (u j).totalDegree) (Finset.mem_univ i)) (by rw [totalDegree_C]; exact Nat.zero_le _))
    exact ((hd i).mulSq _).mono (by omega)
  have key : ∑ i, u i * (u i-C (2*a))^2 =
      (∑ i, (u i)^3) - C (4*a)*mass u + C (4*a*a)*total u := by
    unfold mass total
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,map_ofNat]
    ring
  have hc : (C (1/(4*a)) : Poly ι)*C (4*a) = 1 := by
    rw [← map_mul,one_div,inv_mul_cancel₀ (by positivity),map_one]
  have m := Cert.scale (1/(4*a)) (by positivity) (s.add hl)
  rw [key, map_mul C (4*a) a] at m
  convert m using 1
  unfold major
  linear_combination (mass u - C a * total u) * hc

private lemma split (f S t z : Poly ι) (a c e : ℝ) :
    f + C e * t =
    (f+C (a^2))*(1-z^2)^2 +
    C (2:ℝ)*((C c*S+f)*z^2) +
    (C c*S-f)*(z^2)^2 +
    C (2:ℝ)*((C c*(major a t-S))*z^2) + (C c*(major a t-S))*(z^2)^2 +
    (C e*t-C (a^2)*(1-z^2)^2-C c*(2*z^2+z^4)*major a t) := by
  rw [map_ofNat]
  ring

private lemma remainder (t : Poly ι) (k : ℕ) (a c e : ℝ) :
    Polynomial.aeval t (tail k a c e) =
    C e*t-C (a^2)*(1-(Polynomial.aeval t (F k))^2)^2-
    C c*(2*(Polynomial.aeval t (F k))^2+(Polynomial.aeval t (F k))^4)*major a t := by
  simp only [tail,major,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,
    Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq]

theorem transfer [Fintype κ] {u : κ → Poly ι} (hu : ∀ i, InMod G (u i))
    (hcpt : InMod G (1-total u)) (hpm : Majorizes G (mass u) p) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ (k : ℕ) (a e : ℝ) (d : ℕ),
       a * (2:ℝ)^(2*k) = 1 → c*a ≤ e → Cert G d (p+C (a^2)) →
       Cert G (d + L * 2^k) (p+C e*total u) := by
  obtain ⟨c,hc,⟨l1,h1⟩,⟨l2,h2⟩⟩ := hpm
  obtain ⟨m,hm⟩ := massBound hu
  obtain ⟨s,hs⟩ := (show InMod G (total u) from InMod.all hu)
  obtain ⟨t,ht⟩ := hcpt
  let b := max s t
  let M := (total u).totalDegree
  let u0 := max (max (max l1 l2) m) b
  refine ⟨4+15*c/4,by positivity,u0 + 10*M, ?_⟩
  intro k a e d ha he hd
  have ha' : 0 < a := pos_of_mul_pos_left (by rw [ha]; norm_num : 0 < a * (2:ℝ)^(2*k)) (by positivity)
  let z := Polynomial.aeval (total u) (F k)
  let N := 2^k
  have hn : 1 ≤ N := Nat.one_le_pow k 2 (by decide)
  have hM : M ≤ M*N := Nat.le_mul_of_pos_right M hn
  have hU : u0 ≤ u0*N := Nat.le_mul_of_pos_right u0 hn
  have hz : z.totalDegree ≤ M*N :=
    (degEval _ _).trans (Nat.mul_le_mul_left M (by dsimp [N]; have := F_deg k; omega))
  have hz2 := totalDegree_pow z 2
  have hz3 := totalDegree_sub (1 : Poly ι) (z^2)
  rw [totalDegree_one] at hz3
  have hu1 : l1 ≤ u0 := by unfold u0; omega
  have hu2 : l2 ≤ u0 := by unfold u0; omega
  have hu3 : m ≤ u0 := by unfold u0; omega
  have hu4 : b ≤ u0 := by unfold u0; omega
  have ib := lift (hs.mono (le_max_left s t)) (ht.mono (le_max_right s t))
    (tail_cert k a c e ha hc he)
  rw [remainder] at ib
  have ic := Cert.scale c hc (hm a ha')
  have id := hd.mulSq (1-z^2)
  have ie := Cert.scale 2 (by norm_num) (h1.mulSq z)
  have im := h2.mulSq (z^2)
  have is := Cert.scale 2 (by norm_num) (ic.mulSq z)
  have iz := ic.mulSq (z^2)
  rw [split p (mass u) (total u) z a c e]
  apply (((((id.add ie).add im).add is).add iz).add ib).mono
  change max _ (b+2*M*(4*N+1)) ≤ d + (u0+10*M)*N
  rw [Nat.add_mul, Nat.mul_assoc 10 M N, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 M,
      Nat.mul_left_comm M 4 N]
  omega
end HD
