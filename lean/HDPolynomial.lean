import HDSimplex
import HDHigher
import HDGeneralTransfer

/-!
# Beyond homogeneous quadratics

The objective may be any polynomial on the solid simplex with zero
constant and linear terms and a quadratic part outside the allowed cone.
The higher-order remainder need not have any certificate of its own.
-/

noncomputable section
namespace HD
open MvPolynomial P13.Jet
variable {ι τ : Type} [Fintype τ] {n : ℕ}
variable {h : τ → Poly ι} {g : Fin n → Poly ι} {E : Fin n → Fin n → Prop}
  {o : ι → ℝ} {V : Fin n → ι → ℝ} {A : Mat (Fin n)}

def PolynomialRate (h : τ → Poly ι) (g : Fin n → Poly ι) (p : Poly (Fin n)) : Prop :=
  ∃ c K t₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < t₀ ∧
    ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e+Real.sqrt δ ≤ t₀ →
      ∃ d : ℕ, (∀ m : ℕ, Grouped h m
        (eval₂Hom C g p + C e*total g + C δ) ↔ d ≤ m) ∧
        c < (d:ℝ)^2*(e+Real.sqrt δ) ∧ (d:ℝ)^2*(e+Real.sqrt δ) ≤ K

namespace Simplex

private theorem split0 (p : Poly (Fin n)) :
    ∃ q : Fin n → Poly (Fin n), p = C (eval 0 p)+∑ i, q i * X i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨fun i => a i+b i,?_⟩
    simp only [map_add,add_mul,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) ha hb).trans (by ring)
  | mul_X p i _ =>
    refine ⟨fun j => if j=i then p else 0,?_⟩
    simp [ite_mul]

theorem chartId (n : ℕ) : Chart (ι:=Fin n) 0 spike X := by
  constructor
  · intro i; simp
  · intro i v
    rw [path_X]
    simp [spike,ite_mul]

private theorem split1 (p : Poly (Fin n)) (h0 : eval 0 p = 0)
    (hlin : ∀ v, (path 0 spike v p).coeff 1 = 0) :
    ∃ q : Fin n → Poly (Fin n), p = ∑ i, q i * X i ∧ ∀ i, eval 0 (q i) = 0 := by
  obtain ⟨q,hq⟩ := split0 p
  rw [h0,map_zero,zero_add] at hq
  refine ⟨q,hq,?_⟩
  intro j
  have h := hlin (spike j)
  rw [hq] at h
  simp only [map_sum,Polynomial.finsetSum_coeff,map_mul,mul1,path_zero,eval_X,Pi.zero_apply,
     mul_zero,add_zero,(chartId n).rightInv] at h
  simpa [spike,mul_ite,Finset.sum_ite_eq'] using h

theorem squareIdeal (p : Poly (Fin n)) (h0 : eval 0 p = 0)
    (hlin : ∀ v, (path 0 spike v p).coeff 1 = 0) (u : Fin n → Poly ι) :
    eval₂Hom C u p ∈ (Ideal.span (Set.range u))^2 := by
  obtain ⟨q,hq,hz⟩ := split1 p h0 hlin
  rw [hq,map_sum,pow_two]
  apply Ideal.sum_mem
  intro i _
  rw [map_mul,eval₂Hom_X']
  apply Ideal.mul_mem_mul _ (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨b,he⟩ := split0 (q i)
  rw [hz i,map_zero,zero_add] at he
  rw [he,map_sum]
  apply Ideal.sum_mem
  intro j _
  rw [map_mul,eval₂Hom_X']
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

private theorem firstOrder (ch : Chart o V g) (p : Poly (Fin n)) (v : Fin n → ℝ) :
    (path o V v (eval₂Hom C g p)).coeff 0 = (path 0 spike v p).coeff 0 ∧
    (path o V v (eval₂Hom C g p)).coeff 1 = (path 0 spike v p).coeff 1 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,Polynomial.coeff_add,hp.1,hp.2,hq.1,hq.2,and_self]
  | mul_X p i hp =>
    rw [map_mul,eval₂Hom_X',map_mul,map_mul]
    simp only [mul0,mul1,hp.1,hp.2,ch.rightInv,(chartId n).rightInv]
    simp only [path_zero,ch.vanish,eval_X,Pi.zero_apply,and_self]

theorem throughTwo (ch : Chart o V g) (p : Poly (Fin n))
    (h0 : eval 0 p = 0) (hlin : ∀ v, (path 0 spike v p).coeff 1 = 0)
    (hquad : ∀ v, (path 0 spike v p).coeff 2 = form A v) :
    VanishesThroughTwo o V (eval₂Hom C g p - quadratic g A) := by
  obtain ⟨q,hq,hz⟩ := split1 p h0 hlin
  intro v
  have hQ0 : (path o V v (quadratic g A)).coeff 0 = 0 := by simp [quadratic,ch.vanish]
  have hQ1 : (path o V v (quadratic g A)).coeff 1 = 0 := by
    simp only [quadratic,map_sum,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul,map_mul,mul1,mul0,path_zero,path_zero,path_zero,ch.vanish,ch.vanish]
    ring
  rw [map_sub]
  obtain ⟨h1,h2⟩ := firstOrder ch p v
  refine ⟨?_,?_,?_⟩
  · rw [Polynomial.coeff_sub,h1,hQ0,path_zero,h0,sub_zero]
  · rw [Polynomial.coeff_sub,h2,hQ1,hlin,sub_zero]
  rw [Polynomial.coeff_sub,ch.second,← hquad,hq,sub_eq_zero]
  simp only [map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨h0',h1'⟩ := firstOrder ch (q i) v
  rw [map_mul,eval₂Hom_X',map_mul,map_mul,mul2,mul2,h0',h1',
    ch.rightInv,(chartId n).rightInv]
  simp only [path_zero,hz,ch.vanish,eval_X,Pi.zero_apply,mul_zero,zero_mul,zero_add,add_zero]

/-- Round to a dyadic order on the constant-margin branch. -/
private theorem chooseN (δ : ℝ) (hp : 0 < Real.sqrt δ) (hu : Real.sqrt δ ≤ 1) :
    ∃ N : ℕ, 1 ≤ N ∧ 1/(N:ℝ)^4 ≤ δ ∧ (N:ℝ)^2 * Real.sqrt δ ≤ 4 := by
  have hd : 0 < δ := Real.sqrt_pos.mp hp
  have hlo : 1 ≤ 1/Real.sqrt δ := (le_div_iff₀ hp).mpr (by linarith)
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near hlo (show (1:ℝ) < 2^2 by norm_num)
  let N := (2:ℕ)^(k+1)
  have hn : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have eq : (N:ℝ)^2 = ((2:ℝ)^2)^(k+1) := by
    unfold N
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm (k+1),pow_mul]
  refine ⟨N,hn,?_,?_⟩
  · have ha : 1/(N:ℝ)^2 ≤ Real.sqrt δ := by
      rw [div_le_iff₀ (by positivity),eq,mul_comm]
      exact ((div_lt_iff₀ hp).mp hi).le
    have hb := pow_le_pow_left₀ (by positivity) ha 2
    rwa [div_pow,one_pow,Real.sq_sqrt hd.le,← pow_mul] at hb
  · rw [eq,pow_succ]
    linarith only [(le_div_iff₀ hp).mp lo]

omit [Fintype τ] in
private theorem upperBound (hn : 0<n) (rate : CubeRate (n+1)) (s : Corner h g E o V)
    (ht : InMod (Set.range h) (1-total g)) (p : Poly (Fin n))
    (hp : ∀ v : Fin n → ℝ, (∀ i,0 ≤ v i) → (∑ i,v i) ≤ 1 → 0 ≤ eval v p)
    (h0 : eval 0 p = 0) (hlin : ∀ v, (path 0 spike v p).coeff 1 = 0) :
    ∃ K : ℝ, 0 < K ∧
      ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e+Real.sqrt δ ≤ 1 →
        ∃ d : ℕ, Cert (Set.range h) d (eval₂Hom C g p + C e*total g + C δ) ∧
          (d:ℝ)^2*(e+Real.sqrt δ) ≤ K := by
  obtain ⟨L,hL⟩ := simplexPull hn rate g s.singles ht p hp
  obtain ⟨B,hB,hl⟩ := idealTransferRate s.arch s.singles ht (squareIdeal p h0 hlin g)
    ⟨L,0,fun N _ hN => hL N hN⟩
  obtain ⟨d,hd⟩ := (show InMod (Set.range h) (total g) from InMod.all s.singles)
  let K : ℝ := 2*B+8*(L:ℝ)^2+(d:ℝ)^2
  refine ⟨K,by unfold K; positivity,?_⟩
  intro e δ he hδ hpos hsmall
  have hsq := Real.sqrt_nonneg δ
  have hsq2 := Real.sq_sqrt hδ
  rcases le_or_gt (Real.sqrt δ) e with h | hlt
  · have he' : 0 < e := by
      by_contra! hz
      have h0' : Real.sqrt δ = 0 := by linarith
      rw [h0'] at hsq2
      linarith
    obtain ⟨m,hm,hmo⟩ := hl e he' (by linarith)
    refine ⟨m,hm.plus (Cert.const hδ),?_⟩
    unfold K
    linarith only [hmo,mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ)),
      sq_nonneg (L:ℝ),sq_nonneg (d:ℝ)]
  obtain ⟨N,hN,hn',hc⟩ := chooseN δ (he.trans_lt hlt) (by linarith)
  have cp := (hL N hN).plus (Cert.const (sub_nonneg.mpr hn'))
  have c : Cert (Set.range h) (L*N) (eval₂Hom C g p+C δ) := by
    rw [map_sub] at cp
    convert cp using 1
    ring
  have c' := c.add (Cert.scale e he hd)
  rw [add_right_comm _ (C δ)] at c'
  refine ⟨max (L*N) d,c',?_⟩
  rcases le_total d (L*N) with le | le
  · rw [max_eq_left le,Nat.cast_mul,mul_pow,mul_assoc]
    have hN' : (N:ℝ)^2*(e+Real.sqrt δ) ≤ 8 := by
      linarith only [hc,mul_le_mul_of_nonneg_left hlt.le (sq_nonneg (N:ℝ))]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hN' (sq_nonneg (L:ℝ)),hB,sq_nonneg (d:ℝ)]
  · rw [max_eq_right le]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hsmall (sq_nonneg (d:ℝ)),hB,sq_nonneg (L:ℝ)]

end Simplex

/-- The higher-order part of p needs no independent certificate. -/
theorem polynomial_of_cube (hn : 0<n) (rate : CubeRate (n+1)) (s : Corner h g E o V)
    (ht : InMod (Set.range h) (1-total g))
    (hs : Symm A) (bad : ¬ InCone E A) (p : Poly (Fin n))
    (hp : ∀ v : Fin n → ℝ, (∀ i,0 ≤ v i) → (∑ i,v i) ≤ 1 → 0 ≤ eval v p)
    (h0 : eval 0 p = 0) (hlin : ∀ v, (path 0 spike v p).coeff 1 = 0)
    (hquad : ∀ v, (path 0 spike v p).coeff 2 = form A v) :
    PolynomialRate h g p := by
  classical
  let r := eval₂Hom C g p - quadratic g A
  have hz : VanishesThroughTwo o V r := Simplex.throughTwo s.chart p h0 hlin hquad
  obtain ⟨c,hc,lo⟩ := higher_lower s hs bad r hz
  obtain ⟨K,hK,up⟩ := Simplex.upperBound hn rate s ht p hp h0 hlin
  refine ⟨c/4,K,min c 1,by positivity,hK,lt_min hc one_pos,?_⟩
  intro e δ he hd hpos hsmall
  obtain ⟨h1,h2⟩ := le_min_iff.mp hsmall
  obtain ⟨m,hm,hmo⟩ := up e δ he hd hpos h2
  let Q := eval₂Hom C g p + C e*total g + C δ
  have hx : ∃ d, Cert (Set.range h) d Q := ⟨m,hm⟩
  let d := Nat.find hx
  have here : Cert (Set.range h) d Q := Nat.find_spec hx
  have hdm : d ≤ m := Nat.find_min' hx hm
  have hmin : ∀ k, Grouped h k Q ↔ d ≤ k := by
    intro k
    rw [grouped_iff s.one]
    exact ⟨fun x => Nat.find_min' hx x,fun x => here.mono x⟩
  have eq : target g A e δ + r = Q := by unfold r Q target; ring
  have hlow := lo d e δ he hd (eq.symm ▸ here)
  have dd : 1 ≤ d := by
    by_contra! b
    have hdz : d = 0 := by omega
    rw [hdz,Nat.cast_zero,zero_add,one_pow,one_mul] at hlow
    exact hlow.not_ge h1
  have dd' : 1 ≤ (d:ℝ) := by exact_mod_cast dd
  have hdm' : (d:ℝ) ≤ m := by exact_mod_cast hdm
  have hs' : 0 ≤ e+Real.sqrt δ := add_nonneg he (Real.sqrt_nonneg _)
  have le : ((d:ℝ)+1)^2 ≤ 4*(d:ℝ)^2 := by nlinarith
  refine ⟨d,hmin,?_,?_⟩
  · linarith only [hlow,mul_le_mul_of_nonneg_right le hs']
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdm' 2) hs').trans hmo

#print axioms Simplex.squareIdeal
#print axioms Simplex.throughTwo
#print axioms polynomial_of_cube
end HD

