import HDAffine
import HDRep
import JetRay

/-! A certificate of low degree forces simultaneous approximation of
the quadratic part on any prescribed finite set of feasible rays. -/
noncomputable section
namespace HD
open Polynomial P13.Jet
variable {κ ι τ : Type} [Fintype κ] [Fintype τ]
variable {h : τ → Poly ι} {o : ι → ℝ} {V : κ → ι → ℝ} {f t : Poly ι}

/-- The terms visible to order two in the limit. -/
def visible (h : τ → Poly ι) (o : ι → ℝ) (V : κ → ι → ℝ)
    {η : τ → Type} [∀ i,Fintype (η i)] (q : ∀ i, η i → Poly ι) (v : κ → ℝ) : ℝ :=
  (∑ i, (path o V v (h i)).coeff 0 * ∑ j, ((path o V v (q i j)).coeff 1)^2) +
  (∑ i, (if (path o V v (h i)).coeff 0=0 ∧ (path o V v (h i)).coeff 1=0
    then (path o V v (h i)).coeff 2 * (∑ j, ((path o V v (q i j)).coeff 0)^2) else 0))

def Admissible (h : τ → Poly ι) (o : ι → ℝ) (V : κ → ι → ℝ)
    (f t : Poly ι) (v : κ → ℝ) : Prop :=
  (∀ i, Near (path o V v (h i)) ∧ 0 ≤ (path o V v (h i)).coeff 0 ∧
    ((path o V v (h i)).coeff 0=0 → 0 ≤ (path o V v (h i)).coeff 1)) ∧
  (path o V v f).coeff 0=0 ∧ (path o V v f).coeff 1=0 ∧ (path o V v t).coeff 0=0

theorem datum {v : κ → ℝ} (hA : Admissible h o V f t v) :
    ∃ b K, Data (fun i => path o V v (h i)) (path o V v f) (path o V v t) b K := by
  obtain ⟨hc,hf,hf',ht⟩ := hA
  choose b hp hh using fun i => (hc i).1
  obtain ⟨d,hd,_,dh⟩ := commonPos b hp
  exact rayData _ _ _ d hd (fun i => (hc i).2.1) (fun i => (hc i).2.2)
    (fun i s a b => hh i s a (b.trans (dh i))) hf hf' ht

theorem jetGap (hOne : (1 : Poly ι) ∈ Set.range h)
    (W : Finset (κ → ℝ)) (hw : ∀ v ∈ W, Admissible h o V f t v)
    (r : ℝ) (hr : 0 < r)
    (apart : ∀ (η : τ → Type) [∀ i,Fintype (η i)] (q : ∀ i, η i → Poly ι),
      ¬ ∀ v ∈ W, |(path o V v f).coeff 2 - visible h o V q v| ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (e δ : ℝ), 0 ≤ e → 0 ≤ δ →
      Cert (Set.range h) d (f + MvPolynomial.C e * t + MvPolynomial.C δ) →
      c < ((d:ℝ)+1)^2 * (e+Real.sqrt δ) := by
  classical
  choose b K hb using fun v : ↥W => datum (hw v.1 v.2)
  choose A hA hEst using fun v : ↥W => (hb v).estimate
  obtain ⟨B,hB,hAB⟩ := commonUpper A
  let u := r/(B+r)
  have hB0 : 0 < B := by linarith
  have hp : 0 < B+r := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := by unfold u; rw [div_le_iff₀ hp]; linarith
  have hur : B * u ≤ r := by
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith
  refine ⟨u^2,by positivity,?_⟩
  intro d e δ he hδ hc
  by_contra! hl
  have hsmall : e + Real.sqrt δ ≤ u^2 / ((d+1:ℕ):ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    simpa only [Nat.cast_add,Nat.cast_one] using hl
  obtain ⟨η,instances,q,hdeg,heq⟩ := hc.lists hOne
  apply apart η q
  intro v hv
  let j : ↥W := ⟨v,hv⟩
  let R := path o V v
  have eq : R f + C e * R t + C δ = ∑ i, R (h i) * ∑ k, (R (q i k))^2 := by
    have a := congrArg R heq
    simpa only [R,map_add,map_mul,path_C,map_sum,map_pow] using a
  have hD (i) (k) : (R (q i k)).natDegree ≤ d+1 := by
    exact (path_natDegree o V v (q i k)).trans (by have := hdeg i k; omega)
  have close := hEst j (d+1) e δ u (by omega) he hδ hu.le hu1 hsmall η
    (fun i k => R (q i k)) hD eq
  have hlim := (mul_le_mul_of_nonneg_right (hAB j) hu.le).trans hur
  rw [visible,← sub_sub]
  exact close.trans hlim

#print axioms jetGap
end HD
