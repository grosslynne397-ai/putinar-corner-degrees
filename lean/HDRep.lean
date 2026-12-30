import HDTools
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace HD
open MvPolynomial
variable {ι τ : Type} [Fintype τ] {h : τ → Poly ι} {n m : ℕ} {f g : Poly ι}

/-- There are no restrictions on the numbers of squares. -/
def Lists (h : τ → Poly ι) (n : ℕ) (f : Poly ι) : Prop :=
  ∃ (κ : τ → Type) (_inst : ∀ i, Fintype (κ i)) (p : ∀ i, κ i → Poly ι),
    (∀ i j, (h i).totalDegree + 2*(p i j).totalDegree ≤ n) ∧
    f = ∑ i, h i * (∑ j, (p i j)^2)

theorem Lists.gen (i : τ) : Lists h (h i).totalDegree (h i) := by
  classical
  refine ⟨fun j => PLift (j=i), fun _ => inferInstance,fun _ _ => 1,?_,?_⟩
  · intro j k
    dsimp only
    rw [k.down]
    simp
  · symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      have : IsEmpty (PLift (j=i)) := ⟨fun e => ne e.down⟩
      simp
    · simp

theorem Lists.add (a : Lists h n f) (b : Lists h m g) : Lists h (max n m) (f+g) := by
  classical
  obtain ⟨κ,k,p,d,rfl⟩ := a
  obtain ⟨η,l,q,e,rfl⟩ := b
  refine ⟨fun i => Sum (κ i) (η i),fun _ => inferInstance,fun i => Sum.elim (p i) (q i),?_,?_⟩
  · intro i j
    cases j with
    | inl j => exact (d i j).trans (le_max_left _ _)
    | inr j => exact (e i j).trans (le_max_right _ _)
  · simp [Fintype.sum_sum_type,mul_add,Finset.sum_add_distrib]

theorem Lists.mulSq (a : Lists h n f) (q : Poly ι) :
    Lists h (n+2*q.totalDegree) (f*q^2) := by
  obtain ⟨κ,k,p,d,rfl⟩ := a
  refine ⟨κ,k,fun i j => p i j*q,?_,?_⟩
  · intro i j
    dsimp only
    have hd := totalDegree_mul (p i j) q
    have := d i j
    omega
  · simp only [Finset.sum_mul, mul_pow,mul_assoc]

theorem Lists.mono (a : Lists h n f) (hn : n ≤ m) : Lists h m f := by
  obtain ⟨κ,k,p,d,rfl⟩ := a
  exact ⟨κ,k,p,fun i j => (d i j).trans hn,rfl⟩

theorem Cert.lists (one : (1 : Poly ι) ∈ Set.range h) (hc : Cert (Set.range h) n f) : Lists h n f := by
  induction hc with
  | one =>
    obtain ⟨i,hi⟩ := one
    simpa [hi] using (Lists.gen (h:=h) i)
  | gen p hp =>
    obtain ⟨i,rfl⟩ := hp
    exact Lists.gen i
  | add _ _ x y => exact x.add y
  | mono _ l x => exact x.mono l
  | mulSq _ q x => exact x.mulSq q
  | @scale _ p c hc _ x =>
    have H := x.mulSq (C (Real.sqrt c))
    rw [totalDegree_C,Nat.mul_zero,Nat.add_zero,← map_pow,Real.sq_sqrt hc,mul_comm p] at H
    exact H

theorem Lists.cert (hc : Lists h n f) : Cert (Set.range h) n f := by
  obtain ⟨κ,k,p,d,rfl⟩ := hc
  apply Cert.all
  intro i
  rw [Finset.mul_sum]
  exact Cert.all (fun j => ((Cert.gen _ (Set.mem_range_self i)).mulSq (p i j)).mono (d i j))
end HD
