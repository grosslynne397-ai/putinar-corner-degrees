import HDRep
import CubeBridge

/-!
# The grouped degree convention for an arbitrary finite generator list

The bound applies to each complete product hᵢ σᵢ. If a product is zero
it imposes no condition on its individual summands. Otherwise additivity
of total degree and noncancellation of top real squares allow termwise
bounds. There is no bound on the number of squares.
-/

noncomputable section
namespace HD
open MvPolynomial

variable {ι τ : Type} [Fintype τ] {h : τ → Poly ι} {d : ℕ} {p : Poly ι}

def Grouped (h : τ → Poly ι) (d : ℕ) (p : Poly ι) : Prop :=
  ∃ σ : τ → Poly ι,
    (∀ i, ∃ (m : ℕ) (q : Fin m → Poly ι), σ i = ∑ j, (q j)^2) ∧
    (∀ i, (h i * σ i).totalDegree ≤ d) ∧ p = ∑ i, h i * σ i

theorem Lists.grouped (hL : Lists h d p) : Grouped h d p := by
  classical
  obtain ⟨κ,k,q,bound,rfl⟩ := hL
  refine ⟨fun i => ∑ j, (q i j)^2,?_,?_,rfl⟩
  · intro i
    let e := (Fintype.equivFin (κ i)).symm
    refine ⟨Fintype.card (κ i),fun j => q i (e j),?_⟩
    exact (e.sum_comp (fun j => (q i j)^2)).symm
  · intro i
    rw [Finset.mul_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro j _
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add le_rfl (totalDegree_pow _ _)).trans (bound i j))

theorem Grouped.cert (hg : Grouped h d p) : Cert (Set.range h) d p := by
  obtain ⟨σ,sos,bound,rfl⟩ := hg
  apply Cert.all
  intro i
  by_cases hz : h i * σ i = 0
  · rw [hz]; exact Cert.zero
  have hh : h i ≠ 0 := fun e => hz (by rw [e,zero_mul])
  have hs : σ i ≠ 0 := fun e => hz (by rw [e,mul_zero])
  have hd := bound i
  rw [totalDegree_mul_of_isDomain hh hs] at hd
  obtain ⟨m,q,hq⟩ := sos i
  rw [hq] at hd
  rw [hq,Finset.mul_sum]
  apply Cert.all
  intro j
  refine ((Cert.gen _ (Set.mem_range_self i)).mulSq (q j)).mono ?_
  exact le_trans (Nat.add_le_add le_rfl (Cube.term_bound q j)) hd

theorem grouped_iff (hone : (1 : Poly ι) ∈ Set.range h) :
    Grouped h d p ↔ Cert (Set.range h) d p :=
  ⟨Grouped.cert,fun hc => (hc.lists hone).grouped⟩

#print axioms grouped_iff
end HD

