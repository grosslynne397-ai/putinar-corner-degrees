import HDResult
import HDArch

/-!
# A finite list of singleton constraints, auxiliaries and selected products

No downward-closure condition is imposed on the collection of subsets.
The empty product and singleton products are allowed even though their
generators are already present in the list.
-/

noncomputable section
open MvPolynomial
namespace HD

variable {ι τ : Type} {n : ℕ}

/-- The four summands index the unit, the active singletons, the auxiliary
constraints and all selected square-free products, respectively. -/
def productFamily (g : Fin n → Poly ι) (b : τ → Poly ι)
    (Δ : Finset (Finset (Fin n))) : Unit ⊕ (Fin n ⊕ (τ ⊕ ↥Δ)) → Poly ι
  | .inl _ => 1
  | .inr (.inl i) => g i
  | .inr (.inr (.inl j)) => b j
  | .inr (.inr (.inr S)) => ∏ i ∈ S.val, g i

/-- A larger allowed set does not implicitly enable its two-element subsets. -/
def productEdges (Δ : Finset (Finset (Fin n))) (i j : Fin n) : Prop :=
  i ≠ j ∧ ({i,j} : Finset (Fin n)) ∈ Δ

private theorem extraFactors (g : Fin n → Poly ι) (p : ι → ℝ) (S : Finset (Fin n)) :
    Extra p g (∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Extra.pos _ (by simp)
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact Extra.step i _ ih

private theorem selectedKind (g : Fin n → Poly ι) (p : ι → ℝ)
    (Δ : Finset (Finset (Fin n))) (S : Finset (Fin n)) (hm : S ∈ Δ) :
    Kind p g (productEdges Δ) (∏ i ∈ S, g i) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [Finset.prod_empty]
    exact Kind.pos _ (by simp)
  rw [← Finset.mul_prod_erase S g hi]
  rcases (S.erase i).eq_empty_or_nonempty with hs|⟨j,hj⟩
  · rw [hs,Finset.prod_empty]
    exact Kind.single i _ (by simp)
  have hn : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [← Finset.mul_prod_erase (S.erase i) g hj, ← mul_assoc]
  rcases ((S.erase i).erase j).eq_empty_or_nonempty with ht|⟨k,hk⟩
  · have eq : ({i,j} : Finset (Fin n)) = S := by
      calc
        ({i,j} : Finset (Fin n)) = insert i (insert j ((S.erase i).erase j)) := by simp [ht]
        _ = S := by rw [Finset.insert_erase hj, Finset.insert_erase hi]
    have he : productEdges Δ i j := ⟨hn,eq.symm ▸ hm⟩
    rw [ht,Finset.prod_empty]
    exact Kind.pair i j he _ (by simp)
  rw [← Finset.mul_prod_erase ((S.erase i).erase j) g hk, ← mul_assoc]
  exact Kind.higher i j k _ (extraFactors g p _)

variable [Fintype ι] {g : Fin n → Poly ι} {b : τ → Poly ι}
    {p : ι → ℝ} {V : Fin n → ι → ℝ}

/-- The selected-product formulation of the corner hypotheses in Theorem 1. -/
theorem products_corner (Δ : Finset (Finset (Fin n))) (chart : Chart p V g)
    (aux : ∀ j, 0 < eval p (b j))
    (ball : ∃ N : ℝ, InMod (Set.range (productFamily g b Δ)) (C N - ∑ i : ι, (X i)^2)) :
    Corner (productFamily g b Δ) g (productEdges Δ) p V := by
  classical
  constructor
  · exact chart
  · intro i j h
    exact ⟨h.1.symm,by rw [Finset.pair_comm]; exact h.2⟩
  · intro i h
    exact h.1 rfl
  · rintro (_|i|j|S)
    · exact Kind.pos 1 (by simp)
    · simpa only [productFamily,mul_one] using
        (Kind.single (o:=p) (g:=g) (E:=productEdges Δ) i 1 (by simp))
    · exact Kind.pos _ (aux j)
    · exact selectedKind g p Δ S.val S.property
  · exact ⟨.inl (),rfl⟩
  · intro i
    exact InMod.gen ⟨.inr (.inl i),rfl⟩
  · intro i j h
    apply InMod.gen
    refine ⟨.inr (.inr (.inr ⟨{i,j},h.2⟩)),?_⟩
    simp [productFamily,h.1]
  · exact bounded_of_ball ball

#print axioms products_corner
end HD

