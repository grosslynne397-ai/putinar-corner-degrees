import HDResult
import Horn
import HDArch

/-! Every square-free product of the simplex inequalities, indexed by a
set of coordinates and by the presence or absence of the affine slack. -/
noncomputable section
open MvPolynomial
namespace HD

def simplexFamily (n : ℕ) (a : Finset (Fin n) × Bool) : Poly (Fin n) :=
  (∏ i ∈ a.1, X i) * (if a.2 then 1 - ∑ i : Fin n, X i else 1)

variable {n : ℕ}

private theorem prodExtra (s : Finset (Fin n)) (q : Poly (Fin n))
    (hq : 0 < eval 0 q) : Extra 0 X ((∏ i ∈ s, X i)*q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,one_mul]; exact Extra.pos q hq
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc]
    exact Extra.step i _ ih

private theorem prodKind (s : Finset (Fin n)) (q : Poly (Fin n))
    (hq : 0 < eval 0 q) : Kind 0 X (fun i j => i ≠ j) ((∏ i ∈ s, X i)*q) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [Finset.prod_empty,one_mul]
    exact Kind.pos q hq
  rw [← Finset.mul_prod_erase s (fun i => X i) hi]
  rcases (s.erase i).eq_empty_or_nonempty with hs|⟨j,hj⟩
  · rw [hs,Finset.prod_empty,mul_one]
    exact Kind.single i q hq
  have hn : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [← Finset.mul_prod_erase (s.erase i) (fun j => X j) hj]
  rcases ((s.erase i).erase j).eq_empty_or_nonempty with ht|⟨k,hk⟩
  · rw [ht,Finset.prod_empty,mul_one]
    exact Kind.pair i j hn q hq
  rw [← Finset.mul_prod_erase ((s.erase i).erase j) (fun k => X k) hk]
  rw [← mul_assoc (X i),← mul_assoc (X i*X j),mul_assoc (X i*X j*X k)]
  exact Kind.higher i j k _ (prodExtra _ q hq)

theorem simplex_corner (n : ℕ) :
    Corner (simplexFamily n) X (fun i j => i ≠ j) 0 spike := by
  classical
  have single (i : Fin n) : InMod (Set.range (simplexFamily n)) (X i) := by
    apply InMod.gen
    exact ⟨({i},false),by simp [simplexFamily]⟩
  have slack : InMod (Set.range (simplexFamily n)) (1-∑ i : Fin n, X i) := by
    apply InMod.gen
    exact ⟨(∅,true),by simp [simplexFamily]⟩
  constructor
  · constructor
    · intro i
      simp
    · intro i w
      rw [path_X]
      simp [spike,ite_mul]
  · intro i j h
    exact h.symm
  · intro i ne
    exact ne rfl
  · rintro ⟨s,b⟩
    unfold simplexFamily
    apply prodKind
    cases b <;> simp
  · exact ⟨(∅,false),by simp [simplexFamily]⟩
  · exact single
  · intro i j hij
    apply InMod.gen
    exact ⟨({i,j},false),by simp [simplexFamily,hij]⟩
  · have other (i : Fin n) : InMod (Set.range (simplexFamily n)) (1-X i) := by
      have m := slack.plus (except X i single)
      unfold total at m
      convert m using 1
      ring
    apply bounded_of_ball
    refine ⟨1,?_⟩
    have term (i : Fin n) : InMod (Set.range (simplexFamily n)) (X i-(X i)^2) := by
      convert ((single i).mulSq (1-X i)).plus ((other i).mulSq (X i)) using 1
      ring
    have sum := slack.plus (InMod.all term)
    rw [Finset.sum_sub_distrib] at sum
    convert sum using 1
    rw [map_one]
    ring

/-- The obstruction persists when all square-free products are allowed. -/
theorem horn_no_certificate :
    ¬ InMod (Set.range (simplexFamily 5)) (quadratic X horn) :=
  fun h => horn_out ((fixed_iff (simplex_corner 5) horn_symm).mp h)

theorem horn_exact (rate : CubeRate 5) :
    ExactOrder (Set.range (simplexFamily 5)) X horn :=
  (sharp_of_cube (simplex_corner 5) horn_symm horn_cop horn_out rate).order

#print axioms simplex_corner
#print axioms horn_no_certificate
#print axioms horn_exact
end HD

