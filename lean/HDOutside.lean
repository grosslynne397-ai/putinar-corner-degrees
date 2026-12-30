import HDImage
import HDGap

/-! Geometric obstruction on any transverse corner, including products of
constraints. All estimates use a fixed finite set of inward directions. -/
noncomputable section
namespace HD
open Polynomial P13.Jet
variable {ι κ τ : Type} [Fintype κ] [Fintype τ]
variable {g : κ → Poly ι} {o : ι → ℝ} {V : κ → ι → ℝ} {E : κ → κ → Prop}
variable {h : τ → Poly ι} {A : Mat κ}

def quadratic (g : κ → Poly ι) (A : Mat κ) : Poly ι :=
  ∑ i, ∑ j, MvPolynomial.C (A i j) * g i * g j

def target (g : κ → Poly ι) (A : Mat κ) (e δ : ℝ) :=
  quadratic g A + MvPolynomial.C e * total g + MvPolynomial.C δ

theorem Chart.second (ch : Chart o V g) (A : Mat κ) (v : κ → ℝ) :
    (path o V v (quadratic g A)).coeff 2 = form A v := by
  simp only [quadratic,form,map_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_mul,path_C,mul2,mul1,mul0,path_zero,path_zero,ch.vanish,ch.vanish,
      ch.rightInv,ch.rightInv]
  simp

omit [Fintype τ] in
theorem Chart.ready (ch : Chart o V g) (A : Mat κ) (kind : ∀ i, Kind o g E (h i))
    (v : κ → ℝ) (pos : ∀ j, 0 < v j) :
    Admissible h o V (quadratic g A) (total g) v := by
  refine ⟨fun i => (kind i).localData ch pos,?_,?_,?_⟩
  · simp [quadratic,ch.vanish]
  · simp only [quadratic,map_sum,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul,map_mul,mul1,mul0,path_zero,path_zero,path_zero,ch.vanish,ch.vanish]
    ring
  · simp [total,ch.vanish]

theorem visible_model (ch : Chart o V g) (sym : ∀ i j, E i j → E j i)
    (kind : ∀ i, Kind o g E (h i)) {η : τ → Type} [∀ i, Fintype (η i)]
    (q : ∀ i, η i → Poly ι) :
    Model E (visible h o V q) := by
  classical
  have h0 (i : τ) : 0 ≤ MvPolynomial.eval o (h i) := by
    have a := ((kind i).localData ch (v:=fun _ => 1) (fun i => one_pos)).2.1
    rwa [path_zero] at a
  have fst : Model E (fun v => ∑ i, MvPolynomial.eval o (h i) *
      ∑ j, ((path o V v (q i j)).coeff 1)^2) := by
    apply Model.all (q:=fun i v => MvPolynomial.eval o (h i) *
      ∑ j, ((path o V v (q i j)).coeff 1)^2)
    intro i
    exact (Model.all (q:=fun j v => ((path o V v (q i j)).coeff 1)^2)
      (fun j => linear_model o V (q i j))).scale _ (h0 i)
  have snd := Model.all (E:=E)
    (q:=fun i v => (∑ j, (MvPolynomial.eval o (q i j))^2) * singular o V (h i) v)
    (fun i => ((kind i).singular_model ch sym).scale _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  apply (fst.plus snd).congr
  intro v _
  simp only [visible, path_zero, singular]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_comm]

theorem outside (ch : Chart o V g) (sym : ∀ i j, E i j → E j i)
    (kind : ∀ i, Kind o g E (h i)) (one : (1 : Poly ι) ∈ Set.range h)
    (hs : Symm A) (bad : ¬ InCone E A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (e δ : ℝ), 0 ≤ e → 0 ≤ δ →
      Cert (Set.range h) d (target g A e δ) →
      c < ((d:ℝ)+1)^2 * (e + Real.sqrt δ) := by
  obtain ⟨r,hr,sep⟩ := separation hs bad
  refine jetGap one (tests κ) (fun v hv => ch.ready A kind v (test_pos hv)) r hr ?_
  intro η inst q close
  obtain ⟨B,hb,sb,eu⟩ := visible_model ch sym kind q
  apply sep B hb sb
  intro v hv
  rw [eu v (test_pos hv),← ch.second A v]
  exact close v hv

#print axioms outside
end HD
