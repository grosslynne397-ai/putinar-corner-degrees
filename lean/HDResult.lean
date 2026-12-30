import HDOutside
import HDPositive
import HDUpper

/-! The two alternatives for the full, degree-truncated quadratic module.
The library-independent assembly below accepts the separately verified
cube theorem. HDMain discharges this input. -/
noncomputable section
namespace HD

variable {ι τ : Type} [Fintype τ] {n : ℕ}

/-- The family h includes the unit generator explicitly. It may contain
arbitrarily many positive auxiliary factors and higher products.
The singleton and edge assumptions say which terms the module contains.
The differential assumption is stated with an explicit linear right inverse. -/
structure Corner (h : τ → Poly ι) (g : Fin n → Poly ι) (E : Fin n → Fin n → Prop)
    (o : ι → ℝ) (V : Fin n → ι → ℝ) : Prop where
  chart : Chart o V g
  sym : ∀ i j, E i j → E j i
  noLoops : ∀ i, ¬ E i i
  kind : ∀ i, Kind o g E (h i)
  one : (1 : Poly ι) ∈ Set.range h
  singles : ∀ i, InMod (Set.range h) (g i)
  pairs : ∀ i j, E i j → InMod (Set.range h) (g i * g j)
  arch : Bounded (Set.range h)

def LeastDegree (G : Set (Poly ι)) (d : ℕ) (p : Poly ι) : Prop :=
  ∀ m, Cert G m p ↔ d ≤ m

def Copositive (A : Mat (Fin n)) : Prop :=
  ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ form A v

def SharpRate (G : Set (Poly ι)) (g : Fin n → Poly ι) (A : Mat (Fin n)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e + Real.sqrt δ ≤ 1 →
      ∃ d : ℕ, LeastDegree G d (target g A e δ) ∧
        c < ((d:ℝ)+1)^2*(e+Real.sqrt δ) ∧ (d:ℝ)^2*(e+Real.sqrt δ) ≤ C

def Uniform (G : Set (Poly ι)) (g : Fin n → Poly ι) (A : Mat (Fin n)) : Prop :=
  ∃ d, ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → Cert G d (target g A e δ)

variable {h : τ → Poly ι} {g : Fin n → Poly ι} {E : Fin n → Fin n → Prop}
  {o : ι → ℝ} {V : Fin n → ι → ℝ} {A : Mat (Fin n)}

theorem fixed_iff (s : Corner h g E o V) (hs : Symm A) :
    InMod (Set.range h) (quadratic g A) ↔ InCone E A := by
  constructor
  · rintro ⟨m,hp⟩
    by_contra fail
    obtain ⟨c,hc,lo⟩ := outside s.chart s.sym s.kind s.one hs fail
    have hz : Cert (Set.range h) m (target g A 0 0) := by simpa [target] using hp
    have bad := lo m 0 0 le_rfl le_rfl hz
    rw [Real.sqrt_zero,zero_add,mul_zero] at bad
    exact hc.not_gt bad
  · exact inside g s.pairs

omit [Fintype τ] in
theorem fixed_uniform (s : Corner h g E o V) (good : InCone E A) :
    Uniform (Set.range h) g A := by
  obtain ⟨b,hb⟩ := inside g s.pairs good
  obtain ⟨d,hd⟩ := (show InMod (Set.range h) (total g) from InMod.all s.singles)
  exact ⟨max b d,fun e δ he hδ => (hb.add (Cert.scale e he hd)).plus (Cert.const hδ)⟩

theorem sharp_of_cube (s : Corner h g E o V) (hs : Symm A) (cop : Copositive A)
    (outsideCone : ¬InCone E A) (rate : CubeRate n) :
    SharpRate (Set.range h) g A := by
  classical
  obtain ⟨c,hc,lo⟩ := outside s.chart s.sym s.kind s.one hs outsideCone
  obtain ⟨C,hC,up⟩ := upperPair rate s.arch g s.singles A cop
  refine ⟨c,C,hc,hC,fun e δ he hδ hp hsmall => ?_⟩
  have hd1 : δ ≤ 1 := by nlinarith only [Real.sq_sqrt hδ,Real.sqrt_nonneg δ,hsmall,he]
  obtain ⟨k,hk,hu⟩ := up e δ he hδ hp (by linarith [Real.sqrt_nonneg δ]) hd1
  have exists_d : ∃ d, Cert (Set.range h) d (target g A e δ) := ⟨k,hk⟩
  let d := Nat.find exists_d
  have here : Cert (Set.range h) d (target g A e δ) := Nat.find_spec exists_d
  have le : d ≤ k := Nat.find_min' exists_d hk
  have lek : (d:ℝ) ≤ k := by exact_mod_cast le
  exact ⟨d,fun m => ⟨fun H => Nat.find_min' exists_d H,fun H => here.mono H⟩,
    lo d e δ he hδ here,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lek 2)
      (add_nonneg he (Real.sqrt_nonneg δ))).trans hu⟩

/-- Explicit small-parameter formulation without the auxiliary +1. -/
def ExactOrder (G : Set (Poly ι)) (g : Fin n → Poly ι) (A : Mat (Fin n)) : Prop :=
  ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧
    ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e + Real.sqrt δ ≤ r →
      ∃ d : ℕ, LeastDegree G d (target g A e δ) ∧
        c < (d:ℝ)^2*(e+Real.sqrt δ) ∧ (d:ℝ)^2*(e+Real.sqrt δ) ≤ C

theorem SharpRate.order {G : Set (Poly ι)} (h : SharpRate G g A) : ExactOrder G g A := by
  obtain ⟨c,C,hc,hC,hh⟩ := h
  refine ⟨c/4,C,min c 1,by positivity,hC,lt_min hc one_pos,fun e δ he hδ hp hr => ?_⟩
  obtain ⟨d,l,lo,up⟩ := hh e δ he hδ hp (le_min_iff.mp hr).2
  have dd : 1 ≤ d := by
    by_contra! z
    have dz : d=0 := by omega
    rw [dz,Nat.cast_zero,zero_add,one_pow,one_mul] at lo
    exact lo.not_ge (le_min_iff.mp hr).1
  have dd' : 1 ≤ (d:ℝ) := by exact_mod_cast dd
  have aa : ((d:ℝ)+1)^2 ≤ 4*(d:ℝ)^2 := by nlinarith
  have bb := mul_le_mul_of_nonneg_right aa (add_nonneg he (Real.sqrt_nonneg δ))
  exact ⟨d,l,by linarith only [lo,bb],up⟩

#print axioms fixed_iff
#print axioms fixed_uniform
#print axioms sharp_of_cube
#print axioms SharpRate.order
end HD
