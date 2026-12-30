import HDResult
import HDGrouped

/-!
# Fixed higher-order terms

A term vanishing through order two along the normal slice leaves the
local obstruction unchanged. If that term already has a certificate, its
fixed degree is absorbed into the upper bound. The sum of the active
coordinates cubed is a particular example.
-/

noncomputable section
namespace HD
open P13.Jet
variable {ι τ : Type} [Fintype τ] {n : ℕ}
variable {h : τ → Poly ι} {g : Fin n → Poly ι} {E : Fin n → Fin n → Prop}
  {o : ι → ℝ} {V : Fin n → ι → ℝ} {A : Mat (Fin n)}

def VanishesThroughTwo (o : ι → ℝ) (V : Fin n → ι → ℝ) (r : Poly ι) : Prop :=
  ∀ v, (path o V v r).coeff 0 = 0 ∧ (path o V v r).coeff 1 = 0 ∧
    (path o V v r).coeff 2 = 0

def HigherRate (h : τ → Poly ι) (g : Fin n → Poly ι) (A : Mat (Fin n)) (r : Poly ι) :
    Prop :=
  ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < t₀ ∧
    ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e+Real.sqrt δ ≤ t₀ →
      ∃ d : ℕ, (∀ m : ℕ, Grouped h m (target g A e δ + r) ↔ d ≤ m) ∧
        c < (d:ℝ)^2*(e+Real.sqrt δ) ∧ (d:ℝ)^2*(e+Real.sqrt δ) ≤ C

/-- The lower bound does not require the higher-order term to be in the module. -/
theorem higher_lower (s : Corner h g E o V) (hs : Symm A) (bad : ¬ InCone E A)
    (r : Poly ι) (hz : VanishesThroughTwo o V r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (e δ : ℝ), 0 ≤ e → 0 ≤ δ →
      Cert (Set.range h) d (target g A e δ + r) →
      c < ((d:ℝ)+1)^2*(e + Real.sqrt δ) := by
  obtain ⟨a,ha,sep⟩ := separation hs bad
  have adm (v) (hv : v ∈ tests (Fin n)) :
      Admissible h o V (quadratic g A+r) (total g) v := by
    obtain ⟨g₁,g₂,g₃,g₄⟩ := s.chart.ready A s.kind v (test_pos hv)
    refine ⟨g₁,?_,?_,g₄⟩
    · rw [map_add,Polynomial.coeff_add,g₂,(hz v).1,zero_add]
    · rw [map_add,Polynomial.coeff_add,g₃,(hz v).2.1,zero_add]
  have apart : ∀ (η : τ → Type) [∀ i,Fintype (η i)] (q : ∀ i, η i → Poly ι),
      ¬ ∀ v ∈ tests (Fin n), |(path o V v (quadratic g A+r)).coeff 2 -
        visible h o V q v| ≤ a := by
    intro η inst q close
    obtain ⟨B,hb,sb,eu⟩ := visible_model s.chart s.sym s.kind q
    apply sep B hb sb
    intro v hv
    have hcl := close v hv
    rw [map_add,Polynomial.coeff_add,s.chart.second A v,(hz v).2.2,add_zero] at hcl
    rw [eu v (test_pos hv)]
    exact hcl
  obtain ⟨c,hc,hl⟩ := jetGap s.one (tests (Fin n)) adm a ha apart
  refine ⟨c,hc,fun d e δ he hd H => hl d e δ he hd ?_⟩
  convert H using 1
  unfold target
  ring

theorem higher_of_cube (rate : CubeRate n) (s : Corner h g E o V)
    (hs : Symm A) (cop : Copositive A) (bad : ¬ InCone E A)
    (r : Poly ι) (hr : InMod (Set.range h) r) (hz : VanishesThroughTwo o V r) :
    HigherRate h g A r := by
  classical
  obtain ⟨c,hc,lo⟩ := higher_lower s hs bad r hz
  obtain ⟨C,hC,up⟩ := upperPair rate s.arch g s.singles A cop
  obtain ⟨l,hl⟩ := hr
  refine ⟨c/4,C+(l:ℝ)^2,min c 1,by positivity,by positivity,lt_min hc one_pos,?_⟩
  intro e δ he hd hp hsmall
  obtain ⟨h0,h1⟩ := le_min_iff.mp hsmall
  have hd1 : δ ≤ 1 := by nlinarith only [Real.sq_sqrt hd,Real.sqrt_nonneg δ,h1,he]
  have hn : 0 ≤ e+Real.sqrt δ := add_nonneg he (Real.sqrt_nonneg δ)
  obtain ⟨k,hk,hu⟩ := up e δ he hd hp (by linarith [Real.sqrt_nonneg δ]) hd1
  have hcert : Cert (Set.range h) (max k l) (target g A e δ + r) := hk.add hl
  have ex : ∃ d, Cert (Set.range h) d (target g A e δ + r) := ⟨_,hcert⟩
  let d := Nat.find ex
  have here : Cert (Set.range h) d (target g A e δ + r) := Nat.find_spec ex
  have hmin : ∀ m, Grouped h m (target g A e δ + r) ↔ d ≤ m := by
    intro m
    rw [grouped_iff s.one]
    exact ⟨fun H => Nat.find_min' ex H,fun H => here.mono H⟩
  have hlow := lo d e δ he hd here
  have dd : 1 ≤ d := by
    by_contra! z
    have dz : d = 0 := by omega
    rw [dz,Nat.cast_zero,zero_add,one_pow,one_mul] at hlow
    exact hlow.not_ge h0
  have dd' : 1 ≤ (d:ℝ) := by exact_mod_cast dd
  have ha : ((d:ℝ)+1)^2 ≤ 4*(d:ℝ)^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right ha hn
  refine ⟨d,hmin,by linarith only [hlow,hb],?_⟩
  have dl : d ≤ max k l := Nat.find_min' ex hcert
  rcases le_max_iff.mp dl with hdk | hdl
  · have le : (d:ℝ) ≤ k := by exact_mod_cast hdk
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 2)
      hn).trans hu).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have le : (d:ℝ) ≤ l := by exact_mod_cast hdl
    have ls := pow_le_pow_left₀ (by positivity) le 2
    exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans
      (ls.trans (le_add_of_nonneg_left hC.le))

theorem Chart.cubic_zero (ch : Chart o V g) : VanishesThroughTwo o V ((total g)^3) := by
  intro v
  have h0 : (path o V v (total g)).coeff 0 = 0 := by simp [total,ch.vanish]
  rw [show (total g)^3 = total g * total g * total g by ring,map_mul,map_mul]
  simp only [mul2,mul1,mul0,h0,mul_zero,zero_mul,zero_add,and_self]

theorem cubic_of_cube (rate : CubeRate n) (s : Corner h g E o V)
    (hs : Symm A) (cop : Copositive A) (bad : ¬ InCone E A) :
    HigherRate h g A ((total g)^3) := by
  apply higher_of_cube rate s hs cop bad _ _ s.chart.cubic_zero
  have h1 : InMod (Set.range h) (total g) := InMod.all s.singles
  rw [show (total g)^3 = total g * (total g)^2 by ring]
  exact h1.mulSq _

#print axioms higher_lower
#print axioms higher_of_cube
#print axioms Chart.cubic_zero
#print axioms cubic_of_cube

end HD

