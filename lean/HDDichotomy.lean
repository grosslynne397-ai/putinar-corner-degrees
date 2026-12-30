import HDResult
import HDGrouped
import HDArch

/-! Exact quantitative formulations. Every term of a grouped certificate
is checked in the original total-degree convention. -/
noncomputable section
namespace HD
variable {ι τ : Type} [Fintype τ] {n : ℕ}
variable {h : τ → Poly ι} {g : Fin n → Poly ι} {E : Fin n → Fin n → Prop}
  {o : ι → ℝ} {V : Fin n → ι → ℝ} {A : Mat (Fin n)}

def Dichotomy (h : τ → Poly ι) (g : Fin n → Poly ι)
    (E : Fin n → Fin n → Prop) (A : Mat (Fin n)) : Prop :=
  ((∃ d, Grouped h d (quadratic g A)) ↔ InCone E A) ∧
  ((InCone E A ∧ ∃ b, ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → Grouped h b (target g A e δ)) ∨
   (¬ InCone E A ∧ (∀ d, ¬ Grouped h d (quadratic g A)) ∧
     ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧
       ∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → 0 < e+δ → e + Real.sqrt δ ≤ r →
         ∃ d : ℕ, (∀ b : ℕ, Grouped h b (target g A e δ) ↔ d ≤ b) ∧
           c < (d:ℝ)^2*(e+Real.sqrt δ) ∧ (d:ℝ)^2*(e+Real.sqrt δ) ≤ C))

theorem dichotomy_of_cube (rate : CubeRate n) (s : Corner h g E o V)
    (hs : Symm A) (ha : Copositive A) : Dichotomy h g E A := by
  classical
  have iff1 : (∃ d, Grouped h d (quadratic g A)) ↔ InCone E A := by
    rw [← fixed_iff s hs]
    exact exists_congr (fun _ => grouped_iff s.one)
  refine ⟨iff1,?_⟩
  by_cases hh : InCone E A
  · obtain ⟨b,hb⟩ := fixed_uniform s hh
    exact Or.inl ⟨hh,b,fun e δ he hδ => (grouped_iff s.one).mpr (hb e δ he hδ)⟩
  · obtain ⟨a,b,r,ha,hb,hr,hu⟩ := (sharp_of_cube s hs ha hh rate).order
    refine Or.inr ⟨hh,fun d dx => hh (iff1.mp ⟨d,dx⟩),a,b,r,ha,hb,hr,?_⟩
    intro e δ he hδ hp h1
    obtain ⟨d,hmin,hlo,hup⟩ := hu e δ he hδ hp h1
    exact ⟨d,fun l => (grouped_iff s.one).trans (hmin l),hlo,hup⟩

/-- Matching bounds for the residual constant needed at degree d, phrased
without an attainment assumption. -/
theorem phase (rate : CubeRate n) (s : Corner h g E o V)
    (hs : Symm A) (ha : Copositive A) (bad : ¬ InCone E A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 1 ≤ d ∧
      (∀ e δ : ℝ, 0 ≤ e → 0 ≤ δ → (d:ℝ)^2*e ≤ c → Grouped h d (target g A e δ) →
        c^2 < (d:ℝ)^4*δ) ∧
      (∀ e : ℝ, 0 ≤ e → Grouped h d (target g A e (C^2/(d:ℝ)^4))) ∧
      (∀ e : ℝ, C ≤ (d:ℝ)^2*e → Grouped h d (target g A e 0)) := by
  obtain ⟨c,hc,lo⟩ := outside s.chart s.sym s.kind s.one hs bad
  obtain ⟨C,hC,up⟩ := upperPair rate s.arch g s.singles A ha
  obtain ⟨l,ht⟩ := (show InMod (Set.range h) (total g) from InMod.all s.singles)
  obtain ⟨m,hm⟩ := exists_nat_gt C
  refine ⟨c/8,C,by positivity,hC,max 1 (max l m),fun d hd => ?_⟩
  have dl : l ≤ d := by omega
  have dd : 1 ≤ d := by omega
  have dr : 1 ≤ (d:ℝ) := by exact_mod_cast dd
  have dp : (0:ℝ) < d := by linarith
  have cd : C ≤ (d:ℝ)^2 := by
    have hmd : (m:ℝ) ≤ d := by exact_mod_cast (show m ≤ d by omega)
    nlinarith
  let x := C / (d:ℝ)^2
  have xp : 0 < x := by unfold x; positivity
  have xl : x ≤ 1 := (div_le_one (by positivity)).mpr cd
  have dx : (d:ℝ)^2 * x = C := mul_div_cancel₀ _ (by positivity)
  have get (e δ : ℝ) (he : 0 ≤ e) (hd' : 0 ≤ δ) (hp : 0 < e+δ)
      (he1 : e ≤ 1) (hd1 : δ ≤ 1) (hx : e + Real.sqrt δ = x) :
      Cert (Set.range h) d (target g A e δ) := by
    obtain ⟨k,hk,hu⟩ := up e δ he hd' hp he1 hd1
    rw [hx, ← dx] at hu
    have kd := le_of_mul_le_mul_right hu xp
    have kdr : (k:ℝ) ≤ d := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact hk.mono (by exact_mod_cast kdr)
  refine ⟨dd,?_,?_,?_⟩
  · intro e δ he hδ sm H
    have low := lo d e δ he hδ ((grouped_iff s.one).mp H)
    have u : ((d:ℝ)+1)^2 ≤ 4*(d:ℝ)^2 := by nlinarith
    have y : c/8 < (d:ℝ)^2 * Real.sqrt δ := by
      linarith only [sm,low,mul_le_mul_of_nonneg_right u (add_nonneg he (Real.sqrt_nonneg δ))]
    have z := pow_lt_pow_left₀ y (by positivity) (by decide : 2 ≠ 0)
    rwa [mul_pow,Real.sq_sqrt hδ, ← pow_mul] at z
  · intro e he
    have h0 := get 0 (x^2) le_rfl (sq_nonneg _) (by positivity) zero_le_one
      (by nlinarith) (by rw [zero_add,Real.sqrt_sq xp.le])
    have h1 := h0.plus (Cert.scale e he (ht.mono dl))
    apply (grouped_iff s.one).mpr
    have xx : C^2/(d:ℝ)^4 = x^2 := by unfold x; rw [div_pow,← pow_mul]
    rw [xx]
    unfold target at h1 ⊢
    rw [map_zero,zero_mul,add_zero,add_right_comm] at h1
    exact h1
  · intro e he
    have ex : x ≤ e := (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact he)
    have h0 := get x 0 xp.le le_rfl (by positivity) xl zero_le_one (by simp)
    have h1 := h0.plus (Cert.scale (e-x) (sub_nonneg.mpr ex) (ht.mono dl))
    apply (grouped_iff s.one).mpr
    unfold target at h1 ⊢
    rw [map_sub] at h1
    convert h1 using 1
    ring

#print axioms dichotomy_of_cube
#print axioms phase
end HD
