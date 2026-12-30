import JetCost

/-! A uniform second-order obstruction along one ray. -/

open Polynomial
noncomputable section
namespace P13.Jet

variable {ι : Type*} [Fintype ι] {h : ι → ℝ[X]} {f T : ℝ[X]} {b K : ℝ}
  {N : ℕ} {ε δ u w : ℝ} {κ : ι → Type} [∀ i, Fintype (κ i)]

private structure Regime (N : ℕ) (ε δ u w : ℝ) : Prop where
  hn : 1 ≤ N
  he : 0 ≤ ε
  hd : 0 ≤ δ
  hu : 0 ≤ u
  hu1 : u ≤ 1
  hw : 0 ≤ w
  hw1 : w ≤ 1
  hwN : w*(N:ℝ)^2 = u^2
  hwn : w*(N:ℝ)^2 ≤ u
  hwu : w ≤ u
  hew : ε ≤ w
  hdw : δ ≤ w^2

private lemma regime (hn : 1 ≤ N) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hm : ε + Real.sqrt δ ≤ u^2/(N:ℝ)^2) :
    Regime N ε δ u (u^2/(N:ℝ)^2) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith only [hn']
  let t := u^2/(N:ℝ)^2
  have ht : 0 ≤ t := by unfold t; positivity
  have htN : t*(N:ℝ)^2 = u^2 := div_mul_cancel₀ _ (by positivity)
  have htn : t*(N:ℝ)^2 ≤ u := by rw [htN]; nlinarith only [hu,hu1]
  have htu : t ≤ u := by
    have hN : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ hn'
    linarith only [htn,mul_le_mul_of_nonneg_left hN ht]
  refine ⟨hn,he,hd,hu,hu1,ht,htu.trans hu1,htN,htn,htu,?_,?_⟩
  · linarith only [hm,Real.sqrt_nonneg δ]
  · rw [← Real.sq_sqrt hd]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [he,hm]) 2

private def rayCost (b K : ℝ) : ℝ := K + K*(K+K*(10/b)+(10/b)^2)

private lemma rayCost_nonneg (hb : 0 < b) (hK : 0 ≤ K) :
    0 ≤ rayCost b K := by
  unfold rayCost
  positivity

omit [Fintype ι] in
private lemma value_small (H : Data h f T b K) (r : Regime N ε δ u w)
    {s : ℝ} (hs : b/(10*(N:ℝ)^2) ≤ s) (hs' : s ≤ b) :
    (f+C ε*T+C δ).eval s ≤ (K+K*(10/b)+(10/b)^2)*s^2 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast r.hn
  have hp : 0 < (N:ℝ) := by linarith only [hn']
  have hb := H.hb
  have hk : 0 ≤ K := zero_le_one.trans H.hK
  have ps : 0 ≤ s := le_trans (by positivity) hs
  have hw : w ≤ (10/b)*s := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    apply (r.hwn.trans r.hu1).trans
    have hh := (div_le_iff₀ (by positivity)).mp hs
    field_simp
    linarith only [hh]
  have he := r.hew.trans hw
  have hd := r.hdw.trans (pow_le_pow_left₀ r.hw hw 2)
  have hf := (le_abs_self _).trans (H.fb s ps hs')
  have ht := (le_abs_self _).trans (H.tb s ps hs')
  have hm := mul_le_mul_of_nonneg_left ht r.he
  have hn := mul_le_mul_of_nonneg_right he (mul_nonneg hk ps)
  rw [eval_add,eval_add,eval_mul,eval_C,eval_C]
  linarith only [hf,hm,hn,hd]

omit [Fintype ι] in
private lemma sq_eval (p : ∀ i, κ i → ℝ[X]) (i : ι) (s : ℝ) :
    (∑ j, (p i j)^2).eval s = ∑ j, ((p i j).eval s)^2 := by
  simp only [eval_finsetSum,eval_pow]

private lemma one_bound (H : Data h f T b K)
    (p : ∀ i, κ i → ℝ[X])
    (eq : f + C ε * T + C δ = ∑ i, h i * (∑ j, (p i j)^2))
    (i : ι) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ b) :
    (h i).eval s * (∑ j, ((p i j).eval s)^2) ≤ (f+C ε*T+C δ).eval s := by
  rw [eq,eval_finsetSum]
  simp only [eval_mul,sq_eval]
  exact Finset.single_le_sum
    (f:=fun t => (h t).eval s * (∑ j, ((p t j).eval s)^2))
    (fun t _ => mul_nonneg (H.pos t s hs hs') (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_univ i)

private lemma inact_aux (H : Data h f T b K) (r : Regime N ε δ u w)
    (p : ∀ i, κ i → ℝ[X]) (hd : ∀ i j, (p i j).natDegree ≤ N)
    (eq : f + C ε * T + C δ = ∑ i, h i * (∑ j, (p i j)^2))
    (i : ι) (hi : 0 < (h i).coeff 0) :
    (∑ j, (p i j)^2).coeff 0 ≤ rayCost b K * w^2 ∧
    |(∑ j, (p i j)^2).coeff 1| ≤ mag b (rayCost b K) * w ∧
    |(∑ j, (p i j)^2).coeff 2 - (∑ j, ((p i j).coeff 1)^2)| ≤
       mag b (rayCost b K) * (w*(N:ℝ)^2) := by
  have hk : 0 ≤ K := zero_le_one.trans H.hK
  have hb := H.hb
  have hk' : K ≤ rayCost b K := by unfold rayCost; exact le_add_of_nonneg_right (by positivity)
  have each (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ b) :
      (∑ j, ((p i j).eval s)^2) ≤ K * (f+C ε*T+C δ).eval s := by
    have g := mul_le_mul_of_nonneg_right (H.inact i hi s hs hs')
      (show 0 ≤ (∑ j, ((p i j).eval s)^2) from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_trans (by rw [one_mul,mul_assoc] at g; exact g)
      (mul_le_mul_of_nonneg_left (one_bound H p eq i s hs hs') hk)
  have hz : (∑ j, ((p i j).coeff 0)^2) ≤ rayCost b K * w^2 := by
    have h0 := each 0 le_rfl hb.le
    have hf : f.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,H.f0]
    have ht : T.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,H.t0]
    simp only [eval_add,eval_mul,eval_C,hf,ht,mul_zero,add_zero,zero_add] at h0
    simp only [coeff_zero_eq_eval_zero]
    exact h0.trans (mul_le_mul hk' r.hdw r.hd (hk.trans hk'))
  rw [quad0]
  refine ⟨hz,inactive_control (p i) r.hn hb H.hb1 (hk.trans hk')
    (hd i) r.hw (r.hwn.trans r.hu1) hz ?_⟩
  intro s hs hs'
  have ps : 0 ≤ s := le_trans (by positivity) hs
  apply (each s ps hs').trans
  have bd := mul_le_mul_of_nonneg_left (value_small H r hs hs') hk
  unfold rayCost
  linarith only [bd,mul_nonneg hk (sq_nonneg s)]

private def firstCost (b K : ℝ) : ℝ := K * (rayCost b K + mag b (rayCost b K))
private lemma firstCost_nonneg (hb : 0 < b) (hk : 0 ≤ K) : 0 ≤ firstCost b K :=
  mul_nonneg hk (add_nonneg (rayCost_nonneg hb hk) (mag_nonneg b (rayCost_nonneg hb hk)))

private lemma linearLower (H : Data h f T b K) (r : Regime N ε δ u w)
    (p : ∀ i, κ i → ℝ[X]) (hd : ∀ i j, (p i j).natDegree ≤ N)
    (eq : f + C ε * T + C δ = ∑ i, h i * (∑ j, (p i j)^2))
    (i : ι) :
    -(firstCost b K * w) ≤ (h i * (∑ j, (p i j)^2)).coeff 1 := by
  have hk : 0 ≤ K := zero_le_one.trans H.hK
  have hi0 : 0 ≤ (∑ j, (p i j)^2).coeff 0 := by
    rw [quad0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul1]
  rcases (H.h0 i).eq_or_lt with hi|hi
  · rw [←hi,zero_mul,zero_add]
    exact le_trans (neg_nonpos.mpr (mul_nonneg (firstCost_nonneg H.hb hk) r.hw))
      (mul_nonneg (H.h1 i hi.symm) hi0)
  · obtain ⟨h0,h1,_⟩ := inact_aux H r p hd eq i hi
    have u1 := mul_le_mul (H.hm i 0 (by decide)) h1 (abs_nonneg _) hk
    have u0 := mul_le_mul (H.hm i 1 (by decide))
      (h0.trans (mul_le_mul_of_nonneg_left (show w^2 ≤ w by nlinarith [r.hw,r.hw1])
        (rayCost_nonneg H.hb hk))) hi0 hk
    rw [← abs_mul] at u1
    rw [← abs_of_nonneg hi0] at u0
    rw [← abs_mul] at u0
    unfold firstCost
    linarith only [(abs_le.mp u1).1,(abs_le.mp u0).1]

private def actCost (b K m : ℝ) : ℝ := rayCost b K + K*(K + m * firstCost b K)

private lemma actCost_nonneg (hb : 0 < b) (hk : 0 ≤ K) (m : ℝ) (hm : 0 ≤ m) :
    0 ≤ actCost b K m :=
  add_nonneg (rayCost_nonneg hb hk) (mul_nonneg hk (add_nonneg hk
    (mul_nonneg hm (firstCost_nonneg hb hk))))

private lemma active_aux (H : Data h f T b K) (r : Regime N ε δ u w)
    (p : ∀ i, κ i → ℝ[X]) (hd : ∀ i j, (p i j).natDegree ≤ N)
    (eq : f + C ε * T + C δ = ∑ i, h i * (∑ j, (p i j)^2))
    (i : ι) (hi : (h i).coeff 0 = 0) (hi' : 0 < (h i).coeff 1) :
    (∑ j, (p i j)^2).coeff 0 ≤ actCost b K (Fintype.card ι)*u ∧
    |(∑ j, (p i j)^2).coeff 1| ≤ mag b (actCost b K (Fintype.card ι))*u := by
  have hk : 0 ≤ K := zero_le_one.trans H.hK
  have hb := H.hb
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := by unfold m; positivity
  have hrc := rayCost_nonneg hb hk
  have hfc := firstCost_nonneg hb hk
  have hac := actCost_nonneg hb hk m hm
  have hlin : (∑ j, (h j * (∑ l, (p j l)^2)).coeff 1) = ε*T.coeff 1 := by
    rw [← finsetSum_coeff,← eq,coeff_add,coeff_add,coeff_C_mul,H.f1]
    simp
  let z := fun j => (h j * (∑ l, (p j l)^2)).coeff 1
  have hshift : z i + firstCost b K*w ≤ ∑ j, (z j + firstCost b K*w) := by
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    exact neg_le_iff_add_nonneg.mp (linearLower H r p hd eq j)
  unfold z at hshift
  rw [Finset.sum_add_distrib, hlin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul,mul1,hi,zero_mul,zero_add] at hshift
  have hT := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans H.t1) r.he
  have hi0 : 0 ≤ (∑ j, (p i j)^2).coeff 0 := by
    rw [quad0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : (∑ j, (p i j)^2).coeff 0 ≤ actCost b K m*w := by
    have hi1 : (h i).coeff 1*(∑ j, (p i j)^2).coeff 0 ≤ (K+m*firstCost b K)*w := by
      unfold m
      linarith only [hshift,hT,mul_le_mul_of_nonneg_right r.hew hk,mul_nonneg hfc r.hw]
    have hl := mul_le_mul_of_nonneg_right (H.h1b i hi hi') hi0
    have hh := mul_le_mul_of_nonneg_left hi1 hk
    unfold actCost
    linarith only [hh,hl,mul_nonneg hrc r.hw]
  refine ⟨hz.trans (mul_le_mul_of_nonneg_left r.hwu hac),?_⟩
  rw [quad0] at hz
  refine active_control (p i) r.hn hb H.hb1 hac (hd i) r.hu r.hu1 r.hwN hz ?_
  intro s hs hs'
  have ps : 0 < s := lt_of_lt_of_le (by
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast r.hn
    have hp : 0 < (N:ℝ) := by linarith only [hn']
    positivity) hs
  have g := mul_le_mul_of_nonneg_right (H.act i hi hi' s ps.le hs')
    (show 0 ≤ (∑ j, ((p i j).eval s)^2) from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_assoc] at g
  have hsmall := g.trans (mul_le_mul_of_nonneg_left
    ((one_bound H p eq i s ps.le hs').trans (value_small H r hs hs')) hk)
  apply le_of_mul_le_mul_left _ ps
  have hc : K*(K+K*(10/b)+(10/b)^2) ≤ actCost b K m := by
    unfold actCost rayCost
    exact le_trans (le_add_of_nonneg_left hk) (le_add_of_nonneg_right
      (mul_nonneg hk (add_nonneg hk (mul_nonneg hm hfc))))
  linarith only [hsmall,mul_le_mul_of_nonneg_right hc (sq_nonneg s)]

private def secondCost (b K m : ℝ) : ℝ :=
  K * (2*mag b (rayCost b K) + rayCost b K +
    mag b (actCost b K m) + actCost b K m)

private lemma secondCost_nonneg (hb : 0 < b) (hk : 0 ≤ K) (m : ℝ) (hm : 0 ≤ m) :
    0 ≤ secondCost b K m := by
  have ra := rayCost_nonneg hb hk
  have ac := actCost_nonneg hb hk m hm
  have ma := mag_nonneg b ra
  have mb := mag_nonneg b ac
  unfold secondCost
  positivity

private lemma second (H : Data h f T b K) (r : Regime N ε δ u w)
    (p : ∀ i, κ i → ℝ[X]) (hd : ∀ i j, (p i j).natDegree ≤ N)
    (eq : f + C ε * T + C δ = ∑ i, h i * (∑ j, (p i j)^2))
    (i : ι) :
    |(h i * (∑ j, (p i j)^2)).coeff 2 - (h i).coeff 0 * (∑ j, ((p i j).coeff 1)^2) -
      (if (h i).coeff 0 = 0 ∧ (h i).coeff 1 = 0
       then (h i).coeff 2 * (∑ j, ((p i j).coeff 0)^2) else 0)| ≤
      secondCost b K (Fintype.card ι) * u := by
  have hk : 0 ≤ K := zero_le_one.trans H.hK
  have hb := H.hb
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := by unfold m; positivity
  have hi0 : 0 ≤ (∑ j, (p i j)^2).coeff 0 := by
    rw [quad0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ra := rayCost_nonneg hb hk
  have ac := actCost_nonneg hb hk m hm
  have ma := mag_nonneg b ra
  have mb := mag_nonneg b ac
  have prod {a c : ℝ} {j : ℕ} (hj : j ≤ 2) (ha : |a| ≤ c) :
      |(h i).coeff j*a| ≤ K*c := by
    rw [abs_mul]
    exact mul_le_mul (H.hm i j hj) ha (abs_nonneg _) hk
  rw [mul2]
  rcases (H.h0 i).eq_or_lt with hi|hi
  · rcases (H.h1 i hi.symm).eq_or_lt with hi'|hi'
    · rw [if_pos ⟨hi.symm,hi'.symm⟩, ← hi,← hi',zero_mul,zero_mul,zero_mul,quad0]
      simpa using mul_nonneg (secondCost_nonneg hb hk m hm) r.hu
    · rw [if_neg (fun e => hi'.ne' e.2),← hi,zero_mul,zero_mul,zero_add,sub_zero,sub_zero]
      obtain ⟨h0,h1⟩ := active_aux H r p hd eq i hi.symm hi'
      have v1 := prod (j:=1) (by decide) h1
      rw [←abs_of_nonneg hi0] at h0
      have v0 := prod (j:=2) (by decide) h0
      apply (abs_add_le _ _).trans
      apply (add_le_add v1 v0).trans
      unfold secondCost
      linarith only [mul_nonneg hk (mul_nonneg ma r.hu),mul_nonneg hk (mul_nonneg ra r.hu)]
  · rw [if_neg (fun e => hi.ne' e.1),sub_zero]
    obtain ⟨h0,h1,h2⟩ := inact_aux H r p hd eq i hi
    have v2 := prod (j:=0) (by decide) (h2.trans (mul_le_mul_of_nonneg_left r.hwn ma))
    have v1 := prod (j:=1) (by decide) (h1.trans (mul_le_mul_of_nonneg_left r.hwu ma))
    have hw2 : w^2 ≤ u := by nlinarith only [r.hw,r.hw1,r.hwu]
    rw [←abs_of_nonneg hi0] at h0
    have v0 := prod (j:=2) (by decide) (h0.trans (mul_le_mul_of_nonneg_left hw2 ra))
    have u0 := abs_le.mp v0
    have u1 := abs_le.mp v1
    have u2 := abs_le.mp v2
    have rest := mul_nonneg hk (mul_nonneg (add_nonneg mb ac) r.hu)
    dsimp [m] at rest
    unfold secondCost
    exact abs_le.mpr (by constructor <;> linarith only [u0.1,u0.2,u1.1,u1.2,u2.1,u2.2,rest])

/-- Uniform second-order ray estimate. The constant precedes the choice
of degree, perturbations and even the number of squares in each group. -/
theorem Data.estimate (H : Data h f T b K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (ε δ u : ℝ), 1 ≤ N → 0 ≤ ε → 0 ≤ δ →
      0 ≤ u → u ≤ 1 → ε + Real.sqrt δ ≤ u^2/(N:ℝ)^2 →
      ∀ (κ : ι → Type) [∀ i, Fintype (κ i)] (p : ∀ i, κ i → ℝ[X]),
      (∀ i j, (p i j).natDegree ≤ N) →
      f + C ε * T + C δ = ∑ i, h i * (∑ j, (p i j)^2) →
      |f.coeff 2 - (∑ i, (h i).coeff 0 * (∑ j, ((p i j).coeff 1)^2)) -
        (∑ i, (if (h i).coeff 0 = 0 ∧ (h i).coeff 1 = 0
          then (h i).coeff 2 * (∑ j, ((p i j).coeff 0)^2) else 0))| ≤ A*u := by
  have hk : 0 ≤ K := zero_le_one.trans H.hK
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := by unfold m; positivity
  have hc := secondCost_nonneg H.hb hk m hm
  refine ⟨K+m*secondCost b K m,add_nonneg hk (mul_nonneg hm hc),?_⟩
  intro N ε δ u hn he hd hu hu1 huδ κ hkappa p hpd eq
  have r := regime hn he hd hu hu1 huδ
  have he2 : |ε*T.coeff 2| ≤ K*u := by
    rw [abs_mul,abs_of_nonneg he,mul_comm K u]
    exact mul_le_mul (r.hew.trans r.hwu) H.t2 (abs_nonneg _) hu
  have term := second H r p hpd eq
  have e2 : (∑ i, (h i * (∑ j, (p i j)^2)).coeff 2) = f.coeff 2 + ε*T.coeff 2 := by
    rw [← finsetSum_coeff,← eq,coeff_add,coeff_add,coeff_C_mul]
    simp
  have upper := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (abs_le.mp (term i)).2)
  have lower := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (abs_le.mp (term i)).1)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,e2] at upper lower
  unfold m
  exact abs_le.mpr (by constructor <;> linarith only [upper,lower,
    (abs_le.mp he2).1,(abs_le.mp he2).2])

#print axioms Data.estimate
end P13.Jet

