import HDAffine
import HDTools
noncomputable section
open Polynomial P13.Jet
namespace HD
variable {κ ι τ : Type} [Fintype κ]
variable {E : κ → κ → Prop} {A B : Mat κ}

lemma form_sum (A B : Mat κ) (v : κ → ℝ) :
    form (A+B) v = form A v + form B v := by
  simp only [form,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma form_scale (A : Mat κ) (c : ℝ) (v : κ → ℝ) :
    form (fun i j => c*A i j) v = c * form A v := by
  simp only [form,Finset.mul_sum,mul_assoc]

lemma InCone.sum (ha : InCone E A) (hb : InCone E B) : InCone E (A+B) := by
  obtain ⟨U,hu,pu,d,e⟩ := ha
  obtain ⟨V,hv,pv,f,g⟩ := hb
  refine ⟨U+V,fun i j => ?_,fun v => ?_,fun i j => ?_,fun i j h => ?_⟩
  · simp only [Pi.add_apply,hu i j,hv i j]
  · rw [form_sum]; exact add_nonneg (pu v) (pv v)
  · simp only [Pi.add_apply]; linarith only [d i j,f i j]
  · simp only [Pi.add_apply]; linarith only [e i j h,g i j h]

lemma InCone.scale {c : ℝ} (ha : InCone E A) (hc : 0 ≤ c) :
    InCone E (fun i j => c*A i j) := by
  obtain ⟨U,hu,pu,d,e⟩ := ha
  refine ⟨fun i j => c*U i j,fun i j => ?_,fun v => ?_,fun i j => ?_,fun i j h => ?_⟩
  · simp only [hu i j]
  · rw [form_scale]; exact mul_nonneg hc (pu v)
  · simpa using mul_le_mul_of_nonneg_left (d i j) hc
  · simpa using mul_le_mul_of_nonneg_left (e i j h) hc

def Model (E : κ → κ → Prop) (f : (κ → ℝ) → ℝ) : Prop :=
  ∃ A, InCone E A ∧ Symm A ∧ ∀ v : κ → ℝ, (∀ i, 0 < v i) → form A v = f v

variable {f g : (κ → ℝ) → ℝ}
lemma Model.congr (h : Model E f) (he : ∀ v, (∀ i, 0 < v i) → f v = g v) :
    Model E g := by
  obtain ⟨A,a,b,c⟩ := h
  exact ⟨A,a,b,fun v hv => (c v hv).trans (he v hv)⟩

lemma Model.zero : Model E (fun _ => 0) := by
  refine ⟨0,⟨0,fun _ _ => rfl,?_,?_,?_⟩,fun _ _ => rfl,?_⟩ <;> simp [Positive,form]

lemma Model.plus (a : Model E f) (b : Model E g) : Model E (fun v => f v + g v) := by
  obtain ⟨U,hu,pu,d⟩ := a
  obtain ⟨V,hv,pv,e⟩ := b
  refine ⟨U+V,hu.sum hv,fun i j => ?_,fun v hv => ?_⟩
  · simp only [Pi.add_apply,pu i j,pv i j]
  · rw [form_sum,d v hv,e v hv]

lemma Model.scale (a : Model E f) (c : ℝ) (hc : 0 ≤ c) : Model E (fun v => c*f v) := by
  obtain ⟨U,hu,pu,d⟩ := a
  refine ⟨_,hu.scale hc,fun i j => ?_,fun v hv => ?_⟩
  · simp only [pu i j]
  · rw [form_scale,d v hv]

lemma Model.all [Fintype τ] {q : τ → (κ → ℝ) → ℝ} (h : ∀ i, Model E (q i)) :
    Model E (fun v => ∑ i, q i v) := by
  classical
  suffices hh : ∀ s : Finset τ, Model E (fun v => ∑ i ∈ s, q i v) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Model.zero (E:=E))
  | @insert i s hni ih =>
    exact ((h i).plus ih).congr (fun v _ => by rw [Finset.sum_insert hni])

lemma prod_form (a b v : κ → ℝ) :
    form (fun i j => a i*b j) v = (∑ i,a i*v i)*(∑ j,b j*v j) := by
  unfold form
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma Model.linear (a : κ → ℝ) : Model E (fun v => (∑ i,a i*v i)^2) := by
  let U : Mat κ := fun i j => a i*a j
  have s : Symm U := fun i j => mul_comm _ _
  have e : ∀ v, form U v = (∑ i,a i*v i)^2 := fun v => by
    rw [sq,← prod_form]
  exact ⟨U,⟨U,s,fun v => (e v).symm ▸ sq_nonneg _,fun _ _ => by simp,
    fun _ _ _ => by simp⟩,s,fun v _ => e v⟩

lemma Model.edge (i j : κ) (h : E i j) (h' : E j i) :
    Model E (fun v => v i*v j) := by
  classical
  let U : Mat κ := fun a b => spike i a * spike j b
  let V : Mat κ := fun a b => spike j a * spike i b
  have prod (l : κ) (v : κ → ℝ) : ∑ a, spike l a * v a = v l := by simp [spike]
  have formU (v) : form U v = v i * v j := by unfold U; rw [prod_form,prod,prod]
  have formV (v) : form V v = v j * v i := by unfold V; rw [prod_form,prod,prod]
  have s : Symm (U+V) := by
    intro a b
    simp only [Pi.add_apply,U,V]
    ring
  have hpos (a b) : 0 ≤ (U+V) a b := by
    simp only [Pi.add_apply,U,V,spike]
    split_ifs <;> norm_num
  have hzero (a b) (l : ¬ E a b) : (U+V) a b = 0 := by
    simp only [Pi.add_apply,U,V,spike]
    split_ifs <;> first | (solve | norm_num) | (subst_vars; contradiction)
  have t : InCone E (U+V) := by
    refine ⟨0,fun _ _ => rfl,?_,fun a b => ?_,fun a b l => ?_⟩
    · simp [Positive,form]
    · simpa using hpos a b
    · simp [hzero a b l]
  refine ⟨_,t.scale (by norm_num : (0:ℝ) ≤ 1/2),fun a b => by simp only [s a b],fun v _ => ?_⟩
  rw [form_scale,form_sum,formU,formV]
  ring

variable {o : ι → ℝ} {V : κ → ι → ℝ} {q : Poly ι} {g₀ : κ → Poly ι}

def singular (o : ι → ℝ) (V : κ → ι → ℝ) (q : Poly ι) (v : κ → ℝ) : ℝ :=
  if (path o V v q).coeff 0 = 0 ∧ (path o V v q).coeff 1 = 0 then
    (path o V v q).coeff 2 else 0

lemma Kind.singular_model (k : Kind o g₀ E q) (ch : Chart o V g₀)
    (sym : ∀ i j, E i j → E j i) : Model E (singular o V q) := by
  cases k with
  | pos q h =>
    exact Model.zero.congr (fun v _ => by simp [singular,h.ne'])
  | single i q h =>
    apply Model.zero.congr
    intro v hv
    simp [singular,mul1,ch.vanish,ch.rightInv,(hv i).ne',h.ne']
  | pair i j e q h =>
    apply ((Model.edge i j e (sym i j e)).scale (MvPolynomial.eval o q) h.le).congr
    intro v hv
    unfold singular
    rw [map_mul,map_mul]
    simp only [mul2,mul1,mul0,path_zero,ch.vanish,ch.rightInv]
    simp
    ring
  | higher i j k q _ =>
    apply Model.zero.congr
    intro v _
    unfold singular
    simp only [map_mul]
    simp only [mul2,mul1,mul0,path_zero,ch.vanish]
    simp

theorem linear_model (o : ι → ℝ) (V : κ → ι → ℝ) (q : Poly ι) :
    Model E (fun v => ((path o V v q).coeff 1)^2) := by
  obtain ⟨a,h⟩ := path_linear o V q
  exact (Model.linear a).congr (fun v _ => by rw [h])
end HD
