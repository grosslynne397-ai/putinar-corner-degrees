import HDBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Arithmetic for degree-bounded certificates. -/
noncomputable section
namespace HD
open MvPolynomial
variable {ι κ : Type} {G : Set (Poly ι)} {n m : ℕ} {p q : Poly ι}
theorem Cert.zero : Cert G n 0 := by
  have h := Cert.scale 0 le_rfl (Cert.one (G := G))
  simpa using (h.mono (Nat.zero_le n))

theorem Cert.const {c : ℝ} (hc : 0 ≤ c) : Cert G n (C c) := by
  simpa using (Cert.scale c hc (Cert.one (G:=G))).mono (Nat.zero_le n)

theorem Cert.plus (a : Cert G n p) (b : Cert G n q) : Cert G n (p+q) :=
  (a.add b).mono (by omega)

theorem Cert.fin {s : Finset κ} {f : κ → Poly ι} (h : ∀ i ∈ s, Cert G n (f i)) :
    Cert G n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Cert.zero (G:=G) (n:=n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).plus (ih (fun j hj => h j (by simp [hj])))

theorem Cert.all [Fintype κ] {f : κ → Poly ι} (h : ∀ i, Cert G n (f i)) :
    Cert G n (∑ i, f i) := Cert.fin (fun i _ => h i)

theorem Cert.sq (p : Poly ι) : Cert G (2*p.totalDegree) (p^2) := by
  simpa using (Cert.one (G:=G)).mulSq p

theorem InMod.plus (a : InMod G p) (b : InMod G q) : InMod G (p+q) := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  exact ⟨_,h.add k⟩

theorem InMod.scale (c : ℝ) (hc : 0 ≤ c) (a : InMod G p) : InMod G (C c * p) := by
  obtain ⟨n,h⟩ := a
  exact ⟨_,h.scale c hc⟩

theorem InMod.square (p : Poly ι) : InMod G (p^2) := ⟨_,Cert.sq p⟩

theorem InMod.all [Fintype κ] {f : κ → Poly ι} (h : ∀ i, InMod G (f i)) :
    InMod G (∑ i, f i) := by
  classical
  choose d hd using h
  exact ⟨Finset.univ.sup d, Cert.all (fun i => (hd i).mono (Finset.le_sup (f:=d) (Finset.mem_univ i)))⟩

theorem InMod.gen {p : Poly ι} (h : p ∈ G) : InMod G p :=
  ⟨_,Cert.gen p h⟩

theorem InMod.mulSq (a : InMod G p) (q : Poly ι) : InMod G (p*q^2) := by
  obtain ⟨n,h⟩ := a
  exact ⟨_,h.mulSq q⟩

theorem InMod.const {c : ℝ} (hc : 0 ≤ c) : InMod G (C c) :=
  ⟨0,Cert.const hc⟩

theorem degree_cert (h : Cert G n p) : p.totalDegree ≤ n := by
  induction h with
  | one => simp
  | gen => exact le_rfl
  | add _ _ i j => exact (totalDegree_add _ _).trans (max_le_max i j)
  | scale _ _ _ i => exact (totalDegree_mul _ _).trans (by simpa using i)
  | mulSq _ _ i => exact (totalDegree_mul _ _).trans (Nat.add_le_add i (totalDegree_pow _ _))
  | mono _ h i => exact i.trans h

/-- The fixed coefficients in an ideal-square expansion have a common
diagonal majorant in the module order. -/
def Majorizes (G : Set (Poly ι)) (S p : Poly ι) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ InMod G (C c * S + p) ∧ InMod G (C c * S - p)

theorem Majorizes.add {S : Poly ι} (a : Majorizes G S p) (b : Majorizes G S q) :
    Majorizes G S (p+q) := by
  obtain ⟨c,hc,u,v⟩ := a
  obtain ⟨d,hd,w,z⟩ := b
  refine ⟨c+d,add_nonneg hc hd,?_,?_⟩
  · rw [map_add,show (C c+C d)*S+(p+q)=(C c*S+p)+(C d*S+q) by ring]
    exact u.plus w
  · rw [map_add,show (C c+C d)*S-(p+q)=(C c*S-p)+(C d*S-q) by ring]
    exact v.plus z

theorem Majorizes.fin {S : Poly ι} (s : Finset κ) {f : κ → Poly ι}
    (h : ∀ i ∈ s, Majorizes G S (f i)) : Majorizes G S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,le_rfl,by simpa using (show InMod G 0 from ⟨0,Cert.zero⟩),
      by simpa using (show InMod G 0 from ⟨0,Cert.zero⟩)⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

def mass [Fintype κ] (u : κ → Poly ι) : Poly ι := ∑ i, (u i)^2
def total [Fintype κ] (u : κ → Poly ι) : Poly ι := ∑ i, u i

theorem except [Fintype κ] (u : κ → Poly ι) (i : κ) (h : ∀ j, InMod G (u j)) :
    InMod G (total u - u i) := by
  classical
  have a : total u - u i = ∑ j ∈ Finset.univ.erase i, u j := by
    rw [sub_eq_iff_eq_add, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rfl
  choose d hd using h
  rw [a]
  exact ⟨Finset.univ.sup d, Cert.fin (fun j _ => (hd j).mono (Finset.le_sup (f:=d) (Finset.mem_univ j)))⟩

theorem majorizeTerm [Fintype κ] (arch : Bounded G) (u : κ → Poly ι)
    (i j : κ) (w : Poly ι) : Majorizes G (mass u) (w*u i*u j) := by
  obtain ⟨B,hB,h⟩ := arch (w^2)
  have ex (l : κ) : InMod G (mass u - (u l)^2) :=
    except (fun z => (u z)^2) l (fun z => InMod.square _)
  have common := ((InMod.scale B hB.le (ex i)).plus (ex j)).plus (h.mulSq (u i))
  refine ⟨(B+1)/2,by positivity,?_,?_⟩
  · have z := InMod.scale (1/2) (by norm_num) (common.plus (InMod.square (w*u i+u j)))
    rw [show C ((B+1)/2) = C (1/2) * (C B + (1:Poly ι)) by
      rw [show (B+1)/2=(1/2)*(B+1) by ring,map_mul,map_add,map_one]]
    convert z using 1
    have hh : (C (1/2 : ℝ) : Poly ι) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul, show (1/2:ℝ)*2=1 by norm_num,map_one]
    linear_combination -(w*u i*u j) * hh
  · have z := InMod.scale (1/2) (by norm_num) (common.plus (InMod.square (w*u i-u j)))
    rw [show C ((B+1)/2) = C (1/2) * (C B + (1:Poly ι)) by
      rw [show (B+1)/2=(1/2)*(B+1) by ring,map_mul,map_add,map_one]]
    convert z using 1
    have hh : (C (1/2 : ℝ) : Poly ι) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul, show (1/2:ℝ)*2=1 by norm_num,map_one]
    linear_combination (w*u i*u j) * hh

theorem majorize [Fintype κ] (arch : Bounded G) (u : κ → Poly ι)
    (w : κ → κ → Poly ι) : Majorizes G (mass u) (∑ i, ∑ j, w i j * u i * u j) :=
  Majorizes.fin _ (fun i _ => Majorizes.fin _ (fun j _ => majorizeTerm arch u i j _))
end HD

