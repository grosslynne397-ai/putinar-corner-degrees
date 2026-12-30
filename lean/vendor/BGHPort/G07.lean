-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G06
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Pairing

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.Atoms
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Analysis/Atoms.lean

  The uniform scale-resolved Euclidean atom theorem.
-/









open Set
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- A countable Euclidean square decomposition with prescribed dilation and radius cap. -/
structure EuclideanAtomFamily {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (A radiusCap C : ℝ) (B : ℕ) where
  root : ℕ → ((Fin n → ℝ) → ℝ)
  active : Set ℕ
  center : ℕ → (Fin n → ℝ)
  radius : ℕ → ℝ
  root_eq_zero_of_not_active : ∀ i, i ∉ active → root i = 0
  radius_pos : ∀ i, i ∈ active → 0 < radius i
  radius_le_cap : ∀ i, i ∈ active → radius i ≤ radiusCap
  root_contDiff : ∀ i, ContDiff ℝ 4 (root i)
  root_compact_support : ∀ i, HasCompactSupport (root i)
  supported : ∀ i, Function.support (root i) ⊆ Metric.ball (center i) (radius i)
  square_identity : ∀ x, HasSum (fun i ↦ root i x ^ 2) (u x)
  dilated_overlap : ∀ x (s : Finset ℕ),
    Set.ncard {i | i ∈ s ∧ i ∈ active ∧ x ∈ Metric.ball (center i) (A * radius i)} ≤ B
  scaled_jets : ∀ i j, j ≤ 4 → ∀ x,
    ‖iteratedFDeriv ℝ j (root i) x‖ * radius i ^ j ≤ C * radius i ^ 2
/-- Combine two atom families by a disjoint countable reindexing.  The overlap budgets add and
the common jet bound is the larger of the two bounds. -/
noncomputable def EuclideanAtomFamily.add {n : ℕ}
    {u v : (Fin n → ℝ) → ℝ} {A radiusCap C₁ C₂ : ℝ} {B₁ B₂ : ℕ}
    (left : EuclideanAtomFamily u A radiusCap C₁ B₁)
    (right : EuclideanAtomFamily v A radiusCap C₂ B₂) :
    EuclideanAtomFamily (fun x ↦ u x + v x) A radiusCap (max C₁ C₂) (B₁ + B₂) := by
  let e : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat
  let whichRoot : ℕ ⊕ ℕ → ((Fin n → ℝ) → ℝ) := Sum.elim left.root right.root
  let whichActive : ℕ ⊕ ℕ → Prop := Sum.elim (fun i ↦ i ∈ left.active)
    (fun i ↦ i ∈ right.active)
  let whichCenter : ℕ ⊕ ℕ → (Fin n → ℝ) := Sum.elim left.center right.center
  let whichRadius : ℕ ⊕ ℕ → ℝ := Sum.elim left.radius right.radius
  refine {
    root := fun k ↦ whichRoot (e.symm k)
    active := {k | whichActive (e.symm k)}
    center := fun k ↦ whichCenter (e.symm k)
    radius := fun k ↦ whichRadius (e.symm k)
    root_eq_zero_of_not_active := ?_
    radius_pos := ?_
    radius_le_cap := ?_
    root_contDiff := ?_
    root_compact_support := ?_
    supported := ?_
    square_identity := ?_
    dilated_overlap := ?_
    scaled_jets := ?_
  }
  · intro k hk
    cases hq : e.symm k with
    | inl i =>
        exact left.root_eq_zero_of_not_active i (by
          intro hi
          exact hk (by simpa [whichActive, hq]))
    | inr i =>
        exact right.root_eq_zero_of_not_active i (by
          intro hi
          exact hk (by simpa [whichActive, hq]))
  · intro k hk
    cases hq : e.symm k with
    | inl i => exact left.radius_pos i (by simpa [whichActive, hq] using hk)
    | inr i => exact right.radius_pos i (by simpa [whichActive, hq] using hk)
  · intro k hk
    cases hq : e.symm k with
    | inl i => exact left.radius_le_cap i (by simpa [whichActive, hq] using hk)
    | inr i => exact right.radius_le_cap i (by simpa [whichActive, hq] using hk)
  · intro k
    cases hq : e.symm k with
    | inl i => exact left.root_contDiff i
    | inr i => exact right.root_contDiff i
  · intro k
    cases hq : e.symm k with
    | inl i => exact left.root_compact_support i
    | inr i => exact right.root_compact_support i
  · intro k
    cases hq : e.symm k with
    | inl i => exact left.supported i
    | inr i => exact right.supported i
  · intro x
    let f : ℕ ⊕ ℕ → ℝ := Sum.elim
      (fun i ↦ left.root i x ^ 2) (fun i ↦ right.root i x ^ 2)
    have hsum : HasSum f (u x + v x) := HasSum.sum
      (by simpa [f] using left.square_identity x)
      (by simpa [f] using right.square_identity x)
    have hreindexed : HasSum (f ∘ e.symm) (u x + v x) :=
      (e.symm.hasSum_iff).2 hsum
    convert hreindexed using 1
    funext k
    cases hq : e.symm k <;> simp [whichRoot, f, hq]
  · intro x s
    let sLeft : Finset ℕ := s.preimage (fun i ↦ e (Sum.inl i))
      (e.injective.comp Sum.inl_injective).injOn
    let sRight : Finset ℕ := s.preimage (fun i ↦ e (Sum.inr i))
      (e.injective.comp Sum.inr_injective).injOn
    let leftTarget : Set ℕ := {i | i ∈ sLeft ∧ i ∈ left.active ∧
      x ∈ Metric.ball (left.center i) (A * left.radius i)}
    let rightTarget : Set ℕ := {i | i ∈ sRight ∧ i ∈ right.active ∧
      x ∈ Metric.ball (right.center i) (A * right.radius i)}
    let target : Set ℕ := {k | k ∈ s ∧ whichActive (e.symm k) ∧
      x ∈ Metric.ball (whichCenter (e.symm k)) (A * whichRadius (e.symm k))}
    have htarget : target = e '' (Sum.inl '' leftTarget ∪ Sum.inr '' rightTarget) := by
      ext k
      constructor
      · intro hk
        rcases hk with ⟨hks, hka, hkball⟩
        cases hq : e.symm k with
        | inl i =>
            have hek : e (Sum.inl i) = k := by
              rw [← hq]
              exact e.apply_symm_apply k
            refine ⟨Sum.inl i, Or.inl ⟨i, ?_, rfl⟩, hek⟩
            refine ⟨?_, ?_, ?_⟩
            · simpa [sLeft, hek]
            · simpa [whichActive, hq] using hka
            · simpa [whichCenter, whichRadius, hq] using hkball
        | inr i =>
            have hek : e (Sum.inr i) = k := by
              rw [← hq]
              exact e.apply_symm_apply k
            refine ⟨Sum.inr i, Or.inr ⟨i, ?_, rfl⟩, hek⟩
            refine ⟨?_, ?_, ?_⟩
            · simpa [sRight, hek]
            · simpa [whichActive, hq] using hka
            · simpa [whichCenter, whichRadius, hq] using hkball
      · rintro ⟨q, hq, rfl⟩
        rcases hq with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · simpa [target, whichActive, whichCenter, whichRadius, sLeft, leftTarget] using hi
        · simpa [target, whichActive, whichCenter, whichRadius, sRight, rightTarget] using hi
    change Set.ncard target ≤ B₁ + B₂
    rw [htarget, e.injective.injOn.ncard_image]
    calc
      Set.ncard (Sum.inl '' leftTarget ∪ Sum.inr '' rightTarget) ≤
          Set.ncard (Sum.inl '' leftTarget) + Set.ncard (Sum.inr '' rightTarget) :=
        Set.ncard_union_le _ _
      _ = Set.ncard leftTarget + Set.ncard rightTarget := by
        rw [Sum.inl_injective.injOn.ncard_image, Sum.inr_injective.injOn.ncard_image]
      _ ≤ B₁ + B₂ := Nat.add_le_add (left.dilated_overlap x sLeft)
        (right.dilated_overlap x sRight)
  · intro k j hj x
    cases hq : e.symm k with
    | inl i =>
        exact (left.scaled_jets i j hj x).trans
          (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg _))
    | inr i =>
        exact (right.scaled_jets i j hj x).trans
          (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg _))

/-- A patchwise atom family whose enlarged assigned balls remain inside one enlarged parent
ball. This is the exact geometric datum needed to combine countably many parent patches while
preserving a uniform overlap bound. -/
structure LocalizedEuclideanAtomFamily {n : ℕ} (target : (Fin n → ℝ) → ℝ)
    (A radiusCap C : ℝ) (B : ℕ) (parentCenter : Fin n → ℝ)
    (parentRadius parentDilation : ℝ) where
  atoms : EuclideanAtomFamily target A radiusCap C B
  dilated_ball_subset_parent : ∀ i, i ∈ atoms.active →
    Metric.ball (atoms.center i) (A * atoms.radius i) ⊆
      Metric.ball parentCenter (parentDilation * parentRadius)


/-- Combine two localized families living over the same parent ball.  This is the exact local
assembly used after splitting a parent contribution into its main square and residual sum of
squares. -/
noncomputable def LocalizedEuclideanAtomFamily.add {n : ℕ}
    {u v : (Fin n → ℝ) → ℝ} {A radiusCap C₁ C₂ parentRadius parentDilation : ℝ}
    {B₁ B₂ : ℕ} {parentCenter : Fin n → ℝ}
    (left : LocalizedEuclideanAtomFamily u A radiusCap C₁ B₁
      parentCenter parentRadius parentDilation)
    (right : LocalizedEuclideanAtomFamily v A radiusCap C₂ B₂
      parentCenter parentRadius parentDilation) :
    LocalizedEuclideanAtomFamily (fun x ↦ u x + v x) A radiusCap
      (max C₁ C₂) (B₁ + B₂) parentCenter parentRadius parentDilation where
  atoms := left.atoms.add right.atoms
  dilated_ball_subset_parent := by
    intro k hk
    let e : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat
    cases hq : e.symm k with
    | inl i =>
        have hkEq : k = e (Sum.inl i) := by
          calc
            k = e (e.symm k) := (e.apply_symm_apply k).symm
            _ = e (Sum.inl i) := congrArg e hq
        subst k
        have hi : i ∈ left.atoms.active := by
          simpa [EuclideanAtomFamily.add, e] using hk
        simpa [EuclideanAtomFamily.add, e] using
          left.dilated_ball_subset_parent i hi
    | inr i =>
        have hkEq : k = e (Sum.inr i) := by
          calc
            k = e (e.symm k) := (e.apply_symm_apply k).symm
            _ = e (Sum.inr i) := congrArg e hq
        subst k
        have hi : i ∈ right.atoms.active := by
          simpa [EuclideanAtomFamily.add, e] using hk
        simpa [EuclideanAtomFamily.add, e] using
          right.dilated_ball_subset_parent i hi

/-- Package one compactly supported root as a localized atom family.  The assigned ball and its
enlarged-parent containment remain explicit, so this constructor applies to both the positive
root and the main curvature root on a parent patch. -/
noncomputable def singleLocalizedEuclideanAtomFamily {n : ℕ}
    {target root : (Fin n → ℝ) → ℝ} {A radiusCap C r parentRadius parentDilation : ℝ}
    {center parentCenter : Fin n → ℝ}
    (hr : 0 < r) (hrCap : r ≤ radiusCap) (hC : 0 ≤ C)
    (hrootSmooth : ContDiff ℝ 4 root) (hrootCompact : HasCompactSupport root)
    (hrootSupport : Function.support root ⊆ Metric.ball center r)
    (hsquare : ∀ x, target x = root x ^ 2)
    (hjets : ∀ j, j ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ j root x‖ * r ^ j ≤ C * r ^ 2)
    (hlocal : Metric.ball center (A * r) ⊆
      Metric.ball parentCenter (parentDilation * parentRadius)) :
    LocalizedEuclideanAtomFamily target A radiusCap C 1
      parentCenter parentRadius parentDilation where
  atoms := {
    root := fun i ↦ if i = 0 then root else 0
    active := {0}
    center := fun _ ↦ center
    radius := fun _ ↦ r
    root_eq_zero_of_not_active := by
      intro i hi
      have hi0 : i ≠ 0 := by simpa using hi
      simp [hi0]
    radius_pos := by intros; exact hr
    radius_le_cap := by intros; exact hrCap
    root_contDiff := by
      intro i
      by_cases hi : i = 0
      · simp [hi, hrootSmooth]
      · rw [if_neg hi]
        exact contDiff_const
    root_compact_support := by
      intro i
      by_cases hi : i = 0
      · simpa [hi] using hrootCompact
      · simp [hi, HasCompactSupport]
    supported := by
      intro i x hx
      by_cases hi : i = 0
      · simpa [hi] using hrootSupport (by simpa [hi] using hx)
      · simp [hi] at hx
    square_identity := by
      intro x
      convert (hasSum_ite_eq 0 (target x) :
        HasSum (fun i : ℕ ↦ if i = 0 then target x else 0) (target x)) using 1
      funext i
      by_cases hi : i = 0
      · subst i
        simp [hsquare]
      · simp [hi]
    dilated_overlap := by
      intro x s
      have hsubset : {i | i ∈ s ∧ i ∈ ({0} : Set ℕ) ∧
          x ∈ Metric.ball center (A * r)} ⊆ ({0} : Set ℕ) := by
        intro i hi
        exact hi.2.1
      exact (Set.ncard_le_ncard hsubset (Set.finite_singleton 0)).trans (by simp)
    scaled_jets := by
      intro i j hj x
      by_cases hi : i = 0
      · subst i
        simpa using hjets j hj x
      · simp only [if_neg hi]
        change ‖iteratedFDeriv ℝ j (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x‖ * r ^ j ≤
          C * r ^ 2
        rw [iteratedFDeriv_fun_zero]
        simp only [Pi.zero_apply, norm_zero, zero_mul]
        exact mul_nonneg hC (sq_nonneg r) }
  dilated_ball_subset_parent := by
    intro i hi
    simpa using hlocal
/-- A finite set of pairs has cardinality at most the number of first coordinates times a
uniform bound for each first-coordinate fiber. -/
theorem ncard_pair_set_le_mul {S : Set (ℕ × ℕ)} (hS : S.Finite) {P Q : ℕ}
    (hbase : Set.ncard (Prod.fst '' S) ≤ P)
    (hfiber : ∀ i ∈ Prod.fst '' S,
      Set.ncard {p | p ∈ S ∧ p.1 = i} ≤ Q) :
    Set.ncard S ≤ P * Q := by
  classical
  let s : Finset (ℕ × ℕ) := hS.toFinset
  have hsCard : s.card = Set.ncard S := by
    simpa [s] using (Set.ncard_eq_toFinset_card S hS).symm
  have hbaseCard : (s.image Prod.fst).card ≤ P := by
    have hfiniteImage : (Prod.fst '' S).Finite := hS.image Prod.fst
    have himage : hfiniteImage.toFinset = s.image Prod.fst :=
      Set.Finite.toFinset_image Prod.fst hS hfiniteImage
    rw [← himage, ← Set.ncard_eq_toFinset_card (Prod.fst '' S) hfiniteImage]
    exact hbase
  rw [← hsCard, Finset.card_eq_sum_card_image Prod.fst s]
  calc
    ∑ i ∈ s.image Prod.fst, (s.filter (fun p ↦ p.1 = i)).card ≤
        ∑ _i ∈ s.image Prod.fst, Q := by
      gcongr with i hi
      have hiImage : i ∈ Prod.fst '' S := by
        simpa [s] using hi
      have hfiniteFiber : ({p | p ∈ S ∧ p.1 = i} : Set (ℕ × ℕ)).Finite :=
        hS.subset (fun _ hp ↦ hp.1)
      have hset : hfiniteFiber.toFinset = s.filter (fun p ↦ p.1 = i) := by
        ext p
        simp [s]
      rw [← hset, ← Set.ncard_eq_toFinset_card _ hfiniteFiber]
      exact hfiber i hiImage
    _ = (s.image Prod.fst).card * Q := by simp
    _ ≤ P * Q := Nat.mul_le_mul_right Q hbaseCard


/-- Flatten uniformly localized atom families over a quantitative parent cover.  The square
identity is obtained by Tonelli for the nonnegative square series, while the global overlap is
the product of the parent and within-parent budgets. -/
noncomputable def flattenLocalizedEuclideanAtomFamilies {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {parentDilation parentA A C : ℝ} {parentB childB : ℕ}
    (cover : QuantitativeScaleCover u parentDilation parentA parentB)
    (patch : ∀ i, LocalizedEuclideanAtomFamily
      (fun x ↦ cover.cutoff i x ^ 2 * u x) A 1 C childB
      (cover.center i) (cover.radius i) parentDilation)
    (patch_empty_of_parent_inactive : ∀ i, i ∉ cover.active → (patch i).atoms.active = ∅) :
    EuclideanAtomFamily u A 1 C (parentB * childB) where
  root := fun k ↦
    let p := Nat.pairEquiv.symm k
    (patch p.1).atoms.root p.2
  active := {k | let p := Nat.pairEquiv.symm k
    p.1 ∈ cover.active ∧ p.2 ∈ (patch p.1).atoms.active}
  center := fun k ↦
    let p := Nat.pairEquiv.symm k
    (patch p.1).atoms.center p.2
  radius := fun k ↦
    let p := Nat.pairEquiv.symm k
    (patch p.1).atoms.radius p.2
  root_eq_zero_of_not_active := by
    intro k hk
    let p := Nat.pairEquiv.symm k
    have hnot : p.1 ∉ cover.active ∨ p.2 ∉ (patch p.1).atoms.active := by
      by_cases hp : p.1 ∈ cover.active
      · right
        intro hq
        exact hk (by simpa [p] using And.intro hp hq)
      · exact Or.inl hp
    apply (patch p.1).atoms.root_eq_zero_of_not_active
    rcases hnot with hp | hq
    · rw [patch_empty_of_parent_inactive p.1 hp]
      simp
    · exact hq
  radius_pos := by
    intro k hk
    let p := Nat.pairEquiv.symm k
    exact (patch p.1).atoms.radius_pos p.2 (by simpa [p] using hk.2)
  radius_le_cap := by
    intro k hk
    let p := Nat.pairEquiv.symm k
    exact (patch p.1).atoms.radius_le_cap p.2 (by simpa [p] using hk.2)
  root_contDiff := by
    intro k
    exact (patch (Nat.pairEquiv.symm k).1).atoms.root_contDiff
      (Nat.pairEquiv.symm k).2
  root_compact_support := by
    intro k
    exact (patch (Nat.pairEquiv.symm k).1).atoms.root_compact_support
      (Nat.pairEquiv.symm k).2
  supported := by
    intro k
    exact (patch (Nat.pairEquiv.symm k).1).atoms.supported
      (Nat.pairEquiv.symm k).2
  square_identity := by
    intro x
    let f : ℕ × ℕ → ℝ := fun p ↦ (patch p.1).atoms.root p.2 x ^ 2
    have hinner : ∀ i, HasSum (fun j ↦ f (i, j)) (cover.cutoff i x ^ 2 * u x) := by
      intro i
      simpa [f] using (patch i).atoms.square_identity x
    have houter : HasSum (fun i ↦ cover.cutoff i x ^ 2 * u x) (u x) := by
      by_cases hux : u x = 0
      · simp [hux]
      · have hxSupport : x ∈ Function.support u := by simpa [Function.mem_support]
        have hscale : 0 < nonnegativeJetScale u x :=
          support_subset_nonnegativeJetScale_pos hu hxSupport
        have hcutSummable : Summable (fun i ↦ cover.cutoff i x ^ 2) := by
          apply summable_of_hasFiniteSupport
          exact (cover.point_finite x).subset (by
            intro i hi
            simpa [Function.mem_support] using hi)
        have hcut : HasSum (fun i ↦ cover.cutoff i x ^ 2) 1 := by
          have h := hcutSummable.hasSum
          rw [cover.square_partition x hscale] at h
          exact h
        simpa [mul_comm] using hcut.mul_right (u x)
    have hprodSummable : Summable f := by
      rw [summable_prod_of_nonneg (fun p ↦ sq_nonneg ((patch p.1).atoms.root p.2 x))]
      refine ⟨fun i ↦ (hinner i).summable, ?_⟩
      convert houter.summable using 1
      funext i
      exact (hinner i).tsum_eq
    have hprod : HasSum f (u x) := by
      have h := hprodSummable.hasSum
      have htsum : ∑' p, f p = u x := by
        rw [hprodSummable.tsum_prod' (fun i ↦ (hinner i).summable)]
        exact (tsum_congr fun i ↦ (hinner i).tsum_eq).trans houter.tsum_eq
      rwa [htsum] at h
    have hreindexed : HasSum (f ∘ Nat.pairEquiv.symm) (u x) :=
      (Nat.pairEquiv.symm.hasSum_iff).2 hprod
    change HasSum (f ∘ Nat.pairEquiv.symm) (u x)
    exact hreindexed
  dilated_overlap := by
    intro x s
    let pairTarget : Set (ℕ × ℕ) := {p |
      Nat.pairEquiv p ∈ s ∧ p.1 ∈ cover.active ∧
        p.2 ∈ (patch p.1).atoms.active ∧
        x ∈ Metric.ball ((patch p.1).atoms.center p.2)
          (A * (patch p.1).atoms.radius p.2)}
    have hpairFinite : pairTarget.Finite := by
      have hpre : (Nat.pairEquiv ⁻¹' (s : Set ℕ)).Finite :=
        s.finite_toSet.preimage Nat.pairEquiv.injective.injOn
      exact hpre.subset (fun _ hp ↦ hp.1)
    have hbase : Set.ncard (Prod.fst '' pairTarget) ≤ parentB := by
      let parentIndices : Finset ℕ := s.image (fun k ↦ (Nat.pairEquiv.symm k).1)
      let parentTarget : Set ℕ := {i | i ∈ parentIndices ∧ i ∈ cover.active ∧
        x ∈ Metric.ball (cover.center i) (parentDilation * cover.radius i)}
      have hsubset : Prod.fst '' pairTarget ⊆ parentTarget := by
        rintro i ⟨p, hp, rfl⟩
        refine ⟨?_, hp.2.1, ?_⟩
        · simp only [Nat.pairEquiv_symm_apply, Finset.mem_image, parentIndices]
          exact ⟨Nat.pairEquiv p, hp.1,
            congr_arg Prod.fst (Nat.pairEquiv.symm_apply_apply p)⟩
        · exact (patch p.1).dilated_ball_subset_parent p.2 hp.2.2.1 hp.2.2.2
      have hparentFinite : parentTarget.Finite :=
        parentIndices.finite_toSet.subset (fun _ hi ↦ hi.1)
      exact (Set.ncard_le_ncard hsubset hparentFinite).trans
        (cover.overlap x parentIndices)
    have hfiber : ∀ i ∈ Prod.fst '' pairTarget,
        Set.ncard {p | p ∈ pairTarget ∧ p.1 = i} ≤ childB := by
      intro i hi
      let fiber : Set (ℕ × ℕ) := {p | p ∈ pairTarget ∧ p.1 = i}
      have hfiberFinite : fiber.Finite := hpairFinite.subset (fun _ hp ↦ hp.1)
      have hsndInj : Set.InjOn Prod.snd fiber := by
        intro p hp q hq heq
        apply Prod.ext
        · exact hp.2.trans hq.2.symm
        · exact heq
      have hsndFinite : (Prod.snd '' fiber).Finite := hfiberFinite.image Prod.snd
      let children : Finset ℕ := hsndFinite.toFinset
      have hchildSet : {q | q ∈ children ∧ q ∈ (patch i).atoms.active ∧
          x ∈ Metric.ball ((patch i).atoms.center q) (A * (patch i).atoms.radius q)} =
          Prod.snd '' fiber := by
        ext q
        constructor
        · intro hq
          simpa [children] using hq.1
        · rintro ⟨p, hp, rfl⟩
          have hpi : p.1 = i := hp.2
          have hdata := hp.1
          subst i
          refine ⟨?_, hdata.2.2.1, hdata.2.2.2⟩
          simp only [children, Set.Finite.mem_toFinset, Set.mem_image Prod.snd fiber]
          exact ⟨p, hp, rfl⟩
      have hwithin := (patch i).atoms.dilated_overlap x children
      rw [hchildSet] at hwithin
      rw [← hsndInj.ncard_image]
      exact hwithin
    have hpairCard : Set.ncard pairTarget ≤ parentB * childB :=
      ncard_pair_set_le_mul hpairFinite hbase hfiber
    let natTarget : Set ℕ := {k | k ∈ s ∧
      (let p := Nat.pairEquiv.symm k
       p.1 ∈ cover.active ∧ p.2 ∈ (patch p.1).atoms.active) ∧
      x ∈ Metric.ball
        ((patch (Nat.pairEquiv.symm k).1).atoms.center (Nat.pairEquiv.symm k).2)
        (A * (patch (Nat.pairEquiv.symm k).1).atoms.radius (Nat.pairEquiv.symm k).2)}
    have hnatImage : Nat.pairEquiv '' pairTarget = natTarget := by
      ext k
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hinv := Nat.pairEquiv.symm_apply_apply p
        change Nat.pairEquiv p ∈ s ∧
          ((Nat.pairEquiv.symm (Nat.pairEquiv p)).1 ∈ cover.active ∧
            (Nat.pairEquiv.symm (Nat.pairEquiv p)).2 ∈
              (patch (Nat.pairEquiv.symm (Nat.pairEquiv p)).1).atoms.active) ∧
          x ∈ Metric.ball
            ((patch (Nat.pairEquiv.symm (Nat.pairEquiv p)).1).atoms.center
              (Nat.pairEquiv.symm (Nat.pairEquiv p)).2)
            (A * (patch (Nat.pairEquiv.symm (Nat.pairEquiv p)).1).atoms.radius
              (Nat.pairEquiv.symm (Nat.pairEquiv p)).2)
        rw [hinv]
        exact ⟨hp.1, ⟨hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩
      · intro hk
        change k ∈ s ∧
          ((Nat.pairEquiv.symm k).1 ∈ cover.active ∧
            (Nat.pairEquiv.symm k).2 ∈ (patch (Nat.pairEquiv.symm k).1).atoms.active) ∧
          x ∈ Metric.ball
            ((patch (Nat.pairEquiv.symm k).1).atoms.center (Nat.pairEquiv.symm k).2)
            (A * (patch (Nat.pairEquiv.symm k).1).atoms.radius
              (Nat.pairEquiv.symm k).2) at hk
        refine ⟨Nat.pairEquiv.symm k, ?_, Nat.pairEquiv.apply_symm_apply k⟩
        refine ⟨?_, hk.2.1.1, hk.2.1.2, hk.2.2⟩
        simpa only [Nat.pairEquiv.apply_symm_apply] using hk.1
    have hcardEq : Set.ncard natTarget = Set.ncard pairTarget := by
      rw [← hnatImage, Nat.pairEquiv.injective.injOn.ncard_image]
    change Set.ncard natTarget ≤ parentB * childB
    rw [hcardEq]
    exact hpairCard
  scaled_jets := by
    intro k j hj x
    exact (patch (Nat.pairEquiv.symm k).1).atoms.scaled_jets
      (Nat.pairEquiv.symm k).2 j hj x
/-- The identically zero function has the empty active atom family. -/
def zeroEuclideanAtomFamily {n : ℕ} (A radiusCap C : ℝ) (hC : 0 ≤ C) :
    EuclideanAtomFamily (fun _ : Fin n → ℝ ↦ 0) A radiusCap C 0 where
  root := fun _ _ ↦ 0
  active := ∅
  center := fun _ ↦ 0
  radius := fun _ ↦ radiusCap
  root_eq_zero_of_not_active := by
    intro i hi
    rfl
  radius_pos := by
    intro i hi
    simp at hi
  radius_le_cap := by
    intro i hi
    simp at hi
  root_contDiff := by
    intro i
    exact contDiff_const
  root_compact_support := by
    intro i
    simp [HasCompactSupport]
  supported := by
    intro i x hx
    simp [Function.support] at hx
  square_identity := by
    intro x
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0) using 1
    funext i
    norm_num
  dilated_overlap := by simp
  scaled_jets := by
    intro i j hj x
    rw [iteratedFDeriv_fun_zero]
    simpa using mul_nonneg hC (sq_nonneg radiusCap)

/-- Enlarge the advertised overlap budget without changing an atom family. -/
def EuclideanAtomFamily.increaseOverlapBudget {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {A radiusCap C : ℝ} {B B' : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) (hB : B ≤ B') :
    EuclideanAtomFamily u A radiusCap C B' where
  root := atoms.root
  active := atoms.active
  center := atoms.center
  radius := atoms.radius
  root_eq_zero_of_not_active := atoms.root_eq_zero_of_not_active
  radius_pos := atoms.radius_pos
  radius_le_cap := atoms.radius_le_cap
  root_contDiff := atoms.root_contDiff
  root_compact_support := atoms.root_compact_support
  supported := atoms.supported
  square_identity := atoms.square_identity
  dilated_overlap := fun x s ↦ (atoms.dilated_overlap x s).trans hB
  scaled_jets := atoms.scaled_jets

/-- The zero target has an empty localized family over any advertised parent ball. -/
def zeroLocalizedEuclideanAtomFamily {n : ℕ}
    (A radiusCap C : ℝ) (B : ℕ) (hC : 0 ≤ C)
    (parentCenter : Fin n → ℝ) (parentRadius parentDilation : ℝ) :
    LocalizedEuclideanAtomFamily (fun _ : Fin n → ℝ ↦ 0)
      A radiusCap C B parentCenter parentRadius parentDilation where
  atoms := (zeroEuclideanAtomFamily A radiusCap C hC).increaseOverlapBudget
    (Nat.zero_le B)
  dilated_ball_subset_parent := by
    intro i hi
    simp [EuclideanAtomFamily.increaseOverlapBudget, zeroEuclideanAtomFamily] at hi

/-- Enlarge the scale-invariant jet constant without changing an atom family. -/
def EuclideanAtomFamily.increaseJetConstant {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {A radiusCap C C' : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily u A radiusCap C B) (hC : C ≤ C') :
    EuclideanAtomFamily u A radiusCap C' B where
  root := atoms.root
  active := atoms.active
  center := atoms.center
  radius := atoms.radius
  root_eq_zero_of_not_active := atoms.root_eq_zero_of_not_active
  radius_pos := atoms.radius_pos
  radius_le_cap := atoms.radius_le_cap
  root_contDiff := atoms.root_contDiff
  root_compact_support := atoms.root_compact_support
  supported := atoms.supported
  square_identity := atoms.square_identity
  dilated_overlap := atoms.dilated_overlap
  scaled_jets := by
    intro i j hj x
    exact (atoms.scaled_jets i j hj x).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- Enlarge the jet constant of a localized family, preserving its parent-ball containment. -/
def LocalizedEuclideanAtomFamily.increaseJetConstant {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C C' parentRadius parentDilation : ℝ}
    {B : ℕ} {parentCenter : Fin n → ℝ}
    (atoms : LocalizedEuclideanAtomFamily u A radiusCap C B
      parentCenter parentRadius parentDilation) (hC : C ≤ C') :
    LocalizedEuclideanAtomFamily u A radiusCap C' B
      parentCenter parentRadius parentDilation where
  atoms := atoms.atoms.increaseJetConstant hC
  dilated_ball_subset_parent := atoms.dilated_ball_subset_parent

/-- Enlarge the overlap budget of a localized family, preserving its parent-ball containment. -/
def LocalizedEuclideanAtomFamily.increaseOverlapBudget {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A radiusCap C parentRadius parentDilation : ℝ}
    {B B' : ℕ} {parentCenter : Fin n → ℝ}
    (atoms : LocalizedEuclideanAtomFamily u A radiusCap C B
      parentCenter parentRadius parentDilation) (hB : B ≤ B') :
    LocalizedEuclideanAtomFamily u A radiusCap C B'
      parentCenter parentRadius parentDilation where
  atoms := atoms.atoms.increaseOverlapBudget hB
  dilated_ball_subset_parent := atoms.dilated_ball_subset_parent

/-- Multiplying the represented function by a nonnegative constant rescales every root by its
square root, without changing any support, radius, or overlap data. -/
noncomputable def EuclideanAtomFamily.constScale {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {A radiusCap C : ℝ} {B : ℕ} (atoms : EuclideanAtomFamily u A radiusCap C B)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    EuclideanAtomFamily (fun x ↦ lambda * u x) A radiusCap (Real.sqrt lambda * C) B where
  root := fun i ↦ Real.sqrt lambda • atoms.root i
  active := atoms.active
  center := atoms.center
  radius := atoms.radius
  root_eq_zero_of_not_active := by
    intro i hi
    rw [atoms.root_eq_zero_of_not_active i hi]
    simp
  radius_pos := atoms.radius_pos
  radius_le_cap := atoms.radius_le_cap
  root_contDiff := by
    intro i
    exact (atoms.root_contDiff i).const_smul (Real.sqrt lambda)
  root_compact_support := by
    intro i
    rw [show Real.sqrt lambda • atoms.root i =
      (fun _ ↦ Real.sqrt lambda) * atoms.root i by
        funext x
        simp]
    exact (atoms.root_compact_support i).smul_left
      (f := fun _ ↦ Real.sqrt lambda)
  supported := by
    intro i x hx
    apply atoms.supported i
    intro hzero
    apply hx
    simp [hzero]
  square_identity := by
    intro x
    have hsum := (atoms.square_identity x).mul_left lambda
    convert! hsum using 1
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hlambda]
  dilated_overlap := atoms.dilated_overlap
  scaled_jets := by
    intro i j hj x
    have hsmooth : ContDiffAt ℝ j (atoms.root i) x :=
      ((atoms.root_contDiff i).of_le (by exact_mod_cast hj)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply hsmooth, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg lambda)]
    calc
      Real.sqrt lambda * ‖iteratedFDeriv ℝ j (atoms.root i) x‖ * atoms.radius i ^ j =
          Real.sqrt lambda *
            (‖iteratedFDeriv ℝ j (atoms.root i) x‖ * atoms.radius i ^ j) := by ring
      _ ≤ Real.sqrt lambda * (C * atoms.radius i ^ 2) :=
        mul_le_mul_of_nonneg_left (atoms.scaled_jets i j hj x) (Real.sqrt_nonneg lambda)
      _ = (Real.sqrt lambda * C) * atoms.radius i ^ 2 := by ring

/-- Translate every atom and its assigned center by the same vector.  All scale-invariant fields
are unchanged. -/
noncomputable def EuclideanAtomFamily.translate {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {A radiusCap C : ℝ} {B : ℕ} (atoms : EuclideanAtomFamily u A radiusCap C B)
    (c : Fin n → ℝ) :
    EuclideanAtomFamily (fun x ↦ u (x - c)) A radiusCap C B where
  root := fun i x ↦ atoms.root i (x - c)
  active := atoms.active
  center := fun i ↦ c + atoms.center i
  radius := atoms.radius
  root_eq_zero_of_not_active := by
    intro i hi
    rw [atoms.root_eq_zero_of_not_active i hi]
    rfl
  radius_pos := atoms.radius_pos
  radius_le_cap := atoms.radius_le_cap
  root_contDiff := by
    intro i
    exact (atoms.root_contDiff i).comp (by fun_prop)
  root_compact_support := by
    intro i
    simpa [Function.comp_def] using
      (atoms.root_compact_support i).comp_homeomorph (Homeomorph.subRight c)
  supported := by
    intro i x hx
    have hold := atoms.supported i hx
    rw [Metric.mem_ball] at hold ⊢
    have hdist : dist x (c + atoms.center i) = dist (x - c) (atoms.center i) := by
      simp only [dist_eq_norm]
      congr 1
      abel
    rwa [hdist]
  square_identity := by
    intro x
    exact atoms.square_identity (x - c)
  dilated_overlap := by
    intro x s
    have hset : {i | i ∈ s ∧ i ∈ atoms.active ∧
          x ∈ Metric.ball (c + atoms.center i) (A * atoms.radius i)} =
        {i | i ∈ s ∧ i ∈ atoms.active ∧
          x - c ∈ Metric.ball (atoms.center i) (A * atoms.radius i)} := by
      ext i
      simp only [Set.mem_setOf_eq, Metric.mem_ball]
      have hdist : dist x (c + atoms.center i) = dist (x - c) (atoms.center i) := by
        simp only [dist_eq_norm]
        congr 1
        abel
      rw [hdist]
    rw [hset]
    exact atoms.dilated_overlap (x - c) s
  scaled_jets := by
    intro i j hj x
    have hderiv : iteratedFDeriv ℝ j (fun y ↦ atoms.root i (y - c)) x =
        iteratedFDeriv ℝ j (atoms.root i) (x - c) := by
      simpa [sub_eq_add_neg, add_comm] using
        iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (-c) x (f := atoms.root i)
    rw [hderiv]
    exact atoms.scaled_jets i j hj (x - c)
/-- Pulling a unit-cap atom family back through the dilation `x ↦ rho⁻¹ • x` gives an
atom family with prescribed radius cap `rho`.  The overlap budget is unchanged and the
scale-invariant jet constant changes by the expected factor `rho⁻²`. -/
noncomputable def EuclideanAtomFamily.contractRadius {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {A C rho : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily (fun x ↦ u (rho • x)) A 1 C B)
    (hrho : 0 < rho) :
    EuclideanAtomFamily u A rho (C / rho ^ 2) B where
  root := fun i x ↦ atoms.root i (rho⁻¹ • x)
  active := atoms.active
  center := fun i ↦ rho • atoms.center i
  radius := fun i ↦ rho * atoms.radius i
  root_eq_zero_of_not_active := by
    intro i hi
    rw [atoms.root_eq_zero_of_not_active i hi]
    rfl
  radius_pos := by
    intro i hi
    exact mul_pos hrho (atoms.radius_pos i hi)
  radius_le_cap := by
    intro i hi
    have := atoms.radius_le_cap i hi
    nlinarith
  root_contDiff := by
    intro i
    exact (atoms.root_contDiff i).comp (by fun_prop)
  root_compact_support := by
    intro i
    exact (atoms.root_compact_support i).comp_smul (inv_ne_zero hrho.ne')
  supported := by
    intro i x hx
    have hold := atoms.supported i hx
    have hne : rho ≠ 0 := hrho.ne'
    have hxscale : x = rho • (rho⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hdist : dist x (rho • atoms.center i) =
        rho * dist (rho⁻¹ • x) (atoms.center i) := by
      calc
        dist x (rho • atoms.center i) =
            dist (rho • (rho⁻¹ • x)) (rho • atoms.center i) := by rw [← hxscale]
        _ = ‖rho‖ * dist (rho⁻¹ • x) (atoms.center i) :=
          dist_smul₀ rho (rho⁻¹ • x) (atoms.center i)
        _ = rho * dist (rho⁻¹ • x) (atoms.center i) := by
          rw [Real.norm_of_nonneg hrho.le]
    rw [Metric.mem_ball] at hold ⊢
    rw [hdist]
    exact (mul_lt_mul_iff_right₀ hrho).mpr hold
  square_identity := by
    intro x
    have hsum := atoms.square_identity (rho⁻¹ • x)
    have hne : rho ≠ 0 := hrho.ne'
    have harg : rho • (rho⁻¹ • x) = x := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    simpa only [harg] using hsum
  dilated_overlap := by
    intro x s
    have hne : rho ≠ 0 := hrho.ne'
    have hxscale : x = rho • (rho⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hset : {i | i ∈ s ∧ i ∈ atoms.active ∧
          x ∈ Metric.ball (rho • atoms.center i) (A * (rho * atoms.radius i))} =
        {i | i ∈ s ∧ i ∈ atoms.active ∧
          rho⁻¹ • x ∈ Metric.ball (atoms.center i) (A * atoms.radius i)} := by
      ext i
      simp only [Set.mem_setOf_eq, Metric.mem_ball]
      have hdist : dist x (rho • atoms.center i) =
          rho * dist (rho⁻¹ • x) (atoms.center i) := by
        calc
          dist x (rho • atoms.center i) =
              dist (rho • (rho⁻¹ • x)) (rho • atoms.center i) := by rw [← hxscale]
          _ = ‖rho‖ * dist (rho⁻¹ • x) (atoms.center i) :=
            dist_smul₀ rho (rho⁻¹ • x) (atoms.center i)
          _ = rho * dist (rho⁻¹ • x) (atoms.center i) := by
            rw [Real.norm_of_nonneg hrho.le]
      rw [hdist, show A * (rho * atoms.radius i) =
        rho * (A * atoms.radius i) by ring]
      constructor
      · rintro ⟨his, hia, hball⟩
        exact ⟨his, hia, (mul_lt_mul_iff_right₀ hrho).mp hball⟩
      · rintro ⟨his, hia, hball⟩
        exact ⟨his, hia, (mul_lt_mul_iff_right₀ hrho).mpr hball⟩
    rw [hset]
    exact atoms.dilated_overlap (rho⁻¹ • x) s
  scaled_jets := by
    intro i j hj x
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      rho⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)
    by_cases hia : i ∈ atoms.active
    · have hcomp :
          iteratedFDeriv ℝ j (atoms.root i ∘ L) x =
            (iteratedFDeriv ℝ j (atoms.root i) (L x)).compContinuousLinearMap
              (fun _ ↦ L) :=
        L.iteratedFDeriv_comp_right (atoms.root_contDiff i) x (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (atoms.root i ∘ L) x‖ *
          (rho * atoms.radius i) ^ j ≤
        (C / rho ^ 2) * (rho * atoms.radius i) ^ 2
      rw [hcomp]
      have hnormL : ‖L‖ ≤ rho⁻¹ := by
        dsimp only [L]
        calc
          ‖rho⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
              ‖rho⁻¹‖ * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ := by
            exact norm_smul_le (rho⁻¹ : ℝ) (ContinuousLinearMap.id ℝ (Fin n → ℝ))
          _ ≤ rho⁻¹ * 1 := by
            rw [Real.norm_of_nonneg (inv_nonneg.mpr hrho.le)]
            gcongr
            exact ContinuousLinearMap.norm_id_le
          _ = rho⁻¹ := mul_one _
      have hprod : (∏ _ : Fin j, ‖L‖) ≤ (rho⁻¹) ^ j := by
        calc
          (∏ _ : Fin j, ‖L‖) ≤ ∏ _ : Fin j, rho⁻¹ :=
            Finset.prod_le_prod (fun _ _ ↦ norm_nonneg L) (fun _ _ ↦ hnormL)
          _ = (rho⁻¹) ^ j := by simp
      have hradius : 0 < atoms.radius i := atoms.radius_pos i hia
      have hscaled_nonneg : 0 ≤ (rho * atoms.radius i) ^ j :=
        pow_nonneg (mul_nonneg hrho.le hradius.le) j
      have hinvpow : (rho⁻¹) ^ j * rho ^ j = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hrho.ne', one_pow]
      calc
        ‖(iteratedFDeriv ℝ j (atoms.root i) (L x)).compContinuousLinearMap
            (fun _ ↦ L)‖ * (rho * atoms.radius i) ^ j
            ≤ (‖iteratedFDeriv ℝ j (atoms.root i) (L x)‖ *
                ∏ _ : Fin j, ‖L‖) * (rho * atoms.radius i) ^ j :=
              mul_le_mul_of_nonneg_right
                (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
                hscaled_nonneg
        _ ≤ (‖iteratedFDeriv ℝ j (atoms.root i) (L x)‖ * (rho⁻¹) ^ j) *
            (rho * atoms.radius i) ^ j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) hscaled_nonneg
        _ = ‖iteratedFDeriv ℝ j (atoms.root i) (L x)‖ * atoms.radius i ^ j := by
          rw [mul_pow]
          calc
            (‖iteratedFDeriv ℝ j (atoms.root i) (L x)‖ * (rho⁻¹) ^ j) *
                (rho ^ j * atoms.radius i ^ j) =
              ‖iteratedFDeriv ℝ j (atoms.root i) (L x)‖ *
                ((rho⁻¹) ^ j * rho ^ j) * atoms.radius i ^ j := by ring
            _ = _ := by rw [hinvpow]; ring
        _ ≤ C * atoms.radius i ^ 2 := atoms.scaled_jets i j hj (L x)
        _ = (C / rho ^ 2) * (rho * atoms.radius i) ^ 2 := by
          field_simp [hrho.ne']
    · have hzero := atoms.root_eq_zero_of_not_active i hia
      change ‖iteratedFDeriv ℝ j (atoms.root i ∘ L) x‖ *
          (rho * atoms.radius i) ^ j ≤
        (C / rho ^ 2) * (rho * atoms.radius i) ^ 2
      have hfun : (atoms.root i ∘ L) = 0 := by
        rw [hzero]
        rfl
      rw [hfun]
      change ‖iteratedFDeriv ℝ j (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x‖ *
          (rho * atoms.radius i) ^ j ≤
        (C / rho ^ 2) * (rho * atoms.radius i) ^ 2
      rw [iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero, zero_mul]
      have hold := atoms.scaled_jets i 0 (by norm_num) (L x)
      rw [hzero, norm_iteratedFDeriv_zero] at hold
      simp only [Pi.zero_apply, norm_zero, zero_mul] at hold
      calc
        0 ≤ C * atoms.radius i ^ 2 := hold
        _ = (C / rho ^ 2) * (rho * atoms.radius i) ^ 2 := by
          field_simp [hrho.ne']

/-- Enlarge only the advertised radius cap; the roots, assigned balls, overlap and jets are
unchanged. -/
def EuclideanAtomFamily.increaseRadiusCap {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {A radiusCap C : ℝ} {B : ℕ} (atoms : EuclideanAtomFamily u A radiusCap C B)
    {newCap : ℝ} (hcap : radiusCap ≤ newCap) :
    EuclideanAtomFamily u A newCap C B where
  root := atoms.root
  active := atoms.active
  center := atoms.center
  radius := atoms.radius
  root_eq_zero_of_not_active := atoms.root_eq_zero_of_not_active
  radius_pos := atoms.radius_pos
  radius_le_cap := fun i hi ↦ (atoms.radius_le_cap i hi).trans hcap
  root_contDiff := atoms.root_contDiff
  root_compact_support := atoms.root_compact_support
  supported := atoms.supported
  square_identity := atoms.square_identity
  dilated_overlap := atoms.dilated_overlap
  scaled_jets := atoms.scaled_jets

/-- Undo the fourth-order normalization on a parent patch.  The construction is transparent in
the active set and geometry: roots are multiplied by `R²`, while centers and
radii are dilated by `R` and translated by `c`.  The scale-invariant jet and overlap constants
are exactly preserved. -/
noncomputable def EuclideanAtomFamily.affineRescaleUnitCap {n : ℕ}
    {v : (Fin n → ℝ) → ℝ} {A C R : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily v A 1 C B) (hR : 0 < R) (c : Fin n → ℝ) :
    EuclideanAtomFamily
      (fun x ↦ R ^ 4 * v (R⁻¹ • (x - c))) A R C B where
  root := fun i x ↦ R ^ 2 * atoms.root i (R⁻¹ • (x - c))
  active := atoms.active
  center := fun i ↦ c + R • atoms.center i
  radius := fun i ↦ R * atoms.radius i
  root_eq_zero_of_not_active := by
    intro i hi
    rw [atoms.root_eq_zero_of_not_active i hi]
    ext x
    simp
  radius_pos := by
    intro i hi
    exact mul_pos hR (atoms.radius_pos i hi)
  radius_le_cap := by
    intro i hi
    have hir := atoms.radius_le_cap i hi
    nlinarith
  root_contDiff := by
    intro i
    exact contDiff_const.mul ((atoms.root_contDiff i).comp (by fun_prop))
  root_compact_support := by
    intro i
    have hscaled : HasCompactSupport (fun y ↦ atoms.root i (R⁻¹ • y)) :=
      (atoms.root_compact_support i).comp_smul (inv_ne_zero hR.ne')
    have htranslated : HasCompactSupport (fun x ↦ atoms.root i (R⁻¹ • (x - c))) := by
      simpa [Function.comp_def] using hscaled.comp_homeomorph (Homeomorph.subRight c)
    exact htranslated.mul_left
  supported := by
    intro i x hx
    have hinner : R⁻¹ • (x - c) ∈ Function.support (atoms.root i) := by
      intro hzero
      apply hx
      simp [hzero]
    have hold := atoms.supported i hinner
    rw [Metric.mem_ball] at hold ⊢
    have hdist : dist x (c + R • atoms.center i) =
        R * dist (R⁻¹ • (x - c)) (atoms.center i) := by
      calc
        dist x (c + R • atoms.center i) =
            ‖R • (R⁻¹ • (x - c) - atoms.center i)‖ := by
          rw [dist_eq_norm]
          congr 1
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          abel
        _ = R * ‖R⁻¹ • (x - c) - atoms.center i‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
        _ = R * dist (R⁻¹ • (x - c)) (atoms.center i) := by
          rw [dist_eq_norm]
    rw [hdist]
    exact (mul_lt_mul_iff_right₀ hR).2 hold
  square_identity := by
    intro x
    have hsum := (atoms.square_identity (R⁻¹ • (x - c))).mul_left (R ^ 4)
    convert! hsum using 1
    funext i
    ring
  dilated_overlap := by
    intro x s
    have hset : {i | i ∈ s ∧ i ∈ atoms.active ∧
          x ∈ Metric.ball (c + R • atoms.center i) (A * (R * atoms.radius i))} =
        {i | i ∈ s ∧ i ∈ atoms.active ∧
          R⁻¹ • (x - c) ∈ Metric.ball (atoms.center i) (A * atoms.radius i)} := by
      ext i
      simp only [Set.mem_setOf_eq, Metric.mem_ball]
      have hdist : dist x (c + R • atoms.center i) =
          R * dist (R⁻¹ • (x - c)) (atoms.center i) := by
        calc
          dist x (c + R • atoms.center i) =
              ‖R • (R⁻¹ • (x - c) - atoms.center i)‖ := by
            rw [dist_eq_norm]
            congr 1
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
            abel
          _ = R * ‖R⁻¹ • (x - c) - atoms.center i‖ := by
            rw [norm_smul, Real.norm_of_nonneg hR.le]
          _ = R * dist (R⁻¹ • (x - c)) (atoms.center i) := by
            rw [dist_eq_norm]
      rw [hdist, show A * (R * atoms.radius i) =
        R * (A * atoms.radius i) by ring]
      constructor
      · rintro ⟨his, hia, hball⟩
        exact ⟨his, hia, (mul_lt_mul_iff_right₀ hR).1 hball⟩
      · rintro ⟨his, hia, hball⟩
        exact ⟨his, hia, (mul_lt_mul_iff_right₀ hR).2 hball⟩
    rw [hset]
    exact atoms.dilated_overlap (R⁻¹ • (x - c)) s
  scaled_jets := by
    intro i j hj x
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      R⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)
    let g : (Fin n → ℝ) → ℝ := atoms.root i ∘ L
    have hg : ContDiff ℝ 4 g := (atoms.root_contDiff i).comp L.contDiff
    have htranslate :
        iteratedFDeriv ℝ j (fun y ↦ R ^ 2 * g (y - c)) x =
          iteratedFDeriv ℝ j (fun y ↦ R ^ 2 * g y) (x - c) := by
      simpa [sub_eq_add_neg, add_comm] using
        iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (-c) x
          (f := fun y ↦ R ^ 2 * g y)
    have hscalar :
        iteratedFDeriv ℝ j (fun y ↦ R ^ 2 * g y) (x - c) =
          R ^ 2 • iteratedFDeriv ℝ j g (x - c) := by
      change iteratedFDeriv ℝ j (R ^ 2 • g) (x - c) =
        R ^ 2 • iteratedFDeriv ℝ j g (x - c)
      exact iteratedFDeriv_const_smul_apply
        ((hg.of_le (by exact_mod_cast hj)).contDiffAt)
    have hcomp :
        iteratedFDeriv ℝ j g (x - c) =
          (iteratedFDeriv ℝ j (atoms.root i) (L (x - c))).compContinuousLinearMap
            (fun _ ↦ L) := by
      exact L.iteratedFDeriv_comp_right (atoms.root_contDiff i) (x - c)
        (by exact_mod_cast hj)
    have hnormL : ‖L‖ ≤ R⁻¹ := by
      dsimp only [L]
      calc
        ‖R⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤
            ‖R⁻¹‖ * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ :=
          norm_smul_le (R⁻¹ : ℝ) (ContinuousLinearMap.id ℝ (Fin n → ℝ))
        _ ≤ R⁻¹ * 1 := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          gcongr
          exact ContinuousLinearMap.norm_id_le
        _ = R⁻¹ := mul_one _
    have hprod : (∏ _ : Fin j, ‖L‖) ≤ (R⁻¹) ^ j := by
      calc
        (∏ _ : Fin j, ‖L‖) ≤ ∏ _ : Fin j, R⁻¹ :=
          Finset.prod_le_prod (fun _ _ ↦ norm_nonneg L) (fun _ _ ↦ hnormL)
        _ = (R⁻¹) ^ j := by simp
    have hinvpow : (R⁻¹) ^ j * R ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]
    change ‖iteratedFDeriv ℝ j (fun y ↦ R ^ 2 * g (y - c)) x‖ *
      (R * atoms.radius i) ^ j ≤ C * (R * atoms.radius i) ^ 2
    by_cases hia : i ∈ atoms.active
    · have hradius : 0 < atoms.radius i := atoms.radius_pos i hia
      have hphysical : 0 ≤ (R * atoms.radius i) ^ j :=
        pow_nonneg (mul_nonneg hR.le hradius.le) j
      rw [htranslate, hscalar, hcomp, norm_smul,
        Real.norm_of_nonneg (sq_nonneg R)]
      calc
        R ^ 2 *
            ‖(iteratedFDeriv ℝ j (atoms.root i) (L (x - c))).compContinuousLinearMap
              (fun _ ↦ L)‖ * (R * atoms.radius i) ^ j
            ≤ R ^ 2 *
                (‖iteratedFDeriv ℝ j (atoms.root i) (L (x - c))‖ *
                  ∏ _ : Fin j, ‖L‖) * (R * atoms.radius i) ^ j := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
                  (sq_nonneg R)) hphysical
        _ ≤ R ^ 2 *
                (‖iteratedFDeriv ℝ j (atoms.root i) (L (x - c))‖ * (R⁻¹) ^ j) *
              (R * atoms.radius i) ^ j := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (sq_nonneg R))
              hphysical
        _ = R ^ 2 *
            (‖iteratedFDeriv ℝ j (atoms.root i) (L (x - c))‖ * atoms.radius i ^ j) := by
          rw [mul_pow]
          calc
            R ^ 2 *
                  (‖iteratedFDeriv ℝ j (atoms.root i) (L (x - c))‖ * (R⁻¹) ^ j) *
                (R ^ j * atoms.radius i ^ j) =
              R ^ 2 * ‖iteratedFDeriv ℝ j (atoms.root i) (L (x - c))‖ *
                ((R⁻¹) ^ j * R ^ j) * atoms.radius i ^ j := by ring
            _ = _ := by rw [hinvpow]; ring
        _ ≤ R ^ 2 * (C * atoms.radius i ^ 2) :=
          mul_le_mul_of_nonneg_left
            (atoms.scaled_jets i j hj (L (x - c))) (sq_nonneg R)
        _ = C * (R * atoms.radius i) ^ 2 := by ring
    · have hzero := atoms.root_eq_zero_of_not_active i hia
      have hfun : (fun y ↦ R ^ 2 * g (y - c)) = 0 := by
        funext y
        simp [g, hzero]
      rw [hfun]
      change ‖iteratedFDeriv ℝ j (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x‖ *
        (R * atoms.radius i) ^ j ≤ C * (R * atoms.radius i) ^ 2
      rw [iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero, zero_mul]
      have hold := atoms.scaled_jets i 0 (by norm_num) (L (x - c))
      rw [hzero, norm_iteratedFDeriv_zero] at hold
      simp only [Pi.zero_apply, norm_zero, zero_mul] at hold
      calc
        0 ≤ R ^ 2 * (C * atoms.radius i ^ 2) :=
          mul_nonneg (sq_nonneg R) hold
        _ = C * (R * atoms.radius i) ^ 2 := by ring

/-- When the parent intrinsic scale is at most one, undoing normalization lands directly in the
unit-cap interface used by the global patch assembly. -/
noncomputable def EuclideanAtomFamily.affineRescaleToUnitCap {n : ℕ}
    {v : (Fin n → ℝ) → ℝ} {A C R : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily v A 1 C B) (hR : 0 < R) (hRone : R ≤ 1)
    (c : Fin n → ℝ) :
    EuclideanAtomFamily
      (fun x ↦ R ^ 4 * v (R⁻¹ • (x - c))) A 1 C B :=
  (atoms.affineRescaleUnitCap hR c).increaseRadiusCap hRone

/-- Change the target of a localized family along a proved function equality. -/
def LocalizedEuclideanAtomFamily.congrTarget {n : ℕ} {u v : (Fin n → ℝ) → ℝ}
    {A radiusCap C parentRadius parentDilation : ℝ} {B : ℕ}
    {parentCenter : Fin n → ℝ}
    (atoms : LocalizedEuclideanAtomFamily u A radiusCap C B
      parentCenter parentRadius parentDilation)
    (h : u = v) : LocalizedEuclideanAtomFamily v A radiusCap C B
      parentCenter parentRadius parentDilation := by
  rw [← h]
  exact atoms

/-- Changing only the represented target does not change the active atom indices. -/
@[simp] theorem LocalizedEuclideanAtomFamily.congrTarget_atoms_active {n : ℕ}
    {u v : (Fin n → ℝ) → ℝ} {A radiusCap C parentRadius parentDilation : ℝ}
    {B : ℕ} {parentCenter : Fin n → ℝ}
    (atoms : LocalizedEuclideanAtomFamily u A radiusCap C B
      parentCenter parentRadius parentDilation) (h : u = v) :
    (atoms.congrTarget h).atoms.active = atoms.atoms.active := by
  subst v
  rfl

/-- Undo fourth-order intrinsic normalization while preserving localization inside the
corresponding physical parent ball. -/
noncomputable def LocalizedEuclideanAtomFamily.affineRescaleToUnitCap {n : ℕ}
    {v : (Fin n → ℝ) → ℝ} {A C R r D : ℝ} {B : ℕ}
    (atoms : LocalizedEuclideanAtomFamily v A 1 C B 0 (r / R) D)
    (hR : 0 < R) (hRone : R ≤ 1) (c : Fin n → ℝ) :
    LocalizedEuclideanAtomFamily
      (fun x ↦ R ^ 4 * v (R⁻¹ • (x - c))) A 1 C B c r D where
  atoms := atoms.atoms.affineRescaleToUnitCap hR hRone c
  dilated_ball_subset_parent := by
    intro i hi x hx
    have hiOld : i ∈ atoms.atoms.active := by
      simpa [EuclideanAtomFamily.affineRescaleToUnitCap,
        EuclideanAtomFamily.affineRescaleUnitCap,
        EuclideanAtomFamily.increaseRadiusCap] using hi
    have hxOld : R⁻¹ • (x - c) ∈
        Metric.ball (atoms.atoms.center i) (A * atoms.atoms.radius i) := by
      rw [Metric.mem_ball] at hx ⊢
      have hdist : dist x (c + R • atoms.atoms.center i) =
          R * dist (R⁻¹ • (x - c)) (atoms.atoms.center i) := by
        calc
          dist x (c + R • atoms.atoms.center i) =
              ‖R • (R⁻¹ • (x - c) - atoms.atoms.center i)‖ := by
            rw [dist_eq_norm]
            congr 1
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
            abel
          _ = R * ‖R⁻¹ • (x - c) - atoms.atoms.center i‖ := by
            rw [norm_smul, Real.norm_of_nonneg hR.le]
          _ = R * dist (R⁻¹ • (x - c)) (atoms.atoms.center i) := by
            rw [dist_eq_norm]
      change dist x (c + R • atoms.atoms.center i) < A * (R * atoms.atoms.radius i) at hx
      rw [hdist, show A * (R * atoms.atoms.radius i) =
        R * (A * atoms.atoms.radius i) by ring] at hx
      exact (mul_lt_mul_iff_right₀ hR).mp hx
    have hold := atoms.dilated_ball_subset_parent i hiOld hxOld
    rw [Metric.mem_ball] at hold ⊢
    have hdist : dist x c = R * dist (R⁻¹ • (x - c)) 0 := by
      calc
        dist x c = ‖x - c‖ := dist_eq_norm x c
        _ = ‖R • (R⁻¹ • (x - c))‖ := by
          rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
        _ = R * ‖R⁻¹ • (x - c)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
        _ = R * dist (R⁻¹ • (x - c)) 0 := by rw [dist_zero_right]
    rw [hdist]
    have hmul := mul_lt_mul_of_pos_left hold hR
    convert! hmul using 1; field_simp [hR.ne']

/-- Undo intrinsic normalization for the actual fine-cover parent contribution.  The exact cutoff
pullback identity turns the normalized localized atoms into atoms for the physical parent
summand, preserving every quantitative constant. -/
noncomputable def LocalizedEuclideanAtomFamily.intrinsicCoverParentToPhysical {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {D sigma parentA A C : ℝ} {parentB B : ℕ}
    (hu : NormalizedNonnegativeC6 u)
    (cover : FineQuantitativeScaleCover u D sigma parentA parentB) {i : ℕ}
    (hi : i ∈ cover.active)
    (atoms : LocalizedEuclideanAtomFamily
      (fun z ↦ cover.intrinsicCutoff i z ^ 2 *
        intrinsicRescaledPatch u (cover.center i)
          (nonnegativeJetScale u (cover.center i)) z)
      A 1 C B 0
      (cover.radius i / nonnegativeJetScale u (cover.center i)) D) :
    LocalizedEuclideanAtomFamily (fun x ↦ cover.cutoff i x ^ 2 * u x)
      A 1 C B (cover.center i) (cover.radius i) D := by
  let R := nonnegativeJetScale u (cover.center i)
  have hr : 0 < cover.radius i := cover.radius_pos i hi
  have hR : 0 < R := hr.trans_le (cover.radius_comparable i hi).1
  have hRone : R ≤ 1 := by
    simpa [R] using nonnegativeJetScale_le_one hu (cover.center i)
  let physical := atoms.affineRescaleToUnitCap hR hRone (cover.center i)
  have htarget :
      (fun x ↦ R ^ 4 *
        (cover.intrinsicCutoff i (R⁻¹ • (x - cover.center i)) ^ 2 *
          intrinsicRescaledPatch u (cover.center i) R
            (R⁻¹ • (x - cover.center i)))) =
        (fun x ↦ cover.cutoff i x ^ 2 * u x) := by
    funext x
    have harg : cover.center i + R • (R⁻¹ • (x - cover.center i)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      abel
    simp only [FineQuantitativeScaleCover.intrinsicCutoff, intrinsicRescaledPatch]
    rw [show nonnegativeJetScale u (cover.center i) = R from rfl, harg]
    rw [show R ^ 4 * (cover.cutoff i x ^ 2 * ((R ^ 4)⁻¹ * u x)) =
      (R ^ 4 * (R ^ 4)⁻¹) * (cover.cutoff i x ^ 2 * u x) by ring,
      mul_inv_cancel₀ (pow_ne_zero 4 hR.ne'), one_mul]
  exact physical.congrTarget htarget

/-- Change only the definitionally represented target function along a proved function equality. -/
def EuclideanAtomFamily.congrTarget {n : ℕ} {u v : (Fin n → ℝ) → ℝ}
    {A radiusCap C : ℝ} {B : ℕ} (atoms : EuclideanAtomFamily u A radiusCap C B)
    (h : u = v) : EuclideanAtomFamily v A radiusCap C B := by
  rw [← h]
  exact atoms

/-- Atomizing the intrinsic normalized patch and undoing its affine normalization gives atoms for
the original function, with no loss in the scale-invariant jet or overlap constants. -/
noncomputable def EuclideanAtomFamily.intrinsicPatchToPhysical {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {c : Fin n → ℝ} {A C : ℝ} {B : ℕ}
    (atoms : EuclideanAtomFamily
      (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) A 1 C B)
    (hR : 0 < nonnegativeJetScale u c) (hRone : nonnegativeJetScale u c ≤ 1) :
    EuclideanAtomFamily u A 1 C B := by
  let R := nonnegativeJetScale u c
  let physical := atoms.affineRescaleToUnitCap hR hRone c
  have htarget :
      (fun x ↦ R ^ 4 * intrinsicRescaledPatch u c R (R⁻¹ • (x - c))) = u := by
    funext x
    have harg : c + R • (R⁻¹ • (x - c)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      abel
    simp only [intrinsicRescaledPatch, harg]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hR.ne'), one_mul]
  exact physical.congrTarget htarget
/-- Uniform Euclidean atoms with constants independent of the normalized input function. -/
def HasUniformEuclideanAtomDecomposition (n : ℕ) : Prop :=
  ∀ A radiusCap : ℝ, 1 ≤ A → 0 < radiusCap → radiusCap ≤ 1 →
    ∃ C : ℝ, ∃ B : ℕ, 0 < C ∧ 0 < B ∧
      ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u →
        Nonempty (EuclideanAtomFamily u A radiusCap C B)

/-- The unit-radius-cap form of the Euclidean atom theorem.  Spatial contraction upgrades this
apparently weaker statement to every prescribed positive cap at most one. -/
def HasUniformEuclideanAtomDecompositionAtOne (n : ℕ) : Prop :=
  ∀ A : ℝ, 1 ≤ A →
    ∃ C : ℝ, ∃ B : ℕ, 0 < C ∧ 0 < B ∧
      ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u →
        Nonempty (EuclideanAtomFamily u A 1 C B)

/-- It is enough to construct uniform atoms with unit radius cap.  Contracting the normalized
input and pulling the resulting roots back supplies any smaller prescribed cap. -/
theorem hasUniformEuclideanAtomDecomposition_of_atOne {n : ℕ}
    (hone : HasUniformEuclideanAtomDecompositionAtOne n) :
    HasUniformEuclideanAtomDecomposition n := by
  intro A radiusCap hA hradius hradiusOne
  rcases hone A hA with ⟨C, B, hC, hB, hatoms⟩
  refine ⟨C / radiusCap ^ 2, B, ?_, hB, ?_⟩
  · exact div_pos hC (sq_pos_of_pos hradius)
  · intro u hu
    have hcontracted := hu.comp_smul hradius hradiusOne
    rcases hatoms (fun x ↦ u (radiusCap • x)) hcontracted with ⟨atoms⟩
    exact ⟨atoms.contractRadius hradius⟩
/-- The lifted one-dimensional interval partition preserves the child square identity. -/
theorem liftedAtom_square_identity {n : ℕ} (v η : ℕ → ((Fin n → ℝ) → ℝ))
    (x : Fin n → ℝ) (hv : HasSum (fun i ↦ v i x ^ 2) 1)
    (hη : HasSum (fun i ↦ η i x ^ 2) 1) :
    HasSum (fun p : ℕ × ℕ ↦ (v p.1 x * η p.2 x) ^ 2) 1 := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ v p.1 x ^ 2 * η p.2 x ^ 2) :=
    hv.summable.mul_of_nonneg hη.summable (fun i ↦ sq_nonneg (v i x))
      (fun i ↦ sq_nonneg (η i x))
  simpa [mul_pow] using hv.mul hη hprod


/-- Reindex the two countable child families by one natural number.  This is the concrete
indexing used when a cutoff family and a recursively decomposed residual are multiplied. -/
theorem liftedAtom_square_identity_nat {n : ℕ}
    (v η : ℕ → ((Fin n → ℝ) → ℝ)) (x : Fin n → ℝ)
    (hv : HasSum (fun i ↦ v i x ^ 2) 1)
    (hη : HasSum (fun i ↦ η i x ^ 2) 1) :
    HasSum (fun k : ℕ ↦
      let p := Nat.pairEquiv.symm k
      (v p.1 x * η p.2 x) ^ 2) 1 := by
  have hp : HasSum (fun p : ℕ × ℕ ↦ (v p.1 x * η p.2 x) ^ 2) 1 :=
    liftedAtom_square_identity v η x hv hη
  have hreindexed : HasSum
      ((fun p : ℕ × ℕ ↦ (v p.1 x * η p.2 x) ^ 2) ∘ Nat.pairEquiv.symm) 1 :=
    (Nat.pairEquiv.symm.hasSum_iff).2 hp
  change HasSum
    ((fun p : ℕ × ℕ ↦ (v p.1 x * η p.2 x) ^ 2) ∘ Nat.pairEquiv.symm) 1
  exact hreindexed

/-- Products of two `C⁴` atom factors remain `C⁴`. -/
theorem atomProduct_contDiff_four {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) :
    ContDiff ℝ 4 (fun x ↦ f x * g x) := by
  exact hf.mul hg

/-- A scale-invariant product rule through the four derivatives retained by atom roots. -/
theorem norm_iteratedFDeriv_mul_scaled_le_four {m j : ℕ}
    {f g : (Fin m → ℝ) → ℝ} {r Mf Mg : ℝ} {x : Fin m → ℝ}
    (hr : 0 < r) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (hfbound : ∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q f x‖ * r ^ q ≤ Mf)
    (hgbound : ∀ q, q ≤ 4 → ‖iteratedFDeriv ℝ q g x‖ * r ^ q ≤ Mg)
    (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ * r ^ j ≤ 16 * Mf * Mg := by
  have hbase := norm_iteratedFDeriv_mul_le hf hg x (n := j) (by exact_mod_cast hj)
  have hscaled := mul_le_mul_of_nonneg_right hbase (pow_nonneg hr.le j)
  calc
    ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ * r ^ j ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖) * r ^ j := hscaled
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i f x‖ * r ^ i) *
            (‖iteratedFDeriv ℝ (j - i) g x‖ * r ^ (j - i)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ j := Finset.mem_range_succ_iff.mp hi
      rw [show r ^ j = r ^ i * r ^ (j - i) by rw [← pow_add, Nat.add_sub_of_le hi_le]]
      ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf * Mg := by
      apply Finset.sum_le_sum
      intro i hi
      have hi_le_j : i ≤ j := Finset.mem_range_succ_iff.mp hi
      have hi_le : i ≤ 4 := hi_le_j.trans hj
      have hji_le : j - i ≤ 4 := (Nat.sub_le j i).trans hj
      gcongr
      · exact hfbound i hi_le
      · exact hgbound (j - i) hji_le
    _ = (2 : ℝ) ^ j * Mf * Mg := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
    _ ≤ 16 * Mf * Mg := by
      have hpow : (2 : ℝ) ^ j ≤ 16 := by
        interval_cases j <;> norm_num
      gcongr
/-- Parent cutoff, normal interval cutoff, and tangential child root retain the required
`radius^(2-j)` scaling after lifting. -/
theorem liftedAtom_scaledJets {m j : ℕ}
    {parent normal child : (Fin m → ℝ) → ℝ} {r Mparent Mnormal Cchild : ℝ}
    {x : Fin m → ℝ} (hr : 0 < r)
    (hMparent : 0 ≤ Mparent) (hMnormal : 0 ≤ Mnormal) (hCchild : 0 ≤ Cchild)
    (hparent : ContDiff ℝ 4 parent) (hnormal : ContDiff ℝ 4 normal)
    (hchild : ContDiff ℝ 4 child)
    (hparent_bound : ∀ q, q ≤ 4 →
      ‖iteratedFDeriv ℝ q parent x‖ * r ^ q ≤ Mparent)
    (hnormal_bound : ∀ q, q ≤ 4 →
      ‖iteratedFDeriv ℝ q normal x‖ * r ^ q ≤ Mnormal)
    (hchild_bound : ∀ q, q ≤ 4 →
      ‖iteratedFDeriv ℝ q child x‖ * r ^ q ≤ Cchild * r ^ 2)
    (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (fun y ↦ parent y * normal y * child y) x‖ * r ^ j ≤
      256 * Mparent * Mnormal * Cchild * r ^ 2 := by
  have hparentNormal : ContDiff ℝ 4 (fun y ↦ parent y * normal y) :=
    hparent.mul hnormal
  have hparentNormal_bound : ∀ q, q ≤ 4 →
      ‖iteratedFDeriv ℝ q (fun y ↦ parent y * normal y) x‖ * r ^ q ≤
        16 * Mparent * Mnormal := by
    intro q hq
    exact norm_iteratedFDeriv_mul_scaled_le_four hr hMparent hMnormal
      hparent hnormal hparent_bound hnormal_bound hq
  have hleft_nonnegative : 0 ≤ 16 * Mparent * Mnormal := by positivity
  have hright_nonnegative : 0 ≤ Cchild * r ^ 2 :=
    mul_nonneg hCchild (sq_nonneg r)
  have h := norm_iteratedFDeriv_mul_scaled_le_four hr hleft_nonnegative
    hright_nonnegative hparentNormal hchild hparentNormal_bound hchild_bound hj
  calc
    ‖iteratedFDeriv ℝ j (fun y ↦ parent y * normal y * child y) x‖ * r ^ j ≤
        16 * (16 * Mparent * Mnormal) * (Cchild * r ^ 2) := h
    _ = 256 * Mparent * Mnormal * Cchild * r ^ 2 := by ring
/-- If an atom factor has compact topological support, so does its product with another factor. -/
theorem atomProduct_compact_support {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ}
    (hf : HasCompactSupport f)
    (_hg : HasCompactSupport g) :
    HasCompactSupport fun x ↦ f x * g x := by
  exact hf.mul_right

/-- A product atom is supported wherever either chosen factor is supported. -/
theorem atomProduct_support_subset_left {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ) :
    Function.support (fun x ↦ f x * g x) ⊆ Function.support f := by
  rw [Function.support_mul]
  exact Set.inter_subset_left

/-- The symmetric support inclusion for product atoms. -/
theorem atomProduct_support_subset_right {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ) :
    Function.support (fun x ↦ f x * g x) ⊆ Function.support g := by
  rw [Function.support_mul]
  exact Set.inter_subset_right

/-- A globally `C⁴` root for the positive-value alternative.  Regularizing before taking the
square root avoids any loss of smoothness away from the cutoff support. -/
def regularizedPositivePatchRoot {n : ℕ} (a : ℝ)
    (cutoff function : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  cutoff x * Real.sqrt (positiveIdentityRegularization a (function x))

theorem regularizedPositivePatchRoot_contDiff {n : ℕ} {a : ℝ}
    {cutoff function : (Fin n → ℝ) → ℝ}
    (ha : 0 < a) (hcutoff : ContDiff ℝ 4 cutoff) (hfunction : ContDiff ℝ 4 function) :
    ContDiff ℝ 4 (regularizedPositivePatchRoot a cutoff function) := by
  have hreg : ContDiff ℝ 4 (fun x ↦ positiveIdentityRegularization a (function x)) :=
    (positiveIdentityRegularization_contDiff a).comp hfunction
  have hsqrt : ContDiff ℝ 4
      (fun x ↦ Real.sqrt (positiveIdentityRegularization a (function x))) :=
    hreg.sqrt (fun x ↦ ne_of_gt (positiveIdentityRegularization_pos ha))
  exact hcutoff.mul hsqrt

theorem regularizedPositivePatchRoot_compactSupport {n : ℕ} {a : ℝ}
    {cutoff function : (Fin n → ℝ) → ℝ} (hcutoff : HasCompactSupport cutoff) :
    HasCompactSupport (regularizedPositivePatchRoot a cutoff function) := by
  exact hcutoff.mul_right

theorem support_regularizedPositivePatchRoot_subset {n : ℕ} (a : ℝ)
    (cutoff function : (Fin n → ℝ) → ℝ) :
    Function.support (regularizedPositivePatchRoot a cutoff function) ⊆
      Function.support cutoff := by
  intro x hx hzero
  apply hx
  simp [regularizedPositivePatchRoot, hzero]

/-- On the support of the cutoff, a positive lower bound makes the regularized root an exact
square root.  Outside that support both sides vanish. -/
theorem regularizedPositivePatchRoot_sq {n : ℕ} {a : ℝ}
    {cutoff function : (Fin n → ℝ) → ℝ} (ha : 0 < a)
    (hlower : ∀ x, cutoff x ≠ 0 → a ≤ function x) (x : Fin n → ℝ) :
    regularizedPositivePatchRoot a cutoff function x ^ 2 = cutoff x ^ 2 * function x := by
  by_cases hcut : cutoff x = 0
  · simp [regularizedPositivePatchRoot, hcut]
  · have heq := positiveIdentityRegularization_eq_self ha (hlower x hcut)
    rw [regularizedPositivePatchRoot, mul_pow, heq,
      Real.sq_sqrt (le_trans ha.le (hlower x hcut))]

/-- Turn the regularized positive-value root into a complete one-atom localized family.  Thus the
positive branch of the successor only has to establish its quantitative lower and jet bounds. -/
noncomputable def regularizedPositiveLocalizedAtomFamily {n : ℕ}
    {cutoff function : (Fin n → ℝ) → ℝ}
    {a A radiusCap C r parentRadius parentDilation : ℝ}
    {center parentCenter : Fin n → ℝ}
    (ha : 0 < a) (hlower : ∀ x, cutoff x ≠ 0 → a ≤ function x)
    (hr : 0 < r) (hrCap : r ≤ radiusCap) (hC : 0 ≤ C)
    (hcutoffSmooth : ContDiff ℝ 4 cutoff) (hfunctionSmooth : ContDiff ℝ 4 function)
    (hcutoffCompact : HasCompactSupport cutoff)
    (hcutoffSupport : Function.support cutoff ⊆ Metric.ball center r)
    (hjets : ∀ j, j ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ j (regularizedPositivePatchRoot a cutoff function) x‖ * r ^ j ≤
        C * r ^ 2)
    (hlocal : Metric.ball center (A * r) ⊆
      Metric.ball parentCenter (parentDilation * parentRadius)) :
    LocalizedEuclideanAtomFamily (fun x ↦ cutoff x ^ 2 * function x)
      A radiusCap C 1 parentCenter parentRadius parentDilation :=
  singleLocalizedEuclideanAtomFamily hr hrCap hC
    (regularizedPositivePatchRoot_contDiff ha hcutoffSmooth hfunctionSmooth)
    (regularizedPositivePatchRoot_compactSupport hcutoffCompact)
    ((support_regularizedPositivePatchRoot_subset a cutoff function).trans hcutoffSupport)
    (fun x ↦ (regularizedPositivePatchRoot_sq ha hlower x).symm) hjets hlocal

/-- The lower-dimensional envelope produced by the exact local split remains nonnegative. -/
theorem UniformLocalSplitData.residual_nonnegative {n : ℕ}
    {input : NormalizedLocalSplitInput n} (data : UniformLocalSplitData input)
    (y : Fin n → ℝ) : 0 ≤ data.residual y := by
  rw [data.residual_eq_envelope]
  exact input.nonnegative_on (data.graph.graph y, y) (data.graph.graph_point_mem y)
/-- A common derivative bound for a cutoff and a nonnegative residual gives one explicit common
normalization constant for the cutoff residual.  This is the uniform normalization required before
applying the lower-dimensional induction hypothesis. -/
theorem normalized_cutoffResidual {n : ℕ} {zeta psi : (Fin n → ℝ) → ℝ}
    (hpsi_nonnegative : ∀ x, 0 ≤ psi x)
    (hzeta_smooth : ContDiff ℝ 6 zeta) (hpsi_smooth : ContDiff ℝ 6 psi)
    (hzeta_compact : HasCompactSupport zeta) {Azeta Apsi : ℝ}
    (hAzeta : 0 ≤ Azeta) (hApsi : 0 ≤ Apsi)
    (hzeta_bound : ∀ j, j ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ j zeta x‖ ≤ Azeta)
    (hpsi_bound : ∀ j, j ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ j psi x‖ ≤ Apsi) :
    let K := max 1 (64 * (64 * Azeta * Azeta) * Apsi)
    NormalizedNonnegativeC6 (fun x ↦ K⁻¹ * (zeta x ^ 2 * psi x)) := by
  let square : (Fin n → ℝ) → ℝ := fun x ↦ zeta x * zeta x
  let K : ℝ := max 1 (64 * (64 * Azeta * Azeta) * Apsi)
  have hsquare_smooth : ContDiff ℝ 6 square := hzeta_smooth.mul hzeta_smooth
  have hsquare_bound : ∀ j, j ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ j square x‖ ≤ 64 * Azeta * Azeta := by
    intro j hj x
    have h := norm_iteratedFDeriv_mul_scaled_le_of_contDiffAt
      (m := n) (n := j) (f := zeta) (g := zeta) (r := 1)
      zero_lt_one hAzeta hAzeta hzeta_smooth.contDiffAt hzeta_smooth.contDiffAt
      (fun q hq ↦ by simpa using hzeta_bound q hq x)
      (fun q hq ↦ by simpa using hzeta_bound q hq x) hj
    simpa [square] using h
  have hproduct_smooth : ContDiff ℝ 6 (fun x ↦ square x * psi x) :=
    hsquare_smooth.mul hpsi_smooth
  have hproduct_bound : ∀ j, j ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ square y * psi y) x‖ ≤
        64 * (64 * Azeta * Azeta) * Apsi := by
    intro j hj x
    have hSquareNonneg : 0 ≤ 64 * Azeta * Azeta := by positivity
    have h := norm_iteratedFDeriv_mul_scaled_le_of_contDiffAt
      (m := n) (n := j) (f := square) (g := psi) (r := 1)
      zero_lt_one hSquareNonneg hApsi hsquare_smooth.contDiffAt hpsi_smooth.contDiffAt
      (fun q hq ↦ by simpa using hsquare_bound q hq x)
      (fun q hq ↦ by simpa using hpsi_bound q hq x) hj
    simpa using h
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcompact : HasCompactSupport (fun x ↦ square x * psi x) := by
    have hsquareCompact : HasCompactSupport square := by
      rw [show square = zeta * zeta by
        funext x
        simp [square, pow_two]]
      exact hzeta_compact.mul_right
    exact hsquareCompact.mul_right
  have hnormalized := normalizedNonnegativeC6_of_bound
    (u := fun x ↦ square x * psi x)
    (fun x ↦ mul_nonneg (mul_self_nonneg (zeta x)) (hpsi_nonnegative x))
    hproduct_smooth hcompact K hK
    (fun j hj x ↦ (hproduct_bound j hj x).trans (le_max_right _ _))
  simpa [K, square, pow_two] using hnormalized
/-- The positive-value alternative is now a complete theorem: the actual fine-cover cutoff times
the intrinsic parent patch is one localized square with a dimension- and scale-independent atom
bound.  The positive branch is fully quantitative. -/
theorem exists_uniform_positiveLocalizedParentAtom
    (C delta parentA atomA parentDilation sigma : ℝ)
    (hC : 0 ≤ C) (hdelta : 0 < delta) (hparentA : 1 ≤ parentA)
    (hdilation : 2 * atomA ≤ parentDilation)
    (hsigma : 2 * sigma ≤ positiveValueCutoffRadius C delta) :
    ∃ Katom : ℝ, 0 < Katom ∧
      ∀ {n : ℕ} {u : (Fin n → ℝ) → ℝ} {parentB : ℕ}
        (cover : FineQuantitativeScaleCover
          u parentDilation sigma parentA parentB),
        NormalizedNonnegativeC6 u → NonnegativeJetControl u C →
        ∀ {i : ℕ}, i ∈ cover.active →
          delta ≤ intrinsicRescaledPatch u (cover.center i)
            (nonnegativeJetScale u (cover.center i)) 0 →
          Nonempty (LocalizedEuclideanAtomFamily
            (fun z ↦ cover.intrinsicCutoff i z ^ 2 *
              intrinsicRescaledPatch u (cover.center i)
                (nonnegativeJetScale u (cover.center i)) z)
            atomA 1 Katom 1 0
            (cover.radius i / nonnegativeJetScale u (cover.center i))
            parentDilation) := by
  obtain ⟨Katom, hKatom, hrootBound⟩ :=
    FineQuantitativeScaleCover.exists_positiveRoot_uniform_atom_bound
      C delta parentA hC hdelta hparentA
  refine ⟨Katom, hKatom, ?_⟩
  intro n u parentB cover hu hcontrol i hi hcenter
  let R := nonnegativeJetScale u (cover.center i)
  let r := cover.radius i
  let s := cover.intrinsicCutoffRadius i
  have hr : 0 < r := cover.radius_pos i hi
  have hR : 0 < R := hr.trans_le (cover.radius_comparable i hi).1
  have hs : 0 < s := cover.intrinsicCutoffRadius_pos hi
  have hsCap : s ≤ 1 := by
    calc
      s ≤ 2 * sigma := cover.intrinsicCutoffRadius_le_two_mul hi
      _ ≤ positiveValueCutoffRadius C delta := hsigma
      _ ≤ 1 := positiveValueCutoffRadius_le_one C delta
  refine ⟨singleLocalizedEuclideanAtomFamily hs hsCap hKatom.le
    (cover.positiveRoot_contDiff hu i hdelta)
    (cover.positiveRoot_compactSupport hi delta)
    (cover.support_positiveRoot_subset hi delta)
    (fun z ↦ (cover.positiveRoot_sq hu hcontrol hi hdelta hcenter hsigma z).symm)
    (fun j hj z ↦ hrootBound cover hu hcontrol hi hsigma z j hj) ?_⟩
  apply Metric.ball_subset_ball
  have hratio : 0 ≤ r / R := (div_pos hr hR).le
  calc
    atomA * s = (2 * atomA) * (r / R) := by
      dsimp [s, FineQuantitativeScaleCover.intrinsicCutoffRadius, r, R]
      ring
    _ ≤ parentDilation * (r / R) :=
      mul_le_mul_of_nonneg_right hdilation hratio

/-- The zero-dimensional Euclidean atom theorem, used as the base of dimension induction. -/
theorem uniformEuclideanAtoms_zero : HasUniformEuclideanAtomDecomposition 0 := by
  intro A radiusCap hA hradius hradiusOne
  let C : ℝ := 1 / radiusCap ^ 2
  refine ⟨C, 1, ?_, by norm_num, ?_⟩
  · dsimp [C]
    positivity
  · intro u hu
    let root : ℕ → ((Fin 0 → ℝ) → ℝ) := fun i =>
      if i = 0 then fun _ => Real.sqrt (u 0) else 0
    refine ⟨{
      root := root
      active := {0}
      center := fun _ => 0
      radius := fun _ => radiusCap
      root_eq_zero_of_not_active := ?_
      radius_pos := ?_
      radius_le_cap := ?_
      root_contDiff := ?_
      root_compact_support := ?_
      supported := ?_
      square_identity := ?_
      dilated_overlap := ?_
      scaled_jets := ?_
    }⟩
    · intro i hi
      have hi0 : i ≠ 0 := by simpa using hi
      simp [root, hi0]
    · intro i hi
      exact hradius
    · intro i hi
      exact le_rfl
    · intro i
      have hconst : root i = fun _ => root i 0 := by
        funext x
        rw [Subsingleton.elim x 0]
      rw [hconst]
      exact contDiff_const
    · intro i
      exact Set.toFinite (tsupport (root i)) |>.isCompact
    · intro i x hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      subst x
      simpa [Metric.mem_ball] using hradius
    · intro x
      have hx0 : x = 0 := Subsingleton.elim _ _
      subst x
      convert (hasSum_ite_eq 0 (u 0) :
        HasSum (fun i : ℕ => if i = 0 then u 0 else 0) (u 0)) using 1
      funext i
      by_cases hi : i = 0
      · subst i
        simp only [root, if_pos]
        exact Real.sq_sqrt (hu.nonnegative 0)
      · simp [root, hi]
    · intro x s
      have hsub : {i | i ∈ s ∧ i ∈ ({0} : Set ℕ) ∧
          x ∈ Metric.ball 0 (A * radiusCap)} ⊆ ({0} : Set ℕ) := by
        intro i hi
        exact hi.2.1
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)
    · intro i j hj x
      have hCr : C * radiusCap ^ 2 = 1 := by
        dsimp [C]
        field_simp
      have hu1 := hu.iteratedFDeriv_le_one 0 (by norm_num) 0
      have hu0 : 0 ≤ u 0 := hu.nonnegative 0
      have huupper : u 0 ≤ 1 := by
        exact (le_abs_self (u 0)).trans (by
          simpa [iteratedFDeriv_zero_apply, Real.norm_eq_abs] using hu1)
      have hsqrt : Real.sqrt (u 0) ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact huupper
      have hrootle : ‖root i x‖ ≤ 1 := by
        by_cases hi : i = 0
        · subst i
          simpa [root, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt
        · simp [root, hi]
      have hconst : root i = fun _ => root i x := by
        funext y
        rw [Subsingleton.elim y x]
      rw [hconst]
      rcases j with _ | j
      · simpa [iteratedFDeriv_zero_apply, hCr] using hrootle
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
        simp [hCr]
-- The normalization witness is retained in the family interface even when this layer only
-- forwards it.
set_option linter.unusedVariables false in
/-- Uniform realization of localized parent contributions.  The local atom constants may depend
on the quantitative cutoff constant `parentA`; this quantifier order is essential because the
intrinsically rescaled cutoff derivatives are bounded by a power of `parentA`. -/
def HasUniformLocalizedParentAtomRealization (q : ℕ) : Prop :=
  ∀ A : ℝ, 1 ≤ A →
    ∃ parentDilation σ : ℝ,
      2 ≤ parentDilation ∧ 0 < σ ∧ σ ≤ 1 ∧
      ∀ parentA : ℝ, 1 ≤ parentA →
        ∃ C : ℝ, ∃ childB : ℕ, 0 < C ∧ 0 < childB ∧
          ∀ {parentB : ℕ} (u : (Fin q → ℝ) → ℝ)
            (hu : NormalizedNonnegativeC6 u)
            (cover : FineQuantitativeScaleCover
              u parentDilation σ parentA parentB),
            ∃ patch : ∀ i, LocalizedEuclideanAtomFamily
                (fun x ↦ cover.cutoff i x ^ 2 * u x) A 1 C childB
                (cover.center i) (cover.radius i) parentDilation,
              ∀ i, i ∉ cover.active → (patch i).atoms.active = ∅

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.CurvatureDichotomy
section
open Set
open scoped BigOperators Topology
noncomputable section
namespace OptimalConvergenceRates.QuarticConvergence

/-- A bilinear map whose norm is larger than `r` has a pair of unit vectors on which its
absolute value is larger than `r`. -/
theorem exists_unit_pair_of_lt_norm {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖H‖) :
    ∃ x y : Fin n → ℝ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r < |H ![x, y]| := by
  have hex : ∃ m, r * ∏ i, ‖m i‖ < ‖H m‖ := by
    by_contra h
    push Not at h
    exact (not_le_of_gt hr) (H.opNorm_le_bound hr0 h)
  rcases hex with ⟨m, hm⟩
  have hmrepr : ![m 0, m 1] = m := by
    ext i
    fin_cases i <;> simp
  rw [← hmrepr] at hm
  have hm0 : ‖m 0‖ ≠ 0 := by
    intro hzero
    have hmzero : m 0 = 0 := norm_eq_zero.mp hzero
    have hHzero : H ![m 0, m 1] = 0 := H.map_coord_zero 0 (by simp [hmzero])
    rw [hHzero, norm_zero] at hm
    have hprod0 : (∏ i, ‖![m 0, m 1] i‖) = 0 := by simp [hzero]
    rw [hprod0, mul_zero] at hm
    exact (lt_irrefl 0 hm)
  have hm1 : ‖m 1‖ ≠ 0 := by
    intro hzero
    have hmzero : m 1 = 0 := norm_eq_zero.mp hzero
    have hHzero : H ![m 0, m 1] = 0 := H.map_coord_zero 1 (by simp [hmzero])
    rw [hHzero, norm_zero] at hm
    have hprod0 : (∏ i, ‖![m 0, m 1] i‖) = 0 := by simp [hzero]
    rw [hprod0, mul_zero] at hm
    exact (lt_irrefl 0 hm)
  let x : Fin n → ℝ := ‖m 0‖⁻¹ • m 0
  let y : Fin n → ℝ := ‖m 1‖⁻¹ • m 1
  have hx : ‖x‖ = 1 := by
    simp [x, norm_smul, hm0]
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hm1]
  refine ⟨x, y, hx, hy, ?_⟩
  dsimp [x, y]
  have hvec : ![‖m 0‖⁻¹ • m 0, ‖m 1‖⁻¹ • m 1] =
      fun i ↦ ![‖m 0‖⁻¹, ‖m 1‖⁻¹] i • ![m 0, m 1] i := by
    ext i
    fin_cases i <;> simp
  rw [hvec, H.map_smul_univ]
  rw [Real.norm_eq_abs] at hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_of_nonneg (norm_nonneg (m 0)),
    abs_of_nonneg (norm_nonneg (m 1))]
  have hn0pos : 0 < ‖m 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm0)
  have hn1pos : 0 < ‖m 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm1)
  have hpos : 0 < ‖m 0‖ * ‖m 1‖ := mul_pos hn0pos hn1pos
  have hinv : ‖m 0‖⁻¹ * ‖m 1‖⁻¹ * |H ![m 0, m 1]| =
      |H ![m 0, m 1]| / (‖m 0‖ * ‖m 1‖) := by
    field_simp
  rw [hinv]
  apply (lt_div_iff₀' hpos).2
  simpa [Fin.prod_univ_two, mul_assoc, mul_left_comm, mul_comm] using hm


theorem bilinear_neg_right {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    (x y : Fin n → ℝ) : H ![x, -y] = -H ![x, y] := by
  calc
    H ![x, -y] = (H.curryLeft x) (fun i : Fin 1 ↦ (-1 : ℝ) • (fun _ ↦ y) i) := by
      change H ![x, -y] = H (Fin.cons x (fun i : Fin 1 ↦ (-1 : ℝ) • (fun _ ↦ y) i))
      apply congrArg H
      funext i
      fin_cases i
      · rfl
      · simp
    _ = (∏ _ : Fin 1, (-1 : ℝ)) • (H.curryLeft x) (fun _ ↦ y) :=
      (H.curryLeft x).map_smul_univ _ _
    _ = -H ![x, y] := by
      rw [show (∏ _ : Fin 1, (-1 : ℝ)) = -1 by simp, neg_one_smul]
      apply congrArg Neg.neg
      change H (Fin.cons x fun _ : Fin 1 ↦ y) = H ![x, y]
      apply congrArg H
      ext i
      fin_cases i <;> simp

theorem bilinear_add_left {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    (x y z : Fin n → ℝ) : H ![x + y, z] = H ![x, z] + H ![y, z] := by
  change H.curryLeft (x + y) ![z] = _
  rw [map_add]
  rfl

theorem bilinear_add_right {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    (x y z : Fin n → ℝ) : H ![x, y + z] = H ![x, y] + H ![x, z] := by
  change (H.curryLeft x) ![y + z] = _
  have hupdate : ![y + z] = Function.update ![y] 0 (y + z) := by
    ext i
    fin_cases i
    simp
  rw [hupdate, (H.curryLeft x).map_update_add]
  have hyself : Function.update ![y] 0 y = ![y] := by
    ext i
    fin_cases i
    simp
  have hzself : Function.update ![y] 0 z = ![z] := by
    ext i
    fin_cases i
    simp
  rw [hyself, hzself]
  rfl

theorem bilinear_add_add {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    (x y : Fin n → ℝ) :
    H ![x + y, x + y] = H ![x, x] + H ![x, y] + H ![y, x] + H ![y, y] := by
  rw [bilinear_add_left H, bilinear_add_right H, bilinear_add_right H]
  ring

theorem bilinear_smul_diagonal {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    (a : ℝ) (x : Fin n → ℝ) : H ![a • x, a • x] = a ^ 2 * H ![x, x] := by
  have hvec : ![a • x, a • x] = fun i ↦ (fun _ : Fin 2 ↦ a) i • ![x, x] i := by
    ext i
    fin_cases i <;> simp
  rw [hvec, H.map_smul_univ]
  simp [pow_two, smul_eq_mul]

/-- A symmetric bilinear form of norm one whose negative diagonal part is at most `1/8`
has a unit vector on which its diagonal is at least `1/4`. -/
theorem exists_unit_diagonal_quarter_of_norm_one {n : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) ℝ)
    (hH : ‖H‖ = 1)
    (hsymm : ∀ x y : Fin n → ℝ, H ![x, y] = H ![y, x])
    {μ : ℝ} (hμ : μ ≤ 1 / 8)
    (hlower : ∀ v : Fin n → ℝ, -(μ * ‖v‖ ^ 2) ≤ H ![v, v]) :
    ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧ 1 / 4 ≤ H ![v, v] := by
  have hthreequarters : (3 / 4 : ℝ) < ‖H‖ := by rw [hH]; norm_num
  rcases exists_unit_pair_of_lt_norm H (by norm_num : (0 : ℝ) ≤ 3 / 4) hthreequarters with
    ⟨x, y, hx, hy, hxyabs⟩
  let y' : Fin n → ℝ := if 0 ≤ H ![x, y] then y else -y
  have hy' : ‖y'‖ = 1 := by
    by_cases hsign : 0 ≤ H ![x, y]
    · simp [y', hsign, hy]
    · simp [y', hsign, hy]
  have hxy : (3 / 4 : ℝ) < H ![x, y'] := by
    by_cases hsign : 0 ≤ H ![x, y]
    · simpa [y', hsign, abs_of_nonneg hsign] using hxyabs
    · have hneg : H ![x, y] < 0 := lt_of_not_ge hsign
      rw [abs_of_neg hneg] at hxyabs
      change (3 / 4 : ℝ) < H ![x, if 0 ≤ H ![x, y] then y else -y]
      rw [if_neg hsign]
      rw [bilinear_neg_right]
      exact hxyabs
  let z := x + y'
  have hzdiag : 1 < H ![z, z] := by
    have hxx := hlower x
    have hyy := hlower y'
    rw [hx, one_pow, mul_one] at hxx
    rw [hy', one_pow, mul_one] at hyy
    change 1 < H ![x + y', x + y']
    rw [bilinear_add_add,
      hsymm y' x]
    nlinarith
  have hznorm : ‖z‖ ≤ 2 := by
    calc
      ‖z‖ = ‖x + y'‖ := rfl
      _ ≤ ‖x‖ + ‖y'‖ := norm_add_le _ _
      _ = 2 := by rw [hx, hy']; norm_num
  have hzne : z ≠ 0 := by
    intro hz
    have hzero : H ![z, z] = 0 := H.map_coord_zero 0 (by simpa using hz)
    rw [hzero] at hzdiag
    norm_num at hzdiag
  have hznormne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
  have hznormpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hznormne)
  let v := ‖z‖⁻¹ • z
  have hvnorm : ‖v‖ = 1 := by simp [v, norm_smul, hznormne]
  refine ⟨v, hvnorm, ?_⟩
  rw [show v = ‖z‖⁻¹ • z by rfl, bilinear_smul_diagonal]
  have hsq : ‖z‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg (‖z‖ - 2)]
  have hsqpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hznormpos
  have hquarter : (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ H ![z, z] := by nlinarith
  have hdiv : (1 / 4 : ℝ) ≤ H ![z, z] / ‖z‖ ^ 2 :=
    (le_div_iff₀ hsqpos).2 hquarter
  have heq : ‖z‖⁻¹ ^ 2 * H ![z, z] = H ![z, z] / ‖z‖ ^ 2 := by
    field_simp
  rw [heq]
  exact hdiv

/-- The explicit value threshold in the value-versus-curvature dichotomy. -/
def curvatureValueThreshold (C : ℝ) : ℝ := (1 / (16 * (C + 1))) ^ 2

/-- At an intrinsically normalized point, either the value has fixed size or the Hessian has a
uniformly positive unit diagonal. The constants are deliberately coarse and dimension-free. -/
theorem value_or_positive_curvature_at_origin {n : ℕ}
    (Φ : (Fin n → ℝ) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    {C : ℝ} (hC : 0 ≤ C) (hΦ0 : 0 ≤ Φ 0)
    (hnormalized :
      max (Real.sqrt (Real.sqrt (Φ 0)))
          (Real.sqrt ‖iteratedFDeriv ℝ 2 Φ 0‖) = 1)
    (hlower : ∀ v : Fin n → ℝ,
      -(C * Real.sqrt (Φ 0) * ‖v‖ ^ 2) ≤ iteratedFDeriv ℝ 2 Φ 0 ![v, v]) :
    curvatureValueThreshold C ≤ Φ 0 ∨
      ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
        1 / 4 ≤ iteratedFDeriv ℝ 2 Φ 0 ![v, v] := by
  let t : ℝ := 1 / (16 * (C + 1))
  have hCp : 0 < C + 1 := by linarith
  have htpos : 0 < t := by dsimp [t]; positivity
  have htden : 16 * (C + 1) * t = 1 := by
    dsimp [t]
    field_simp
  have ht_le : t ≤ 1 / 16 := by
    have hCt0 : 0 ≤ C * t := mul_nonneg hC htpos.le
    nlinarith
  by_cases hvalue : curvatureValueThreshold C ≤ Φ 0
  · exact Or.inl hvalue
  · right
    have hvalue_lt : Φ 0 < t ^ 2 := by
      simpa [curvatureValueThreshold, t] using lt_of_not_ge hvalue
    have hsqrt_sq : Real.sqrt (Φ 0) ^ 2 = Φ 0 := Real.sq_sqrt hΦ0
    have hsqrt_lt : Real.sqrt (Φ 0) < t := by
      nlinarith [Real.sqrt_nonneg (Φ 0), sq_nonneg (Real.sqrt (Φ 0) - t)]
    have hsqrt_lt_one : Real.sqrt (Φ 0) < 1 := by nlinarith
    have hsqrt_sqrt_lt_one : Real.sqrt (Real.sqrt (Φ 0)) < 1 :=
      (Real.sqrt_lt' zero_lt_one).2 (by simpa using hsqrt_lt_one)
    have hessianSqrt : Real.sqrt ‖iteratedFDeriv ℝ 2 Φ 0‖ = 1 := by
      rcases max_choice (Real.sqrt (Real.sqrt (Φ 0)))
          (Real.sqrt ‖iteratedFDeriv ℝ 2 Φ 0‖) with hleft | hright
      · rw [hleft] at hnormalized
        linarith
      · rw [hright] at hnormalized
        exact hnormalized
    have hessianNorm : ‖iteratedFDeriv ℝ 2 Φ 0‖ = 1 := by
      have hsquare := Real.sq_sqrt (norm_nonneg (iteratedFDeriv ℝ 2 Φ 0))
      rw [hessianSqrt] at hsquare
      norm_num at hsquare ⊢
      exact hsquare.symm
    have hCt : C * t ≤ 1 / 16 := by
      have ht0 : 0 ≤ t := htpos.le
      nlinarith [mul_nonneg hC ht0]
    have hmu : C * Real.sqrt (Φ 0) ≤ 1 / 8 := by
      have hmul : C * Real.sqrt (Φ 0) ≤ C * t :=
        mul_le_mul_of_nonneg_left hsqrt_lt.le hC
      nlinarith
    have hsymm : ∀ x y : Fin n → ℝ,
        iteratedFDeriv ℝ 2 Φ 0 ![x, y] = iteratedFDeriv ℝ 2 Φ 0 ![y, x] := by
      intro x y
      have hs : IsSymmSndFDerivAt ℝ Φ 0 :=
        hΦ.contDiffAt.isSymmSndFDerivAt (by norm_num)
      exact hs.iteratedFDeriv_cons
    apply exists_unit_diagonal_quarter_of_norm_one
      (iteratedFDeriv ℝ 2 Φ 0) hessianNorm hsymm hmu
    intro v
    simpa [mul_assoc] using hlower v

/-- Exact Hessian scaling at the origin of an intrinsically rescaled patch. -/
theorem intrinsicRescaledPatch_iteratedFDeriv_two_zero {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0 =
      (R ^ 2)⁻¹ • iteratedFDeriv ℝ 2 u c := by
  let shifted : (Fin n → ℝ) → ℝ := fun w ↦ u (c + w)
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    R • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hshift : ContDiff ℝ 2 shifted := hu.comp (by fun_prop)
  have hcomp :
      iteratedFDeriv ℝ 2 (shifted ∘ L) 0 =
        (iteratedFDeriv ℝ 2 shifted (L 0)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hshift 0 (by norm_num)
  have htranslate : iteratedFDeriv ℝ 2 shifted (L 0) = iteratedFDeriv ℝ 2 u c := by
    simpa [shifted, L] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) 2 c (L 0)
  have hfun : intrinsicRescaledPatch u c R = (R ^ 4)⁻¹ • (shifted ∘ L) := by
    funext x
    simp only [intrinsicRescaledPatch, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hfun]
  have hsmoothAt : ContDiffAt ℝ 2 (shifted ∘ L) 0 := (hshift.comp L.contDiff).contDiffAt
  rw [iteratedFDeriv_const_smul_apply hsmoothAt, hcomp, htranslate]
  ext m
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    smul_apply, ContinuousLinearMap.id_apply]
  rw [(iteratedFDeriv ℝ 2 u c).map_smul_univ]
  simp only [Fin.prod_univ_two, smul_eq_mul]
  field_simp

@[simp] theorem intrinsicRescaledPatch_zero {n : ℕ}
    (u : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ) (R : ℝ) :
    intrinsicRescaledPatch u c R 0 = (R ^ 4)⁻¹ * u c := by
  simp [intrinsicRescaledPatch]

/-- Exact Hessian-norm scaling at the origin of an intrinsic patch. -/
theorem norm_intrinsicRescaledPatch_hessian_zero {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    ‖iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0‖ =
      (R ^ 2)⁻¹ * ‖iteratedFDeriv ℝ 2 u c‖ := by
  rw [intrinsicRescaledPatch_iteratedFDeriv_two_zero hu c hR, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg R))]

/-- Exact fourth-root value scaling at the origin of an intrinsic patch. -/
theorem sqrt_sqrt_intrinsicRescaledPatch_zero {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (c : Fin n → ℝ) {R : ℝ}
    (hR : 0 < R) :
    Real.sqrt (Real.sqrt (intrinsicRescaledPatch u c R 0)) =
      R⁻¹ * Real.sqrt (Real.sqrt (u c)) := by
  rw [intrinsicRescaledPatch_zero]
  rw [Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hR.le 4))]
  rw [Real.sqrt_inv]
  have hsqrtR4 : Real.sqrt (R ^ 4) = R ^ 2 := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg R)]
  rw [hsqrtR4]
  rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg R))]
  rw [Real.sqrt_inv, Real.sqrt_sq hR.le]

/-- Exact square-root Hessian scaling at the origin of an intrinsic patch. -/
theorem sqrt_norm_intrinsicRescaledPatch_hessian_zero {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    Real.sqrt ‖iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0‖ =
      R⁻¹ * Real.sqrt ‖iteratedFDeriv ℝ 2 u c‖ := by
  rw [norm_intrinsicRescaledPatch_hessian_zero hu c hR]
  rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg R)), Real.sqrt_inv,
    Real.sqrt_sq hR.le]

/-- Intrinsic fourth-order rescaling normalizes the scale at the origin to exactly one. -/
theorem intrinsicRescaledPatch_normalized_at_origin {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    {c : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    (hscale : nonnegativeJetScale u c = R) :
    max (Real.sqrt (Real.sqrt (intrinsicRescaledPatch u c R 0)))
        (Real.sqrt ‖iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0‖) = 1 := by
  rw [sqrt_sqrt_intrinsicRescaledPatch_zero c hR,
    sqrt_norm_intrinsicRescaledPatch_hessian_zero hu c hR]
  rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr hR.le)]
  have hscale_ne : nonnegativeJetScale u c ≠ 0 := by rw [hscale]; exact hR.ne'
  rw [← hscale]
  exact inv_mul_cancel₀ hscale_ne

/-- Exact square-root value scaling at the origin of an intrinsic patch. -/
theorem sqrt_intrinsicRescaledPatch_zero {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    Real.sqrt (intrinsicRescaledPatch u c R 0) = (R ^ 2)⁻¹ * Real.sqrt (u c) := by
  rw [intrinsicRescaledPatch_zero]
  rw [Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hR.le 4)), Real.sqrt_inv]
  have hsqrtR4 : Real.sqrt (R ^ 4) = R ^ 2 := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg R)]
  rw [hsqrtR4]

/-- The jet-control Hessian bound in the iterated-Fréchet-derivative representation. -/
theorem NonnegativeJetControl.iteratedFDeriv_two_lower {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {C : ℝ} (hcontrol : NonnegativeJetControl u C)
    (hu : ContDiff ℝ 6 u) (x v : Fin n → ℝ) :
    -(C * Real.sqrt (u x) * ‖v‖ ^ 2) ≤ iteratedFDeriv ℝ 2 u x ![v, v] := by
  have hc : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 u) x :=
    (hu.differentiable_iteratedFDeriv (by norm_num)).differentiableAt
  have hhess : fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v =
      iteratedFDeriv ℝ 2 u x (fun _ ↦ v) := by
    rw [show (fun y ↦ fderiv ℝ u y v) =
        (fun y ↦ iteratedFDeriv ℝ 1 u y (fun _ ↦ v)) by funext y; simp]
    rw [fderiv_continuousMultilinear_apply_const hc (fun _ : Fin 1 ↦ v)]
    rw [iteratedFDeriv_succ_apply_left (n := 1) (f := u) (x := x) (m := fun _ ↦ v)]
    rfl
  calc
    -(C * Real.sqrt (u x) * ‖v‖ ^ 2) ≤
        fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v := hcontrol.hessian_lower x v
    _ = iteratedFDeriv ℝ 2 u x (fun _ ↦ v) := hhess
    _ = iteratedFDeriv ℝ 2 u x ![v, v] := by
      apply congrArg (iteratedFDeriv ℝ 2 u x)
      ext i
      fin_cases i <;> rfl

/-- The Hessian lower bound is invariant under intrinsic fourth-order rescaling. -/
theorem intrinsicRescaledPatch_hessian_lower_at_origin {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C)
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) (v : Fin n → ℝ) :
    -(C * Real.sqrt (intrinsicRescaledPatch u c R 0) * ‖v‖ ^ 2) ≤
      iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0 ![v, v] := by
  rw [sqrt_intrinsicRescaledPatch_zero c hR,
    intrinsicRescaledPatch_iteratedFDeriv_two_zero (hu.contDiff.of_le (by norm_num)) c hR,
    smul_apply, smul_eq_mul]
  have hscaled := mul_le_mul_of_nonneg_left
    (hcontrol.iteratedFDeriv_two_lower hu.contDiff c v)
    (inv_nonneg.mpr (sq_nonneg R))
  convert! hscaled using 1
  all_goals ring

/-- The value-versus-positive-curvature dichotomy specialized to the repository's intrinsic
rescaling at a positive nonnegative-jet scale. -/
theorem intrinsicRescaledPatch_value_or_positive_curvature {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) :
    curvatureValueThreshold C ≤
        intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 ∨
      ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
        1 / 4 ≤ iteratedFDeriv ℝ 2
          (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) 0 ![v, v] := by
  let R := nonnegativeJetScale u c
  have hR' : 0 < R := by simpa [R] using hR
  have hsmooth : ContDiff ℝ 2 (intrinsicRescaledPatch u c R) :=
    (intrinsicRescaledPatch_contDiff hu.contDiff c R).of_le (by norm_num)
  have hnonnegative : 0 ≤ intrinsicRescaledPatch u c R 0 :=
    intrinsicRescaledPatch_nonnegative hu.nonnegative c hR' 0
  have hnormalized :
      max (Real.sqrt (Real.sqrt (intrinsicRescaledPatch u c R 0)))
          (Real.sqrt ‖iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0‖) = 1 :=
    intrinsicRescaledPatch_normalized_at_origin (hu.contDiff.of_le (by norm_num)) hR' rfl
  have hlower : ∀ v : Fin n → ℝ,
      -(C * Real.sqrt (intrinsicRescaledPatch u c R 0) * ‖v‖ ^ 2) ≤
        iteratedFDeriv ℝ 2 (intrinsicRescaledPatch u c R) 0 ![v, v] :=
    intrinsicRescaledPatch_hessian_lower_at_origin hu hcontrol c hR'
  simpa [R] using value_or_positive_curvature_at_origin
    (intrinsicRescaledPatch u c R) hsmooth hcontrol.constant_nonneg hnonnegative
      hnormalized hlower

/-- The intrinsic-patch dichotomy returned in the original coordinates. -/
theorem value_or_positive_curvature_at_intrinsic_scale {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ)
    (hR : 0 < nonnegativeJetScale u c) :
    curvatureValueThreshold C * nonnegativeJetScale u c ^ 4 ≤ u c ∨
      ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
        (1 / 4) * nonnegativeJetScale u c ^ 2 ≤ iteratedFDeriv ℝ 2 u c ![v, v] := by
  let R := nonnegativeJetScale u c
  have hR' : 0 < R := by simpa [R] using hR
  rcases intrinsicRescaledPatch_value_or_positive_curvature hu hcontrol c hR with
    hvalue | ⟨v, hvnorm, hcurvature⟩
  · left
    rw [intrinsicRescaledPatch_zero] at hvalue
    have hmul := mul_le_mul_of_nonneg_left hvalue (pow_nonneg hR'.le 4)
    change curvatureValueThreshold C * R ^ 4 ≤ u c
    calc
      curvatureValueThreshold C * R ^ 4 = R ^ 4 * curvatureValueThreshold C := by ring
      _ ≤ R ^ 4 * ((R ^ 4)⁻¹ * u c) := hmul
      _ = u c := by field_simp
  · right
    refine ⟨v, hvnorm, ?_⟩
    rw [intrinsicRescaledPatch_iteratedFDeriv_two_zero
      (hu.contDiff.of_le (by norm_num)) c hR', smul_apply,
      smul_eq_mul] at hcurvature
    have hmul := mul_le_mul_of_nonneg_left hcurvature (sq_nonneg R)
    change (1 / 4) * R ^ 2 ≤ iteratedFDeriv ℝ 2 u c ![v, v]
    calc
      (1 / 4) * R ^ 2 = R ^ 2 * (1 / 4) := by ring
      _ ≤ R ^ 2 * ((R ^ 2)⁻¹ * iteratedFDeriv ℝ 2 u c ![v, v]) := hmul
      _ = iteratedFDeriv ℝ 2 u c ![v, v] := by field_simp

/-- The original-coordinate dichotomy with the zero intrinsic-scale edge case discharged. -/
theorem value_or_positive_curvature_at_intrinsic_scale_total {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin n → ℝ) :
    curvatureValueThreshold C * nonnegativeJetScale u c ^ 4 ≤ u c ∨
      ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
        (1 / 4) * nonnegativeJetScale u c ^ 2 ≤ iteratedFDeriv ℝ 2 u c ![v, v] := by
  by_cases hR : 0 < nonnegativeJetScale u c
  · exact value_or_positive_curvature_at_intrinsic_scale hu hcontrol c hR
  · have hRzero : nonnegativeJetScale u c = 0 :=
      le_antisymm (not_lt.mp hR) (nonnegativeJetScale_nonneg u c)
    left
    rw [hRzero]
    simpa using hu.nonnegative c
end OptimalConvergenceRates.QuarticConvergence
end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.CoordinateSplit
section
open Set
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.QuarticConvergence

/-!
# Splitting off one Euclidean coordinate

This file packages the elementary identification
`(Fin (n + 1) → ℝ) ≃ ℝ × (Fin n → ℝ)` as a linear isometry.  It also records the
pullback identities needed to put a function into the one-normal-coordinate form used by
`NormalizedLocalSplitInput`.

The function-space norm here is the sup norm. Thus a general unit curvature direction need not be
the image of the first coordinate under a linear isometry. The canonical continuous linear frame
below handles every unit direction and has forward and inverse operator norms at most two.
-/

/-- Split the leading coordinate from a finite real tuple. -/
def finSuccSplitIsometry (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] ℝ × (Fin n → ℝ) where
  toLinearEquiv :=
    (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm
  norm_map' x := by
    change max ‖x 0‖ ‖Fin.tail x‖ = ‖x‖
    apply le_antisymm
    · apply max_le
      · exact norm_le_pi_norm x 0
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
        intro i
        exact norm_le_pi_norm x i.succ
    · apply (pi_norm_le_iff_of_nonneg
        ((norm_nonneg (x 0)).trans (le_max_left _ _))).2
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact le_max_left _ _
      · exact (norm_le_pi_norm (Fin.tail x) j).trans (le_max_right _ _)

/-- Reassemble a finite real tuple from its leading and trailing coordinates. -/
def finSuccJoinIsometry (n : ℕ) :
    (ℝ × (Fin n → ℝ)) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ) :=
  (finSuccSplitIsometry n).symm

/-- The continuous linear equivalence underlying `finSuccSplitIsometry`. -/
abbrev finSuccSplitEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × (Fin n → ℝ) :=
  (finSuccSplitIsometry n).toContinuousLinearEquiv

/-- The continuous linear equivalence underlying `finSuccJoinIsometry`. -/
abbrev finSuccJoinEquiv (n : ℕ) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (finSuccJoinIsometry n).toContinuousLinearEquiv

@[simp]
theorem finSuccSplitIsometry_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    finSuccSplitIsometry n x = (x 0, Fin.tail x) :=
  rfl

@[simp]
theorem finSuccJoinIsometry_apply (n : ℕ) (z : ℝ × (Fin n → ℝ)) :
    finSuccJoinIsometry n z = Fin.cons z.1 z.2 :=
  rfl

@[simp]
theorem finSuccSplit_join (n : ℕ) (z : ℝ × (Fin n → ℝ)) :
    finSuccSplitIsometry n (Fin.cons z.1 z.2) = z := by
  exact (finSuccSplitIsometry n).apply_symm_apply z

@[simp]
theorem finSuccJoin_split (n : ℕ) (x : Fin (n + 1) → ℝ) :
    finSuccJoinIsometry n (x 0, Fin.tail x) = x := by
  exact (finSuccSplitIsometry n).symm_apply_apply x

/-- The first standard coordinate vector. -/
def firstCoordinateDirection (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 0

@[simp]
theorem finSuccJoin_splitNormalDirection (n : ℕ) :
    finSuccJoinIsometry n (splitNormalDirection n) = firstCoordinateDirection n :=
  rfl

@[simp]
theorem norm_splitNormalDirection (n : ℕ) : ‖splitNormalDirection n‖ = 1 := by
  simp [splitNormalDirection, Prod.norm_def]

@[simp]
theorem norm_firstCoordinateDirection (n : ℕ) : ‖firstCoordinateDirection n‖ = 1 := by
  rw [← finSuccJoin_splitNormalDirection]
  simpa using (finSuccJoinIsometry n).norm_map (splitNormalDirection n)

theorem dist_finSuccSplitIsometry (n : ℕ) (x y : Fin (n + 1) → ℝ) :
    dist (finSuccSplitIsometry n x) (finSuccSplitIsometry n y) = dist x y :=
  (finSuccSplitIsometry n).isometry.dist_eq x y

theorem dist_finSuccJoinIsometry (n : ℕ) (x y : ℝ × (Fin n → ℝ)) :
    dist (finSuccJoinIsometry n x) (finSuccJoinIsometry n y) = dist x y :=
  (finSuccJoinIsometry n).isometry.dist_eq x y

theorem finSuccJoin_preimage_closedBall (n : ℕ) (c : Fin (n + 1) → ℝ) (R : ℝ) :
    finSuccJoinIsometry n ⁻¹' Metric.closedBall c R =
      Metric.closedBall (finSuccSplitIsometry n c) R := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_closedBall]
  rw [← dist_finSuccJoinIsometry n z (finSuccSplitIsometry n c)]
  simp

theorem finSuccJoin_contDiff (n m : ℕ) :
    ContDiff ℝ m (finSuccJoinIsometry n) :=
  (finSuccJoinEquiv n).contDiff

theorem finSuccSplit_contDiff (n m : ℕ) :
    ContDiff ℝ m (finSuccSplitIsometry n) :=
  (finSuccSplitEquiv n).contDiff

/-- Pull a function on `Fin (n + 1) → ℝ` back to one normal and `n` tangential coordinates. -/
def coordinateSplitPullback {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  f ∘ finSuccJoinIsometry n

theorem coordinateSplitPullback_contDiff_iff {n m : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ) :
    ContDiff ℝ m (coordinateSplitPullback f) ↔ ContDiff ℝ m f := by
  exact (finSuccJoinEquiv n).contDiff_comp_iff

theorem coordinateSplitPullback_iteratedFDeriv {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    iteratedFDeriv ℝ j (coordinateSplitPullback f) z =
      (iteratedFDeriv ℝ j f (finSuccJoinIsometry n z)).compContinuousLinearMap
        (fun _ ↦ (finSuccJoinEquiv n).toContinuousLinearMap) := by
  exact (finSuccJoinEquiv n).toContinuousLinearMap.iteratedFDeriv_comp_right hf z
    (by exact_mod_cast hj)

theorem norm_coordinateSplitPullback_iteratedFDeriv {n j : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ j (coordinateSplitPullback f) z‖ =
      ‖iteratedFDeriv ℝ j f (finSuccJoinIsometry n z)‖ := by
  exact (finSuccJoinIsometry n).norm_iteratedFDeriv_comp_right f z j

/-- A coordinate frame obtained by first joining the normal/tangential coordinates and then
applying a chosen linear isometry of the ambient Euclidean space. -/
def rotatedCoordinateJoin {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    (ℝ × (Fin n → ℝ)) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ) :=
  (finSuccJoinIsometry n).trans Q

/-- The ambient unit vector represented by the normal coordinate of a rotated frame. -/
def rotatedCoordinateDirection {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    Fin (n + 1) → ℝ :=
  Q (firstCoordinateDirection n)

@[simp]
theorem rotatedCoordinateJoin_splitNormalDirection {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    rotatedCoordinateJoin Q (splitNormalDirection n) = rotatedCoordinateDirection Q := by
  rfl

@[simp]
theorem norm_rotatedCoordinateDirection {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    ‖rotatedCoordinateDirection Q‖ = 1 := by
  rw [rotatedCoordinateDirection, Q.norm_map, norm_firstCoordinateDirection]

/-- Pull a function back through a chosen rotated normal/tangential coordinate frame. -/
def rotatedCoordinatePullback {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  f ∘ rotatedCoordinateJoin Q

theorem rotatedCoordinatePullback_contDiff_iff {n m : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    ContDiff ℝ m (rotatedCoordinatePullback f Q) ↔ ContDiff ℝ m f := by
  exact (rotatedCoordinateJoin Q).toContinuousLinearEquiv.contDiff_comp_iff

theorem rotatedCoordinatePullback_iteratedFDeriv {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    iteratedFDeriv ℝ j (rotatedCoordinatePullback f Q) z =
      (iteratedFDeriv ℝ j f (rotatedCoordinateJoin Q z)).compContinuousLinearMap
        (fun _ ↦ (rotatedCoordinateJoin Q).toContinuousLinearEquiv.toContinuousLinearMap) := by
  exact (rotatedCoordinateJoin Q).toContinuousLinearEquiv.toContinuousLinearMap
    |>.iteratedFDeriv_comp_right hf z (by exact_mod_cast hj)

theorem norm_rotatedCoordinatePullback_iteratedFDeriv {n j : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ j (rotatedCoordinatePullback f Q) z‖ =
      ‖iteratedFDeriv ℝ j f (rotatedCoordinateJoin Q z)‖ := by
  exact (rotatedCoordinateJoin Q).norm_iteratedFDeriv_comp_right f z j

theorem rotatedCoordinatePullback_iteratedFDeriv_two_normal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) :
    iteratedFDeriv ℝ 2 (rotatedCoordinatePullback f Q) z
        ![splitNormalDirection n, splitNormalDirection n] =
      iteratedFDeriv ℝ 2 f (rotatedCoordinateJoin Q z)
        ![rotatedCoordinateDirection Q, rotatedCoordinateDirection Q] := by
  rw [rotatedCoordinatePullback_iteratedFDeriv hf Q z (by norm_num)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (rotatedCoordinateJoin Q z))
  funext i
  fin_cases i <;> simp

theorem rotatedCoordinatePullback_normal_fderiv {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (rotatedCoordinatePullback f Q) z (splitNormalDirection n) =
      fderiv ℝ f (rotatedCoordinateJoin Q z) (rotatedCoordinateDirection Q) := by
  have hcomp := rotatedCoordinatePullback_iteratedFDeriv hf Q z (j := 1) (by norm_num)
  have happ := congrArg
    (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × (Fin n → ℝ)) ℝ ↦
      A (fun _ ↦ splitNormalDirection n)) hcomp
  simpa [iteratedFDeriv_one_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using happ

/-- The nested directional derivative used by `NormalizedLocalSplitInput.normal_curvature` is the
diagonal evaluation of the second iterated Fréchet derivative. -/
theorem fderiv_directionalFDeriv_eq_iteratedFDeriv_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hfirst : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hf.differentiable_iteratedFDeriv (by norm_num)).differentiableAt
  rw [show (fun y ↦ fderiv ℝ f y v) =
      (fun y ↦ iteratedFDeriv ℝ 1 f y (fun _ ↦ v)) by
        funext y
        simp [iteratedFDeriv_one_apply]]
  rw [fderiv_continuousMultilinear_apply_const hfirst (fun _ : Fin 1 ↦ v)]
  calc
    ((fderiv ℝ (iteratedFDeriv ℝ 1 f) x).flipMultilinear (fun _ ↦ v)) v =
        iteratedFDeriv ℝ 2 f x (fun _ ↦ v) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    _ = iteratedFDeriv ℝ 2 f x ![v, v] := by
      apply congrArg (iteratedFDeriv ℝ 2 f x)
      ext i
      fin_cases i <;> rfl

/-- Curvature in the normal coordinate of a rotated frame is exactly curvature of the original
function along the ambient direction represented by that frame. -/
theorem rotatedCoordinatePullback_normal_curvature {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ
        (fun w ↦ fderiv ℝ (rotatedCoordinatePullback f Q) w (splitNormalDirection n))
        z (splitNormalDirection n) =
      iteratedFDeriv ℝ 2 f (rotatedCoordinateJoin Q z)
        ![rotatedCoordinateDirection Q, rotatedCoordinateDirection Q] := by
  rw [fderiv_directionalFDeriv_eq_iteratedFDeriv_two
    ((rotatedCoordinatePullback_contDiff_iff f Q).2 hf) z (splitNormalDirection n)]
  exact rotatedCoordinatePullback_iteratedFDeriv_two_normal hf Q z

@[simp]
theorem rotatedCoordinateJoin_zero {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    rotatedCoordinateJoin Q 0 = 0 :=
  map_zero _

/-- Origin form of `rotatedCoordinatePullback_normal_curvature`, matching the output of the
intrinsic-patch curvature dichotomy. -/
theorem rotatedCoordinatePullback_normal_curvature_zero {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (Q : (Fin (n + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n + 1) → ℝ)) :
    fderiv ℝ
        (fun w ↦ fderiv ℝ (rotatedCoordinatePullback f Q) w (splitNormalDirection n))
        0 (splitNormalDirection n) =
      iteratedFDeriv ℝ 2 f 0
        ![rotatedCoordinateDirection Q, rotatedCoordinateDirection Q] := by
  simpa using rotatedCoordinatePullback_normal_curvature hf Q 0

/-- A general continuous linear coordinate frame. Unlike `rotatedCoordinateJoin`, this permits
Euclidean rotations transported to the repository's sup-norm coordinate model. -/
def continuousFrameCoordinateJoin {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (finSuccJoinEquiv n).trans Q

/-- The ambient vector represented by the normal coordinate of a continuous linear frame. -/
def continuousFrameCoordinateDirection {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    Fin (n + 1) → ℝ :=
  Q (firstCoordinateDirection n)

@[simp]
theorem continuousFrameCoordinateJoin_splitNormalDirection {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    continuousFrameCoordinateJoin Q (splitNormalDirection n) =
      continuousFrameCoordinateDirection Q := by
  rfl

@[simp]
theorem continuousFrameCoordinateJoin_zero {n : ℕ}
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    continuousFrameCoordinateJoin Q 0 = 0 :=
  map_zero _

/-- Pullback through an arbitrary continuous linear normal/tangential frame. -/
def continuousFrameCoordinatePullback {n : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  f ∘ continuousFrameCoordinateJoin Q

theorem continuousFrameCoordinatePullback_contDiff_iff {n m : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    ContDiff ℝ m (continuousFrameCoordinatePullback f Q) ↔ ContDiff ℝ m f := by
  exact (continuousFrameCoordinateJoin Q).contDiff_comp_iff

theorem continuousFrameCoordinatePullback_iteratedFDeriv {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    iteratedFDeriv ℝ j (continuousFrameCoordinatePullback f Q) z =
      (iteratedFDeriv ℝ j f (continuousFrameCoordinateJoin Q z)).compContinuousLinearMap
        (fun _ ↦ (continuousFrameCoordinateJoin Q).toContinuousLinearMap) := by
  exact (continuousFrameCoordinateJoin Q).toContinuousLinearMap.iteratedFDeriv_comp_right hf z
    (by exact_mod_cast hj)

/-- A general continuous frame changes a `j`-jet by at most the `j`-th power of its operator
norm. This is the quantitative replacement for isometric invariance when a genuine Euclidean
rotation is viewed in the repository's sup-norm coordinates. -/
theorem norm_continuousFrameCoordinatePullback_iteratedFDeriv_le {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (continuousFrameCoordinatePullback f Q) z‖ ≤
      ‖iteratedFDeriv ℝ j f (continuousFrameCoordinateJoin Q z)‖ *
        ‖(continuousFrameCoordinateJoin Q).toContinuousLinearMap‖ ^ j := by
  rw [continuousFrameCoordinatePullback_iteratedFDeriv hf Q z hj]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f (continuousFrameCoordinateJoin Q z))
    (fun _ : Fin j ↦ (continuousFrameCoordinateJoin Q).toContinuousLinearMap)

theorem continuousFrameCoordinatePullback_iteratedFDeriv_two_normal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) :
    iteratedFDeriv ℝ 2 (continuousFrameCoordinatePullback f Q) z
        ![splitNormalDirection n, splitNormalDirection n] =
      iteratedFDeriv ℝ 2 f (continuousFrameCoordinateJoin Q z)
        ![continuousFrameCoordinateDirection Q, continuousFrameCoordinateDirection Q] := by
  rw [continuousFrameCoordinatePullback_iteratedFDeriv hf Q z (by norm_num)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (continuousFrameCoordinateJoin Q z))
  ext i
  fin_cases i <;> simp

/-- UniformSplit's nested normal curvature after pullback through an arbitrary continuous frame. -/
theorem continuousFrameCoordinatePullback_normal_curvature {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (Q : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ
        (fun w ↦ fderiv ℝ (continuousFrameCoordinatePullback f Q) w
          (splitNormalDirection n)) z (splitNormalDirection n) =
      iteratedFDeriv ℝ 2 f (continuousFrameCoordinateJoin Q z)
        ![continuousFrameCoordinateDirection Q, continuousFrameCoordinateDirection Q] := by
  rw [fderiv_directionalFDeriv_eq_iteratedFDeriv_two
    ((continuousFrameCoordinatePullback_contDiff_iff f Q).2 hf) z (splitNormalDirection n)]
  exact continuousFrameCoordinatePullback_iteratedFDeriv_two_normal hf Q z

/-- A triangular change of variables on normal/tangential product coordinates. It sends
`(1, 0)` to `(a, b)` and is invertible exactly when `a` is nonzero. -/
def normalTangentialTriangularEquiv {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun z := (a * z.1, z.2 + z.1 • b)
  invFun z := (a⁻¹ * z.1, z.2 - (a⁻¹ * z.1) • b)
  left_inv z := by
    ext <;> simp [ha]
  right_inv z := by
    ext <;> simp [ha]
  map_add' x y := by
    ext <;> simp [add_smul] <;> ring
  map_smul' c x := by
    ext <;> simp [smul_add, smul_smul] ; ring

/-- The triangular change of variables as a continuous linear equivalence. -/
abbrev normalTangentialTriangularContinuousEquiv {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] ℝ × (Fin n → ℝ) :=
  (normalTangentialTriangularEquiv a ha b).toContinuousLinearEquiv

@[simp]
theorem normalTangentialTriangularEquiv_splitNormalDirection {n : ℕ}
    (a : ℝ) (ha : a ≠ 0) (b : Fin n → ℝ) :
    normalTangentialTriangularEquiv a ha b (splitNormalDirection n) = (a, b) := by
  simp [normalTangentialTriangularEquiv, splitNormalDirection]

/-- If the leading coordinate of `v` is nonzero, this explicit frame has `v` as its normal
direction. -/
def leadingCoordinateFrame {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (normalTangentialTriangularContinuousEquiv (v 0) hv (Fin.tail v)).trans
    (finSuccJoinEquiv n)

@[simp]
theorem leadingCoordinateFrame_splitNormalDirection {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) :
    leadingCoordinateFrame v hv (splitNormalDirection n) = v := by
  simp [leadingCoordinateFrame]

/-- Swap the leading coordinate with a prescribed pivot. -/
def coordinateSwapEquiv {n : ℕ} (p : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Equiv.swap 0 p)

@[simp]
theorem coordinateSwapEquiv_symm_apply_zero {n : ℕ} (p : Fin (n + 1))
    (v : Fin (n + 1) → ℝ) :
    (coordinateSwapEquiv p).symm v 0 = v p := by
  change v (Equiv.swap 0 p 0) = v p
  simp

/-- An explicit continuous linear frame whose normal direction is `v`, using any nonzero
coordinate of `v` as a pivot. -/
noncomputable def pivotCoordinateFrame {n : ℕ} (v : Fin (n + 1) → ℝ)
    (p : Fin (n + 1)) (hp : v p ≠ 0) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) := by
  let P := coordinateSwapEquiv p
  let w := P.symm v
  have hw : w 0 ≠ 0 := by
    simpa [w, P] using hp
  exact (leadingCoordinateFrame w hw).trans P

@[simp]
theorem pivotCoordinateFrame_splitNormalDirection {n : ℕ}
    (v : Fin (n + 1) → ℝ) (p : Fin (n + 1)) (hp : v p ≠ 0) :
    pivotCoordinateFrame v p hp (splitNormalDirection n) = v := by
  rw [pivotCoordinateFrame]
  simp

/-- Every nonzero ambient direction is the normal direction of a continuous linear frame. -/
theorem exists_coordinateFrame_of_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : v ≠ 0) :
    ∃ T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ),
      T (splitNormalDirection n) = v := by
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact ⟨pivotCoordinateFrame v p hp, pivotCoordinateFrame_splitNormalDirection v p hp⟩

/-- In particular, every unit direction returned by the curvature dichotomy admits such a
normal/tangential coordinate frame. -/
theorem exists_coordinateFrame_of_norm_eq_one {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : ‖v‖ = 1) :
    ∃ T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ),
      T (splitNormalDirection n) = v := by
  apply exists_coordinateFrame_of_ne_zero
  intro hvzero
  rw [hvzero, norm_zero] at hv
  norm_num at hv

/-- The sup norm of a nonempty finite tuple is attained by one coordinate. -/
theorem exists_coordinate_norm_eq_norm {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∃ p : Fin (n + 1), ‖v p‖ = ‖v‖ := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i ↦ ‖v i‖₊)
  refine ⟨p, ?_⟩
  have hnn : ‖v‖₊ = ‖v p‖₊ := (Pi.nnnorm_def v).trans hp
  simpa using congrArg ((↑) : NNReal → ℝ) hnn.symm

/-- A coordinate at which the sup norm of a finite tuple is attained. -/
noncomputable def maxNormCoordinate {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  Classical.choose (exists_coordinate_norm_eq_norm v)

@[simp]
theorem norm_apply_maxNormCoordinate {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ‖v (maxNormCoordinate v)‖ = ‖v‖ :=
  Classical.choose_spec (exists_coordinate_norm_eq_norm v)

/-- The maximum-norm pivot of a unit direction is nonzero. -/
theorem apply_maxNormCoordinate_ne_zero_of_norm_eq_one {n : ℕ}
    {v : Fin (n + 1) → ℝ} (hv : ‖v‖ = 1) :
    v (maxNormCoordinate v) ≠ 0 := by
  intro hzero
  have := norm_apply_maxNormCoordinate v
  rw [hzero, norm_zero, hv] at this
  norm_num at this

/-- The canonical well-pivoted continuous frame attached to a sup-norm unit direction. -/
noncomputable def unitDirectionCoordinateFrame {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ‖v‖ = 1) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  pivotCoordinateFrame v (maxNormCoordinate v)
    (apply_maxNormCoordinate_ne_zero_of_norm_eq_one hv)

@[simp]
theorem unitDirectionCoordinateFrame_splitNormalDirection {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    unitDirectionCoordinateFrame v hv (splitNormalDirection n) = v := by
  exact pivotCoordinateFrame_splitNormalDirection v (maxNormCoordinate v)
    (apply_maxNormCoordinate_ne_zero_of_norm_eq_one hv)

@[simp]
theorem coordinateSwapEquiv_apply_swap {n : ℕ} (p : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    coordinateSwapEquiv p x (Equiv.swap 0 p i) = x i := by
  change (Equiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) (Equiv.swap 0 p)) x
    (Equiv.swap 0 p i) = x i
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + 1) ↦ ℝ) (Equiv.swap 0 p) x i

@[simp]
theorem norm_coordinateSwapEquiv {n : ℕ} (p : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    ‖coordinateSwapEquiv p x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro i
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 p
    let j := e.symm i
    have hij : e j = i := e.apply_symm_apply i
    rw [← hij]
    exact (by simpa [e] using norm_le_pi_norm x j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (coordinateSwapEquiv p x))).2
    intro i
    have hi := norm_le_pi_norm (coordinateSwapEquiv p x) (Equiv.swap 0 p i)
    simpa using hi

theorem norm_finTail_le {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ‖Fin.tail x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  exact norm_le_pi_norm x i.succ

/-- With unit leading coefficient and a unit-bounded tangential component, the triangular frame
has forward Lipschitz constant two in the repository's product sup norm. -/
theorem norm_normalTangentialTriangularEquiv_le_two_mul {n : ℕ}
    {a : ℝ} (ha : a ≠ 0) (hanorm : ‖a‖ = 1) {b : Fin n → ℝ} (hb : ‖b‖ ≤ 1)
    (z : ℝ × (Fin n → ℝ)) :
    ‖normalTangentialTriangularEquiv a ha b z‖ ≤ 2 * ‖z‖ := by
  rw [Prod.norm_def]
  apply max_le
  · change ‖a * z.1‖ ≤ 2 * ‖z‖
    rw [norm_mul, hanorm, one_mul]
    nlinarith [norm_fst_le z, norm_nonneg z]
  · change ‖z.2 + z.1 • b‖ ≤ 2 * ‖z‖
    calc
      ‖z.2 + z.1 • b‖ ≤ ‖z.2‖ + ‖z.1 • b‖ := norm_add_le _ _
      _ = ‖z.2‖ + ‖z.1‖ * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z‖ + ‖z‖ * 1 := by
        gcongr
        · exact norm_snd_le z
        · exact norm_fst_le z
      _ = 2 * ‖z‖ := by ring

/-- Operator-norm form of `norm_normalTangentialTriangularEquiv_le_two_mul`. -/
theorem norm_normalTangentialTriangularContinuousEquiv_le_two {n : ℕ}
    {a : ℝ} (ha : a ≠ 0) (hanorm : ‖a‖ = 1) {b : Fin n → ℝ} (hb : ‖b‖ ≤ 1) :
    ‖(normalTangentialTriangularContinuousEquiv a ha b).toContinuousLinearMap‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  exact norm_normalTangentialTriangularEquiv_le_two_mul ha hanorm hb z

@[simp]
theorem norm_coordinateSwapEquiv_symm {n : ℕ} (p : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    ‖(coordinateSwapEquiv p).symm x‖ = ‖x‖ := by
  have h := norm_coordinateSwapEquiv p ((coordinateSwapEquiv p).symm x)
  simpa using h.symm

@[simp]
theorem norm_finSuccJoinEquiv (n : ℕ) (z : ℝ × (Fin n → ℝ)) :
    ‖finSuccJoinEquiv n z‖ = ‖z‖ := by
  exact (finSuccJoinIsometry n).norm_map z

theorem norm_leadingCoordinateFrame_apply_le_two_mul {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) (hvzero : ‖v 0‖ = 1)
    (hvtail : ‖Fin.tail v‖ ≤ 1) (z : ℝ × (Fin n → ℝ)) :
    ‖leadingCoordinateFrame v hv z‖ ≤ 2 * ‖z‖ := by
  change ‖finSuccJoinEquiv n
      (normalTangentialTriangularContinuousEquiv (v 0) hv (Fin.tail v) z)‖ ≤ _
  rw [norm_finSuccJoinEquiv]
  exact norm_normalTangentialTriangularEquiv_le_two_mul hv hvzero hvtail z

/-- A pivot frame based at a norm-one coordinate has forward operator norm at most two. -/
theorem norm_pivotCoordinateFrame_apply_le_two_mul {n : ℕ}
    (v : Fin (n + 1) → ℝ) (p : Fin (n + 1)) (hp : v p ≠ 0)
    (hv : ‖v‖ = 1) (hpNorm : ‖v p‖ = 1) (z : ℝ × (Fin n → ℝ)) :
    ‖pivotCoordinateFrame v p hp z‖ ≤ 2 * ‖z‖ := by
  let P := coordinateSwapEquiv p
  let w := P.symm v
  have hw : w 0 ≠ 0 := by
    simpa [w, P] using hp
  have hwzero : ‖w 0‖ = 1 := by
    simpa [w, P] using hpNorm
  have hwtail : ‖Fin.tail w‖ ≤ 1 := by
    calc
      ‖Fin.tail w‖ ≤ ‖w‖ := norm_finTail_le w
      _ = ‖v‖ := by simp [w, P]
      _ = 1 := hv
  rw [pivotCoordinateFrame]
  change ‖P (leadingCoordinateFrame w hw z)‖ ≤ _
  rw [show ‖P (leadingCoordinateFrame w hw z)‖ =
      ‖leadingCoordinateFrame w hw z‖ by simp [P]]
  exact norm_leadingCoordinateFrame_apply_le_two_mul w hw hwzero hwtail z

/-- The canonical frame of a sup-norm unit direction has forward Lipschitz constant two. -/
theorem norm_unitDirectionCoordinateFrame_apply_le_two_mul {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) (z : ℝ × (Fin n → ℝ)) :
    ‖unitDirectionCoordinateFrame v hv z‖ ≤ 2 * ‖z‖ := by
  apply norm_pivotCoordinateFrame_apply_le_two_mul v (maxNormCoordinate v)
    (apply_maxNormCoordinate_ne_zero_of_norm_eq_one hv) hv
  simpa using (norm_apply_maxNormCoordinate v).trans hv

theorem norm_unitDirectionCoordinateFrame_le_two {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    ‖(unitDirectionCoordinateFrame v hv).toContinuousLinearMap‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact norm_unitDirectionCoordinateFrame_apply_le_two_mul v hv

/-- The inverse triangular frame has the same Lipschitz constant two under the unit hypotheses. -/
theorem norm_normalTangentialTriangularEquiv_symm_le_two_mul {n : ℕ}
    {a : ℝ} (ha : a ≠ 0) (hanorm : ‖a‖ = 1) {b : Fin n → ℝ} (hb : ‖b‖ ≤ 1)
    (z : ℝ × (Fin n → ℝ)) :
    ‖(normalTangentialTriangularEquiv a ha b).symm z‖ ≤ 2 * ‖z‖ := by
  rw [Prod.norm_def]
  apply max_le
  · change ‖a⁻¹ * z.1‖ ≤ 2 * ‖z‖
    rw [norm_mul, norm_inv, hanorm, inv_one, one_mul]
    nlinarith [norm_fst_le z, norm_nonneg z]
  · change ‖z.2 - (a⁻¹ * z.1) • b‖ ≤ 2 * ‖z‖
    calc
      ‖z.2 - (a⁻¹ * z.1) • b‖ ≤ ‖z.2‖ + ‖(a⁻¹ * z.1) • b‖ := norm_sub_le _ _
      _ = ‖z.2‖ + ‖a⁻¹ * z.1‖ * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖z.2‖ + ‖z.1‖ * ‖b‖ := by
        rw [norm_mul, norm_inv, hanorm, inv_one, one_mul]
      _ ≤ ‖z‖ + ‖z‖ * 1 := by
        gcongr
        · exact norm_snd_le z
        · exact norm_fst_le z
      _ = 2 * ‖z‖ := by ring

@[simp]
theorem norm_finSuccSplitEquiv (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ‖finSuccSplitEquiv n x‖ = ‖x‖ := by
  exact (finSuccSplitIsometry n).norm_map x

theorem norm_leadingCoordinateFrame_symm_apply_le_two_mul {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) (hvzero : ‖v 0‖ = 1)
    (hvtail : ‖Fin.tail v‖ ≤ 1) (x : Fin (n + 1) → ℝ) :
    ‖(leadingCoordinateFrame v hv).symm x‖ ≤ 2 * ‖x‖ := by
  change ‖(normalTangentialTriangularContinuousEquiv (v 0) hv (Fin.tail v)).symm
      (finSuccSplitEquiv n x)‖ ≤ _
  calc
    ‖(normalTangentialTriangularContinuousEquiv (v 0) hv (Fin.tail v)).symm
        (finSuccSplitEquiv n x)‖ ≤ 2 * ‖finSuccSplitEquiv n x‖ :=
      norm_normalTangentialTriangularEquiv_symm_le_two_mul hv hvzero hvtail _
    _ = 2 * ‖x‖ := by rw [norm_finSuccSplitEquiv]

theorem norm_pivotCoordinateFrame_symm_apply_le_two_mul {n : ℕ}
    (v : Fin (n + 1) → ℝ) (p : Fin (n + 1)) (hp : v p ≠ 0)
    (hv : ‖v‖ = 1) (hpNorm : ‖v p‖ = 1) (x : Fin (n + 1) → ℝ) :
    ‖(pivotCoordinateFrame v p hp).symm x‖ ≤ 2 * ‖x‖ := by
  let P := coordinateSwapEquiv p
  let w := P.symm v
  have hw : w 0 ≠ 0 := by
    simpa [w, P] using hp
  have hwzero : ‖w 0‖ = 1 := by
    simpa [w, P] using hpNorm
  have hwtail : ‖Fin.tail w‖ ≤ 1 := by
    calc
      ‖Fin.tail w‖ ≤ ‖w‖ := norm_finTail_le w
      _ = ‖v‖ := by simp [w, P]
      _ = 1 := hv
  rw [pivotCoordinateFrame]
  change ‖(leadingCoordinateFrame w hw).symm (P.symm x)‖ ≤ _
  calc
    ‖(leadingCoordinateFrame w hw).symm (P.symm x)‖ ≤ 2 * ‖P.symm x‖ :=
      norm_leadingCoordinateFrame_symm_apply_le_two_mul w hw hwzero hwtail _
    _ = 2 * ‖x‖ := by simp [P]

theorem norm_unitDirectionCoordinateFrame_symm_apply_le_two_mul {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) (x : Fin (n + 1) → ℝ) :
    ‖(unitDirectionCoordinateFrame v hv).symm x‖ ≤ 2 * ‖x‖ := by
  apply norm_pivotCoordinateFrame_symm_apply_le_two_mul v (maxNormCoordinate v)
    (apply_maxNormCoordinate_ne_zero_of_norm_eq_one hv) hv
  simpa using (norm_apply_maxNormCoordinate v).trans hv

theorem norm_unitDirectionCoordinateFrame_symm_le_two {n : ℕ}
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    ‖(unitDirectionCoordinateFrame v hv).symm.toContinuousLinearMap‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact norm_unitDirectionCoordinateFrame_symm_apply_le_two_mul v hv

/-- Pullback through a supplied normal/tangential continuous linear frame. -/
def coordinateFramePullback {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  f ∘ T

theorem coordinateFramePullback_contDiff_iff {n m : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    ContDiff ℝ m (coordinateFramePullback f T) ↔ ContDiff ℝ m f := by
  exact T.contDiff_comp_iff

theorem coordinateFramePullback_iteratedFDeriv {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    iteratedFDeriv ℝ j (coordinateFramePullback f T) z =
      (iteratedFDeriv ℝ j f (T z)).compContinuousLinearMap
        (fun _ ↦ T.toContinuousLinearMap) := by
  exact T.toContinuousLinearMap.iteratedFDeriv_comp_right hf z (by exact_mod_cast hj)

theorem norm_coordinateFramePullback_iteratedFDeriv_le {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (coordinateFramePullback f T) z‖ ≤
      ‖iteratedFDeriv ℝ j f (T z)‖ * ‖T.toContinuousLinearMap‖ ^ j := by
  rw [coordinateFramePullback_iteratedFDeriv hf T z hj]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f (T z)) (fun _ : Fin j ↦ T.toContinuousLinearMap)

/-- Exact second directional derivative after pullback through a frame with prescribed normal. -/
theorem coordinateFramePullback_iteratedFDeriv_two_normal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (v : Fin (n + 1) → ℝ) (hT : T (splitNormalDirection n) = v)
    (z : ℝ × (Fin n → ℝ)) :
    iteratedFDeriv ℝ 2 (coordinateFramePullback f T) z
        ![splitNormalDirection n, splitNormalDirection n] =
      iteratedFDeriv ℝ 2 f (T z) ![v, v] := by
  rw [coordinateFramePullback_iteratedFDeriv hf T z (by norm_num)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (T z))
  ext i
  fin_cases i <;> simp [hT]

/-- Exact nested normal curvature in the form required by `NormalizedLocalSplitInput`. -/
theorem coordinateFramePullback_normal_curvature {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (T : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (v : Fin (n + 1) → ℝ) (hT : T (splitNormalDirection n) = v)
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (coordinateFramePullback f T) w
        (splitNormalDirection n)) z (splitNormalDirection n) =
      iteratedFDeriv ℝ 2 f (T z) ![v, v] := by
  rw [fderiv_directionalFDeriv_eq_iteratedFDeriv_two
    ((coordinateFramePullback_contDiff_iff f T).2 hf) z (splitNormalDirection n)]
  exact coordinateFramePullback_iteratedFDeriv_two_normal hf T v hT z

/-- Pullback through the canonical uniformly conditioned frame attached to a unit direction. -/
def unitDirectionCoordinatePullback {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  coordinateFramePullback f (unitDirectionCoordinateFrame v hv)

theorem unitDirectionCoordinatePullback_contDiff_iff {n m : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ) (v : Fin (n + 1) → ℝ)
    (hv : ‖v‖ = 1) :
    ContDiff ℝ m (unitDirectionCoordinatePullback f v hv) ↔ ContDiff ℝ m f :=
  coordinateFramePullback_contDiff_iff f (unitDirectionCoordinateFrame v hv)

theorem norm_unitDirectionCoordinatePullback_iteratedFDeriv_le {n m j : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (z : ℝ × (Fin n → ℝ)) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (unitDirectionCoordinatePullback f v hv) z‖ ≤
      ‖iteratedFDeriv ℝ j f (unitDirectionCoordinateFrame v hv z)‖ * 2 ^ j := by
  calc
    ‖iteratedFDeriv ℝ j (unitDirectionCoordinatePullback f v hv) z‖ ≤
        ‖iteratedFDeriv ℝ j f (unitDirectionCoordinateFrame v hv z)‖ *
          ‖(unitDirectionCoordinateFrame v hv).toContinuousLinearMap‖ ^ j :=
      norm_coordinateFramePullback_iteratedFDeriv_le hf _ z hj
    _ ≤ ‖iteratedFDeriv ℝ j f (unitDirectionCoordinateFrame v hv z)‖ * 2 ^ j := by
      gcongr
      exact norm_unitDirectionCoordinateFrame_le_two v hv

theorem unitDirectionCoordinatePullback_normal_curvature {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (z : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (unitDirectionCoordinatePullback f v hv) w
        (splitNormalDirection n)) z (splitNormalDirection n) =
      iteratedFDeriv ℝ 2 f (unitDirectionCoordinateFrame v hv z) ![v, v] := by
  exact coordinateFramePullback_normal_curvature hf (unitDirectionCoordinateFrame v hv) v
    (unitDirectionCoordinateFrame_splitNormalDirection v hv) z

theorem unitDirectionCoordinatePullback_normal_curvature_zero {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    fderiv ℝ (fun w ↦ fderiv ℝ (unitDirectionCoordinatePullback f v hv) w
        (splitNormalDirection n)) 0 (splitNormalDirection n) =
      iteratedFDeriv ℝ 2 f 0 ![v, v] := by
  simpa using unitDirectionCoordinatePullback_normal_curvature hf v hv 0

/-- A positive-curvature witness from the intrinsic dichotomy becomes the precise origin
curvature bound required by the one-normal-coordinate split. -/
theorem unitDirectionCoordinatePullback_normal_curvature_zero_ge_quarter {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hcurv : (1 / 4 : ℝ) ≤ iteratedFDeriv ℝ 2 f 0 ![v, v]) :
    (1 / 4 : ℝ) ≤
      fderiv ℝ (fun w ↦ fderiv ℝ (unitDirectionCoordinatePullback f v hv) w
        (splitNormalDirection n)) 0 (splitNormalDirection n) := by
  rwa [unitDirectionCoordinatePullback_normal_curvature_zero hf v hv]

/-- The intrinsically rescaled parent patch in the canonical coordinates of a unit curvature
direction. -/
def intrinsicUnitDirectionCoordinatePullback {n : ℕ}
    (u : (Fin (n + 1) → ℝ) → ℝ) (c v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    (ℝ × (Fin n → ℝ)) → ℝ :=
  unitDirectionCoordinatePullback
    (intrinsicRescaledPatch u c (nonnegativeJetScale u c)) v hv

theorem intrinsicUnitDirectionCoordinatePullback_contDiff_six {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 6 u)
    (c v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1) :
    ContDiff ℝ 6 (intrinsicUnitDirectionCoordinatePullback u c v hv) := by
  exact (unitDirectionCoordinatePullback_contDiff_iff _ v hv).2
    (intrinsicRescaledPatch_contDiff hu c (nonnegativeJetScale u c))

theorem intrinsicUnitDirectionCoordinatePullback_nonnegative {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x, 0 ≤ u x)
    (c v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1)
    (hR : 0 < nonnegativeJetScale u c) :
    ∀ z, 0 ≤ intrinsicUnitDirectionCoordinatePullback u c v hv z := by
  intro z
  exact intrinsicRescaledPatch_nonnegative hu c hR (unitDirectionCoordinateFrame v hv z)

/-- On the half unit ball, the canonical direction frame preserves the intrinsic uniform jet
bound with only the explicit factor `2 ^ j`. -/
theorem intrinsicUnitDirectionCoordinatePullback_uniform_deriv_on_halfBall {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c v : Fin (n + 1) → ℝ)
    (hv : ‖v‖ = 1) (hR : 0 < nonnegativeJetScale u c)
    (z : ℝ × (Fin n → ℝ)) (hz : ‖z‖ ≤ 1 / 2) :
    ∀ j, j ≤ 6 →
      ‖iteratedFDeriv ℝ j (intrinsicUnitDirectionCoordinatePullback u c v hv) z‖ ≤
        (4 * (C + 1)) * 2 ^ j := by
  intro j hj
  have hpoint : ‖unitDirectionCoordinateFrame v hv z‖ ≤ 1 := by
    calc
      ‖unitDirectionCoordinateFrame v hv z‖ ≤ 2 * ‖z‖ :=
        norm_unitDirectionCoordinateFrame_apply_le_two_mul v hv z
      _ ≤ 1 := by nlinarith
  calc
    ‖iteratedFDeriv ℝ j (intrinsicUnitDirectionCoordinatePullback u c v hv) z‖ ≤
        ‖iteratedFDeriv ℝ j
          (intrinsicRescaledPatch u c (nonnegativeJetScale u c))
          (unitDirectionCoordinateFrame v hv z)‖ * 2 ^ j :=
      norm_unitDirectionCoordinatePullback_iteratedFDeriv_le
        (intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c))
        v hv z hj
    _ ≤ (4 * (C + 1)) * 2 ^ j := by
      gcongr
      exact intrinsicRescaledPatch_uniform_deriv_on_unitBall
        hu hcontrol c hR (unitDirectionCoordinateFrame v hv z) hpoint j hj

/-- The intrinsic value-versus-curvature dichotomy, with its curvature branch already expressed
in the exact normal-coordinate form consumed by `NormalizedLocalSplitInput`. -/
theorem intrinsicRescaledPatch_value_or_splitNormalCurvature {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : NormalizedNonnegativeC6 u)
    {C : ℝ} (hcontrol : NonnegativeJetControl u C) (c : Fin (n + 1) → ℝ)
    (hR : 0 < nonnegativeJetScale u c) :
    curvatureValueThreshold C ≤
        intrinsicRescaledPatch u c (nonnegativeJetScale u c) 0 ∨
      ∃ (v : Fin (n + 1) → ℝ) (hv : ‖v‖ = 1),
        (1 / 4 : ℝ) ≤
          fderiv ℝ
            (fun w ↦ fderiv ℝ (intrinsicUnitDirectionCoordinatePullback u c v hv) w
              (splitNormalDirection n)) 0 (splitNormalDirection n) := by
  rcases intrinsicRescaledPatch_value_or_positive_curvature hu hcontrol c hR with
    hvalue | ⟨v, hv, hcurv⟩
  · exact Or.inl hvalue
  · right
    refine ⟨v, hv, ?_⟩
    exact unitDirectionCoordinatePullback_normal_curvature_zero_ge_quarter
      ((intrinsicRescaledPatch_contDiff hu.contDiff c (nonnegativeJetScale u c)).of_le
        (by norm_num)) v hv hcurv

end OptimalConvergenceRates.QuarticConvergence
end
end
