-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G04
import Mathlib.Analysis.MeanInequalities
import BGHPort.G13
import BGHPort.G14
import BGHPort.G15
import OptimalConvergenceRates.BasicNotions.SOS

-- Source module OptimalConvergenceRates.QuarticConvergence.Sphere.Hierarchy
section
/-
  OptimalConvergenceRates/QuarticConvergence/Sphere/Hierarchy.lean

  Feasible sets and lower bounds for the sphere SOS hierarchy.

  Empty feasible sets are represented by `⊥`, matching the repository's other Lasserre
  hierarchies.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers

variable {n : ℕ}

/-- Feasible lower bounds at sphere SOS root degree `r`. -/
def sphereSOSFeasible (f : MvPolynomial (Fin n) ℝ) (r : ℕ) : Set ℝ :=
  {l | SphereSOSMod (f - MvPolynomial.C l) r}

open Classical in
/-- The sphere SOS lower bound, with `⊥` representing an empty feasible set. -/
def sphereSOSBound (f : MvPolynomial (Fin n) ℝ) (r : ℕ) : WithBot ℝ :=
  if _h : (sphereSOSFeasible f r).Nonempty then ↑(sSup (sphereSOSFeasible f r)) else ⊥

/-- Sphere SOS feasibility is downward closed. -/
theorem sphereSOSFeasible_downward {f : MvPolynomial (Fin n) ℝ} {r : ℕ} {l₁ l₂ : ℝ}
    (hl : l₂ ≤ l₁) (hcert : l₁ ∈ sphereSOSFeasible f r) :
    l₂ ∈ sphereSOSFeasible f r := by
  have hc : 0 ≤ l₁ - l₂ := sub_nonneg.mpr hl
  change SphereSOSMod (f - MvPolynomial.C l₁) r at hcert
  have hconst : SphereSOSMod (MvPolynomial.C (l₁ - l₂) : MvPolynomial (Fin n) ℝ) r :=
    sphereSOSMod_const hc
  have hadd := hcert.add hconst
  change SphereSOSMod (f - MvPolynomial.C l₂) r
  convert hadd using 1
  simp only [map_sub]
  ring

/-- Adding a constant to the objective translates every feasible lower bound by that
constant. -/
theorem sphereSOSFeasible_add_const_iff (f : MvPolynomial (Fin n) ℝ) (r : ℕ)
    (c l : ℝ) :
    l ∈ sphereSOSFeasible (f + MvPolynomial.C c) r ↔
      l - c ∈ sphereSOSFeasible f r := by
  change SphereSOSMod ((f + MvPolynomial.C c) - MvPolynomial.C l) r ↔
    SphereSOSMod (f - MvPolynomial.C (l - c)) r
  simp only [map_sub]
  have heq : f + MvPolynomial.C c - MvPolynomial.C l =
      f - (MvPolynomial.C l - MvPolynomial.C c) := by ring
  rw [heq]

/-- Feasibility is nonempty after adding a constant exactly when it was nonempty before. -/
theorem sphereSOSFeasible_add_const_nonempty_iff (f : MvPolynomial (Fin n) ℝ)
    (r : ℕ) (c : ℝ) :
    (sphereSOSFeasible (f + MvPolynomial.C c) r).Nonempty ↔
      (sphereSOSFeasible f r).Nonempty := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l - c, (sphereSOSFeasible_add_const_iff f r c l).mp hl⟩
  · rintro ⟨l, hl⟩
    refine ⟨l + c, ?_⟩
    rw [sphereSOSFeasible_add_const_iff]
    simpa using hl


/-- Every feasible sphere lower bound lies below the infimum of the sphere values. -/
theorem sphereSOSFeasible_le_spherePolyMin (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) {l : ℝ} (hl : l ∈ sphereSOSFeasible f r) :
    l ≤ spherePolyMin f := by
  unfold spherePolyMin
  apply le_csInf
  · obtain ⟨x, hx⟩ := hne
    exact ⟨MvPolynomial.eval x f, x, hx, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    have hnonneg := hl.nonnegOnSphere hx
    simp only [map_sub, eval_C] at hnonneg
    linarith

/-- The feasible set is bounded above whenever the sphere is nonempty. -/
theorem sphereSOSFeasible_bddAbove (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) : BddAbove (sphereSOSFeasible f r) :=
  ⟨spherePolyMin f, fun _ hl ↦ sphereSOSFeasible_le_spherePolyMin hne f r hl⟩

/-- The real supremum of a nonempty feasible set translates with the objective. -/
theorem sphereSOSFeasible_sSup_add_const (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) (c : ℝ)
    (hfeas : (sphereSOSFeasible f r).Nonempty) :
    sSup (sphereSOSFeasible (f + MvPolynomial.C c) r) =
      sSup (sphereSOSFeasible f r) + c := by
  have hnew : (sphereSOSFeasible (f + MvPolynomial.C c) r).Nonempty :=
    (sphereSOSFeasible_add_const_nonempty_iff f r c).mpr hfeas
  apply le_antisymm
  · apply csSup_le hnew
    intro l hl
    have hle := le_csSup (sphereSOSFeasible_bddAbove hne f r)
      ((sphereSOSFeasible_add_const_iff f r c l).mp hl)
    linarith
  · have haux :
        sSup (sphereSOSFeasible f r) ≤
          sSup (sphereSOSFeasible (f + MvPolynomial.C c) r) - c := by
      apply csSup_le hfeas
      intro l hl
      have hmem : l + c ∈ sphereSOSFeasible (f + MvPolynomial.C c) r := by
        rw [sphereSOSFeasible_add_const_iff]
        simpa using hl
      have hle := le_csSup
        (sphereSOSFeasible_bddAbove hne (f + MvPolynomial.C c) r) hmem
      linarith
    linarith

/-- The hierarchy bound translates exactly when a constant is added to the objective,
including the empty-feasible-set case. -/
theorem sphereSOSBound_add_const (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) (c : ℝ) :
    sphereSOSBound (f + MvPolynomial.C c) r =
      sphereSOSBound f r + (c : WithBot ℝ) := by
  by_cases hold : (sphereSOSFeasible f r).Nonempty
  · have hnew : (sphereSOSFeasible (f + MvPolynomial.C c) r).Nonempty :=
      (sphereSOSFeasible_add_const_nonempty_iff f r c).mpr hold
    rw [sphereSOSBound, dif_pos hnew, sphereSOSBound, dif_pos hold]
    norm_cast
    exact sphereSOSFeasible_sSup_add_const hne f r c hold
  · have hnew : ¬(sphereSOSFeasible (f + MvPolynomial.C c) r).Nonempty := by
      intro h
      exact hold ((sphereSOSFeasible_add_const_nonempty_iff f r c).mp h)
    rw [sphereSOSBound, dif_neg hnew, sphereSOSBound, dif_neg hold]
    simp


/-- The sphere SOS hierarchy is a lower bound on the true sphere infimum. -/
theorem sphereSOSBound_le_spherePolyMin (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) :
    sphereSOSBound f r ≤ ↑(spherePolyMin f) := by
  unfold sphereSOSBound
  split_ifs with h
  · exact WithBot.coe_le_coe.mpr
      (csSup_le h fun l hl ↦ sphereSOSFeasible_le_spherePolyMin hne f r hl)
  · exact bot_le

/-- Every feasible value is below the hierarchy bound. -/
theorem sphereSOSBound_ge_feasible (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) {l : ℝ} (hl : l ∈ sphereSOSFeasible f r) :
    (l : WithBot ℝ) ≤ sphereSOSBound f r := by
  unfold sphereSOSBound
  have hnonempty : (sphereSOSFeasible f r).Nonempty := ⟨l, hl⟩
  rw [dif_pos hnonempty]
  exact WithBot.coe_le_coe.mpr (le_csSup (sphereSOSFeasible_bddAbove hne f r) hl)

/-- The sphere SOS lower bound is monotone in its root-degree order. -/
theorem sphereSOSBound_mono (hne : (sphereSet n).Nonempty) (f : MvPolynomial (Fin n) ℝ)
    {r s : ℕ} (hrs : r ≤ s) : sphereSOSBound f r ≤ sphereSOSBound f s := by
  unfold sphereSOSBound
  split_ifs with hr hs
  · exact WithBot.coe_le_coe.mpr
      (csSup_le_csSup (sphereSOSFeasible_bddAbove hne f s) hr fun _ hl ↦ hl.mono hrs)
  · exfalso
    apply hs
    obtain ⟨l, hl⟩ := hr
    exact ⟨l, hl.mono hrs⟩
  · exact bot_le
  · exact le_refl _


/-- An exact certificate for a centered polynomial gives an explicit error bound for the
actual feasible-set supremum. -/
theorem sphereSOSBound_error_of_certificate (hne : (sphereSet n).Nonempty)
    (f : MvPolynomial (Fin n) ℝ) (r : ℕ) (epsilon : ℝ)
    (hcert : SphereSOSMod
      (f - MvPolynomial.C (spherePolyMin f) + MvPolynomial.C epsilon) r) :
    ∃ b : ℝ,
      sphereSOSBound f r = (b : WithBot ℝ) ∧
      0 ≤ spherePolyMin f - b ∧ spherePolyMin f - b ≤ epsilon := by
  have hfeasible : spherePolyMin f - epsilon ∈ sphereSOSFeasible f r := by
    change SphereSOSMod (f - MvPolynomial.C (spherePolyMin f - epsilon)) r
    convert hcert using 1
    simp only [map_sub]
    ring
  have hnonempty : (sphereSOSFeasible f r).Nonempty := ⟨_, hfeasible⟩
  let b := sSup (sphereSOSFeasible f r)
  have hbound : sphereSOSBound f r = (b : WithBot ℝ) := by
    simp only [sphereSOSBound, dif_pos hnonempty, b]
  have hlower := sphereSOSBound_ge_feasible hne f r hfeasible
  have hupper := sphereSOSBound_le_spherePolyMin hne f r
  rw [hbound, WithBot.coe_le_coe] at hlower hupper
  exact ⟨b, hbound, sub_nonneg.mpr hupper, by linarith⟩
end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SphereLift
section
/-
  Polynomial lift from the hypercube to a sphere with `2*n+1` coordinates.
-/



open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

/-- Named coordinates: one spare coordinate and two coordinates for each
cube variable. -/
abbrev CubeSphereVar (n : ℕ) := Option (Fin n × Bool)

/-- The named sphere coordinates identified with the `Fin` coordinates used
by the existing sphere development. -/
noncomputable def cubeSphereEquiv (n : ℕ) : CubeSphereVar n ≃ Fin (2 * n + 1) :=
  (Fintype.equivFin (CubeSphereVar n)).trans
    (Equiv.cast (by
      congr 1
      simp [CubeSphereVar]
      omega))

/-- The first coordinate in the block belonging to `i`. -/
def cubeSphereFirst (n : ℕ) (i : Fin n) : Fin (2 * n + 1) :=
  cubeSphereEquiv n (some (i, false))

/-- The second coordinate in the block belonging to `i`. -/
def cubeSphereSecond (n : ℕ) (i : Fin n) : Fin (2 * n + 1) :=
  cubeSphereEquiv n (some (i, true))

/-- The squared mass of the `i`-th coordinate block, scaled by `n`. -/
def cubeSphereBlockMass (n : ℕ) (i : Fin n) :
    MvPolynomial (Fin (2 * n + 1)) ℝ :=
  MvPolynomial.C (n : ℝ) *
    (X (cubeSphereFirst n i) ^ 2 + X (cubeSphereSecond n i) ^ 2)

/-- The `i`-th coordinate of the polynomial map from the sphere to the cube. -/
def cubeSphereCoordinate (n : ℕ) (i : Fin n) :
    MvPolynomial (Fin (2 * n + 1)) ℝ :=
  MvPolynomial.C (Real.sqrt n) * X (cubeSphereFirst n i) *
    ((MvPolynomial.C (2 * n + 1 : ℝ) - cubeSphereBlockMass n i) *
      MvPolynomial.C ((2 * n : ℝ)⁻¹)) ^ n

/-- Pull a cube polynomial back along the polynomial sphere-to-cube map. -/
def cubeSphereLift (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (2 * n + 1)) ℝ :=
  MvPolynomial.aeval (cubeSphereCoordinate n)

@[simp] theorem cubeSphereLift_X (n : ℕ) (i : Fin n) :
    cubeSphereLift n (X i) = cubeSphereCoordinate n i := by
  simp [cubeSphereLift]

@[simp] theorem cubeSphereLift_C (n : ℕ) (c : ℝ) :
    cubeSphereLift n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [cubeSphereLift]

theorem cubeSphereBlockMass_totalDegree_le_two (n : ℕ) (i : Fin n) :
    (cubeSphereBlockMass n i).totalDegree ≤ 2 := by
  let x₀ : MvPolynomial (Fin (2 * n + 1)) ℝ := X (cubeSphereFirst n i)
  let x₁ : MvPolynomial (Fin (2 * n + 1)) ℝ := X (cubeSphereSecond n i)
  have hx₀ : (x₀ ^ 2).totalDegree ≤ 2 := by
    simp [x₀, MvPolynomial.totalDegree_X_pow]
  have hx₁ : (x₁ ^ 2).totalDegree ≤ 2 := by
    simp [x₁, MvPolynomial.totalDegree_X_pow]
  have hsum : (x₀ ^ 2 + x₁ ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hx₀ hx₁)
  have hconstant :
      (MvPolynomial.C (n : ℝ) :
        MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree ≤ 0 := by
    exact le_of_eq (MvPolynomial.totalDegree_C (n : ℝ))
  unfold cubeSphereBlockMass
  change ((MvPolynomial.C (n : ℝ) : MvPolynomial (Fin (2 * n + 1)) ℝ) *
    (x₀ ^ 2 + x₁ ^ 2)).totalDegree ≤ 2
  calc
    ((MvPolynomial.C (n : ℝ) : MvPolynomial (Fin (2 * n + 1)) ℝ) *
        (x₀ ^ 2 + x₁ ^ 2)).totalDegree
        ≤ (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree +
          (x₀ ^ 2 + x₁ ^ 2).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 2 := Nat.add_le_add hconstant hsum
    _ = 2 := by omega

theorem cubeSphereCoordinate_totalDegree_le (n : ℕ) (i : Fin n) :
    (cubeSphereCoordinate n i).totalDegree ≤ 2 * n + 1 := by
  let base : MvPolynomial (Fin (2 * n + 1)) ℝ :=
    (MvPolynomial.C (2 * n + 1 : ℝ) - cubeSphereBlockMass n i) *
      MvPolynomial.C ((2 * n : ℝ)⁻¹)
  have hlargeConstant :
      (MvPolynomial.C (2 * n + 1 : ℝ) :
        MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree ≤ 2 := by
    exact (le_of_eq (MvPolynomial.totalDegree_C (2 * n + 1 : ℝ))).trans (by omega)
  have hsub :
      (MvPolynomial.C (2 * n + 1 : ℝ) - cubeSphereBlockMass n i).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le hlargeConstant (cubeSphereBlockMass_totalDegree_le_two n i))
  have hconstant :
      (MvPolynomial.C ((2 * n : ℝ)⁻¹) :
        MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree ≤ 0 := by
    exact le_of_eq (MvPolynomial.totalDegree_C ((2 * n : ℝ)⁻¹))
  have hbase : base.totalDegree ≤ 2 := by
    dsimp [base]
    calc
      ((MvPolynomial.C (2 * n + 1 : ℝ) - cubeSphereBlockMass n i) *
          MvPolynomial.C ((2 * n : ℝ)⁻¹)).totalDegree ≤
          (MvPolynomial.C (2 * n + 1 : ℝ) - cubeSphereBlockMass n i).totalDegree +
            (MvPolynomial.C ((2 * n : ℝ)⁻¹) :
              MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + 0 := Nat.add_le_add hsub hconstant
      _ = 2 := by omega
  let prefactor : MvPolynomial (Fin (2 * n + 1)) ℝ :=
    MvPolynomial.C (Real.sqrt n) * X (cubeSphereFirst n i)
  have hprefactor : prefactor.totalDegree ≤ 1 := by
    dsimp [prefactor]
    have hc :
        (MvPolynomial.C (Real.sqrt n) :
          MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree ≤ 0 := by
      exact le_of_eq (MvPolynomial.totalDegree_C (Real.sqrt n))
    calc
      (MvPolynomial.C (Real.sqrt n) * X (cubeSphereFirst n i)).totalDegree ≤
          (MvPolynomial.C (Real.sqrt n) :
            MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree +
            (X (cubeSphereFirst n i) :
              MvPolynomial (Fin (2 * n + 1)) ℝ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add hc (by simp)
      _ = 1 := by omega
  unfold cubeSphereCoordinate
  change (prefactor * base ^ n).totalDegree ≤ _
  calc
    (prefactor * base ^ n).totalDegree ≤ prefactor.totalDegree +
        (base ^ n).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + n * 2 := Nat.add_le_add hprefactor
      ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left n hbase))
    _ = 2 * n + 1 := by omega

/-- General degree bound for substitution by polynomials of uniformly bounded
degree. -/
theorem totalDegree_aeval_le_mul {m n d : ℕ}
    (f : Fin n → MvPolynomial (Fin m) ℝ) (hf : ∀ i, (f i).totalDegree ≤ d)
    (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ d * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro exponent hexponent
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial.coeff exponent p) *
        exponent.prod fun i k ↦ f i ^ k).totalDegree ≤
        (algebraMap ℝ (MvPolynomial (Fin m) ℝ)
          (MvPolynomial.coeff exponent p)).totalDegree +
          (exponent.prod fun i k ↦ f i ^ k).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = (exponent.prod fun i k ↦ f i ^ k).totalDegree := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
      simp
    _ ≤ ∑ i ∈ exponent.support, (f i ^ exponent i).totalDegree := by
      simp only [Finsupp.prod]
      exact MvPolynomial.totalDegree_finsetProd exponent.support _
    _ ≤ ∑ i ∈ exponent.support, d * exponent i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (f i ^ exponent i).totalDegree ≤ exponent i * (f i).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
        _ ≤ exponent i * d := Nat.mul_le_mul_left _ (hf i)
        _ = d * exponent i := Nat.mul_comm _ _
    _ = d * exponent.sum (fun _ e ↦ e) := by
      simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ d * p.totalDegree := Nat.mul_le_mul_left d
      (Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) hexponent)

theorem cubeSphereLift_totalDegree_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (cubeSphereLift n p).totalDegree ≤ (2 * n + 1) * p.totalDegree := by
  exact totalDegree_aeval_le_mul (cubeSphereCoordinate n)
    (cubeSphereCoordinate_totalDegree_le n) p

/-- Evaluation of the lift is evaluation of the original polynomial at the
polynomial sphere-to-cube map. -/
theorem eval_cubeSphereLift (n : ℕ) (z : Fin (2 * n + 1) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (cubeSphereLift n p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval z (cubeSphereCoordinate n i)) p := by
  change MvPolynomial.eval z
      (MvPolynomial.eval₂
        (algebraMap ℝ (MvPolynomial (Fin (2 * n + 1)) ℝ)) (cubeSphereCoordinate n) p) = _
  rw [MvPolynomial.eval_eval₂]
  have hcoeff :
      (MvPolynomial.eval z).comp
          (algebraMap ℝ (MvPolynomial (Fin (2 * n + 1)) ℝ)) = RingHom.id ℝ := by
    ext c
    simp [MvPolynomial.algebraMap_eq]
  rw [hcoeff, MvPolynomial.eval₂_id]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SphereLiftGeometry
section
/-
  Set-level geometry of the polynomial sphere-to-cube lift.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


/-- The scalar AM--GM inequality used by every coordinate of the lift. -/
theorem cubeSphere_scalar_amgm (n : ℕ) (hn : 0 < n) (t : ℝ)
    (ht0 : 0 ≤ t) (htn : t ≤ n) :
    t * (((2 * n + 1 : ℝ) - t) / (2 * n)) ^ (2 * n) ≤ 1 := by
  let d : ℝ := 2 * n + 1
  let a : ℝ := (d - t) / (2 * n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; positivity
  have hnum : 0 ≤ d - t := by
    dsimp [d]
    nlinarith
  have ha : 0 ≤ a := div_nonneg hnum (by positivity)
  have hw1 : 0 ≤ (1 / d : ℝ) := by positivity
  have hw2 : 0 ≤ ((2 * n : ℝ) / d) := by positivity
  have hwsum : (1 / d : ℝ) + (2 * n : ℝ) / d = 1 := by
    dsimp [d]
    field_simp
    ring
  have harith : (1 / d : ℝ) * t + ((2 * n : ℝ) / d) * a = 1 := by
    dsimp [a, d]
    field_simp
    ring
  have hamgm : t ^ (1 / d : ℝ) * a ^ ((2 * n : ℝ) / d) ≤ 1 := by
    calc
      t ^ (1 / d : ℝ) * a ^ ((2 * n : ℝ) / d) ≤
          (1 / d : ℝ) * t + ((2 * n : ℝ) / d) * a :=
        Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ht0 ha hwsum
      _ = 1 := harith
  have hbase : 0 ≤ t ^ (1 / d : ℝ) * a ^ ((2 * n : ℝ) / d) :=
    mul_nonneg (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg ha _)
  have hpow := Real.rpow_le_one hbase hamgm (show 0 ≤ d by positivity)
  have hrewrite :
      (t ^ (1 / d : ℝ) * a ^ ((2 * n : ℝ) / d)) ^ d =
        t * a ^ (2 * n) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg ha _)]
    rw [← Real.rpow_mul ht0, ← Real.rpow_mul ha]
    rw [show (1 / d : ℝ) * d = 1 by field_simp]
    rw [show ((2 * n : ℝ) / d) * d = (2 * n : ℝ) by field_simp]
    rw [Real.rpow_one]
    have hcast : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by norm_num
    rw [hcast, Real.rpow_natCast]
  rw [hrewrite] at hpow
  change t * a ^ (2 * n) ≤ 1
  exact hpow

theorem cubeSphereFirst_ne_second (n : ℕ) (i : Fin n) :
    cubeSphereFirst n i ≠ cubeSphereSecond n i := by
  intro h
  apply (cubeSphereEquiv n).injective at h
  simp at h

@[simp] theorem eval_cubeSphereBlockMass (n : ℕ) (i : Fin n)
    (z : Fin (2 * n + 1) → ℝ) :
    MvPolynomial.eval z (cubeSphereBlockMass n i) =
      n * (z (cubeSphereFirst n i) ^ 2 + z (cubeSphereSecond n i) ^ 2) := by
  simp [cubeSphereBlockMass]

@[simp] theorem eval_cubeSphereCoordinate (n : ℕ) (i : Fin n)
    (z : Fin (2 * n + 1) → ℝ) :
    MvPolynomial.eval z (cubeSphereCoordinate n i) =
      Real.sqrt n * z (cubeSphereFirst n i) *
        (((2 * n + 1 : ℝ) -
          n * (z (cubeSphereFirst n i) ^ 2 + z (cubeSphereSecond n i) ^ 2)) /
            (2 * n)) ^ n := by
  simp [cubeSphereCoordinate, div_eq_mul_inv]

theorem cubeSphere_block_sq_le_one {n : ℕ} (i : Fin n)
    (z : Fin (2 * n + 1) → ℝ) (hz : z ∈ sphereSet (2 * n + 1)) :
    z (cubeSphereFirst n i) ^ 2 + z (cubeSphereSecond n i) ^ 2 ≤ 1 := by
  have hsphere : ∑ j : Fin (2 * n + 1), z j ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic] using hz
  let f := cubeSphereFirst n i
  let s := cubeSphereSecond n i
  have hne : f ≠ s := cubeSphereFirst_ne_second n i
  calc
    z (cubeSphereFirst n i) ^ 2 + z (cubeSphereSecond n i) ^ 2 =
        ∑ j ∈ ({f, s} : Finset (Fin (2 * n + 1))), z j ^ 2 := by
      simp [f, s, hne]
    _ ≤ ∑ j : Fin (2 * n + 1), z j ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · simp
      · intro j _ _
        positivity
    _ = 1 := hsphere

/-- The polynomial coordinate map from the sphere. -/
def cubeSphereMap (n : ℕ) (z : Fin (2 * n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ MvPolynomial.eval z (cubeSphereCoordinate n i)

/-- Each coordinate of the polynomial map has absolute value at most one on
the unit sphere. -/
theorem abs_cubeSphereMap_le_one {n : ℕ} (hn : 0 < n)
    (z : Fin (2 * n + 1) → ℝ) (hz : z ∈ sphereSet (2 * n + 1)) (i : Fin n) :
    |cubeSphereMap n z i| ≤ 1 := by
  let u := z (cubeSphereFirst n i)
  let v := z (cubeSphereSecond n i)
  let t : ℝ := n * (u ^ 2 + v ^ 2)
  let a : ℝ := ((2 * n + 1 : ℝ) - t) / (2 * n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hblock : u ^ 2 + v ^ 2 ≤ 1 := by
    simpa [u, v] using cubeSphere_block_sq_le_one i z hz
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htn : t ≤ n := by dsimp [t]; nlinarith
  have hscalar : t * a ^ (2 * n) ≤ 1 := by
    simpa [t, a] using cubeSphere_scalar_amgm n hn t ht0 htn
  have ha : 0 ≤ a := by
    dsimp [a]
    have ht : t ≤ (2 * n + 1 : ℝ) := by nlinarith
    exact div_nonneg (sub_nonneg.mpr ht) (by positivity)
  have hu : n * u ^ 2 ≤ t := by
    dsimp [t]
    nlinarith [sq_nonneg v]
  have hpow : 0 ≤ a ^ (2 * n) := by positivity
  have hsquare : (cubeSphereMap n z i) ^ 2 ≤ 1 := by
    calc
      (cubeSphereMap n z i) ^ 2 = n * u ^ 2 * a ^ (2 * n) := by
        rw [cubeSphereMap, eval_cubeSphereCoordinate]
        change (Real.sqrt n * u * a ^ n) ^ 2 = n * u ^ 2 * a ^ (2 * n)
        calc
          (Real.sqrt n * u * a ^ n) ^ 2 =
              (Real.sqrt n) ^ 2 * u ^ 2 * (a ^ n) ^ 2 := by ring
          _ = n * u ^ 2 * a ^ (2 * n) := by
            rw [Real.sq_sqrt hnR.le]
            rw [← pow_mul, Nat.mul_comm n 2]
      _ ≤ t * a ^ (2 * n) := mul_le_mul_of_nonneg_right hu hpow
      _ ≤ 1 := hscalar
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (cubeSphereMap n z i)]

/-- The polynomial map used by the lift sends the unit sphere into the
repository's standard hypercube. -/
theorem cubeSphereMap_mem_hypercube {n : ℕ} (hn : 0 < n)
    (z : Fin (2 * n + 1) → ℝ) (hz : z ∈ sphereSet (2 * n + 1)) :
    cubeSphereMap n z ∈ Hypercube n := by
  rw [Hypercube_mem_iff]
  intro i
  exact abs_le.mp (abs_cubeSphereMap_le_one hn z hz i)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SphereLiftProperties
section
/-
  Order and norm consequences of the cube-valued polynomial lift.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


/-- Evaluating the lifted polynomial on the sphere is evaluating the original
polynomial at `cubeSphereMap`. -/
theorem eval_cubeSphereLift_eq_map (n : ℕ) (z : Fin (2 * n + 1) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (cubeSphereLift n p) =
      MvPolynomial.eval (cubeSphereMap n z) p := by
  rw [eval_cubeSphereLift]
  rfl

/-- Cube nonnegativity pulls back to sphere nonnegativity. -/
theorem cubeSphereLift_nonnegative {n : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsNonnegOn p (Hypercube n)) :
    SphereNonnegative (cubeSphereLift n p) := by
  intro z hz
  rw [eval_cubeSphereLift_eq_map]
  exact hp (cubeSphereMap n z) (cubeSphereMap_mem_hypercube hn z hz)

/-- Pullback along the sphere-to-cube map does not increase the sup norm. -/
theorem sphereSupNorm_cubeSphereLift_le {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (cubeSphereLift n p) ≤ polySupNorm p := by
  apply sphereSupNorm_le_of_bound (by omega : 0 < 2 * n + 1)
  intro z hz
  rw [eval_cubeSphereLift_eq_map]
  exact polySupNorm_eval_le p (polySupNorm p) le_rfl
    (cubeSphereMap n z) (cubeSphereMap_mem_hypercube hn z hz)

/-- The minimum over the cube is a lower bound for the minimum of the
pullback over the sphere.  The reverse inequality is supplied by the
explicit section of the map. -/
theorem polyMin_le_spherePolyMin_cubeSphereLift {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    polyMin p ≤ spherePolyMin (cubeSphereLift n p) := by
  obtain ⟨z, hz, hmin⟩ :=
    spherePolyMin_mem (by omega : 0 < 2 * n + 1) (cubeSphereLift n p)
  rw [← hmin, eval_cubeSphereLift_eq_map]
  exact polyMin_le_eval p (cubeSphereMap n z) (cubeSphereMap_mem_hypercube hn z hz)

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SphereLiftSection
section
/-
  Explicit section of the polynomial sphere-to-cube map.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


/-- The section in the named coordinate model. -/
def cubeSphereSectionNamed (n : ℕ) (x : Fin n → ℝ) : CubeSphereVar n → ℝ
  | none => 0
  | some (i, false) => x i / Real.sqrt n
  | some (i, true) => Real.sqrt (1 - x i ^ 2) / Real.sqrt n

/-- A cube point embedded in the product-of-circles locus on the sphere. -/
def cubeSphereSection (n : ℕ) (x : Fin n → ℝ) : Fin (2 * n + 1) → ℝ :=
  fun j ↦ cubeSphereSectionNamed n x ((cubeSphereEquiv n).symm j)

@[simp] theorem cubeSphereSection_first (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    cubeSphereSection n x (cubeSphereFirst n i) = x i / Real.sqrt n := by
  simp [cubeSphereSection, cubeSphereSectionNamed, cubeSphereFirst]

@[simp] theorem cubeSphereSection_second (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    cubeSphereSection n x (cubeSphereSecond n i) =
      Real.sqrt (1 - x i ^ 2) / Real.sqrt n := by
  simp [cubeSphereSection, cubeSphereSectionNamed, cubeSphereSecond]

theorem cubeSphereSection_pair_sq {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) (i : Fin n) :
    (x i / Real.sqrt n) ^ 2 +
        (Real.sqrt (1 - x i ^ 2) / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxi := (Hypercube_mem_iff x).mp hx i
  have hsq : x i ^ 2 ≤ 1 := by nlinarith [hxi.1, hxi.2]
  have hrad : 0 ≤ 1 - x i ^ 2 := sub_nonneg.mpr hsq
  rw [div_pow, div_pow, Real.sq_sqrt hrad, Real.sq_sqrt hnR.le]
  field_simp
  ring

/-- The explicit section lies on the unit sphere. -/
theorem cubeSphereSection_mem_sphere {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    cubeSphereSection n x ∈ sphereSet (2 * n + 1) := by
  have hpair' (i : Fin n) :
      (Real.sqrt (1 - x i ^ 2) / Real.sqrt n) ^ 2 +
          (x i / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    rw [add_comm]
    exact cubeSphereSection_pair_sq hn x hx i
  change MvPolynomial.eval (cubeSphereSection n x) (sphereQuadratic (2 * n + 1)) = 1
  simp only [sphereQuadratic, map_sum, map_pow, eval_X]
  rw [← (cubeSphereEquiv n).sum_comp (fun j ↦ cubeSphereSection n x j ^ 2)]
  simp only [cubeSphereSection, Equiv.symm_apply_apply]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [cubeSphereSectionNamed, hpair', hn.ne']

/-- The explicit section is a right inverse of the polynomial map. -/
theorem cubeSphereMap_section {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : x ∈ Hypercube n) :
    cubeSphereMap n (cubeSphereSection n x) = x := by
  funext i
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
  have hpair := cubeSphereSection_pair_sq hn x hx i
  have hmass :
      (n : ℝ) * ((x i / Real.sqrt n) ^ 2 +
        (Real.sqrt (1 - x i ^ 2) / Real.sqrt n) ^ 2) = 1 := by
    rw [hpair]
    field_simp
  rw [cubeSphereMap, eval_cubeSphereCoordinate, cubeSphereSection_first,
    cubeSphereSection_second, hmass]
  have hratio : ((2 * n + 1 : ℝ) - 1) / (2 * n) = 1 := by
    field_simp
    ring
  rw [hratio, one_pow]
  field_simp

/-- The polynomial sphere-to-cube map is onto the hypercube. -/
theorem cubeSphereMap_surjective_on_hypercube {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ Hypercube n, ∃ z ∈ sphereSet (2 * n + 1), cubeSphereMap n z = x := by
  intro x hx
  exact ⟨cubeSphereSection n x, cubeSphereSection_mem_sphere hn x hx,
    cubeSphereMap_section hn x hx⟩

/-- The lift preserves the restriction sup norm exactly. -/
theorem sphereSupNorm_cubeSphereLift {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereSupNorm (cubeSphereLift n p) = polySupNorm p := by
  apply le_antisymm (sphereSupNorm_cubeSphereLift_le hn p)
  apply polySupNorm_le_of_bound
  intro x hx
  have hz := cubeSphereSection_mem_sphere hn x hx
  have heval := eval_cubeSphereLift_eq_map n (cubeSphereSection n x) p
  rw [cubeSphereMap_section hn x hx] at heval
  rw [← heval]
  exact sphereSupNorm_eval_le (cubeSphereLift n p) (cubeSphereSection n x) hz

/-- The lift preserves the minimum exactly. -/
theorem spherePolyMin_cubeSphereLift {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    spherePolyMin (cubeSphereLift n p) = polyMin p := by
  apply le_antisymm
  · obtain ⟨x, hx, hmin⟩ := polyMin_mem p
    calc
      spherePolyMin (cubeSphereLift n p) ≤
          MvPolynomial.eval (cubeSphereSection n x) (cubeSphereLift n p) :=
        spherePolyMin_le_eval _ _ (cubeSphereSection_mem_sphere hn x hx)
      _ = MvPolynomial.eval x p := by
        rw [eval_cubeSphereLift_eq_map, cubeSphereMap_section hn x hx]
      _ = polyMin p := hmin
  · exact polyMin_le_spherePolyMin_cubeSphereLift hn p

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.ProductCircle
section
/-
  Polynomial substitution from the lifted sphere coordinates to a product of circles.
-/


open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

open SphereBallTransfers


/-- The paired variables `(x_i, y_i)` used on the product of unit circles. -/
abbrev CubeCircleVar (n : ℕ) := Fin n × Bool

/-- The product of unit circles in paired coordinates. -/
def ProductCircle (n : ℕ) : Set (CubeCircleVar n → ℝ) :=
  {z | ∀ i, z (i, false) ^ 2 + z (i, true) ^ 2 = 1}

/-- The scaled inclusion of paired circle coordinates into the named sphere coordinates. -/
def productCircleSpherePointNamed (n : ℕ) (z : CubeCircleVar n → ℝ) :
    CubeSphereVar n → ℝ
  | none => 0
  | some ib => z ib / Real.sqrt n

/-- The scaled inclusion expressed in the `Fin` coordinates of the sphere development. -/
def productCircleSpherePoint (n : ℕ) (z : CubeCircleVar n → ℝ) :
    Fin (2 * n + 1) → ℝ :=
  fun j ↦ productCircleSpherePointNamed n z ((cubeSphereEquiv n).symm j)

@[simp] theorem productCircleSpherePoint_first (n : ℕ) (z : CubeCircleVar n → ℝ)
    (i : Fin n) :
    productCircleSpherePoint n z (cubeSphereFirst n i) = z (i, false) / Real.sqrt n := by
  simp [productCircleSpherePoint, productCircleSpherePointNamed, cubeSphereFirst]

@[simp] theorem productCircleSpherePoint_second (n : ℕ) (z : CubeCircleVar n → ℝ)
    (i : Fin n) :
    productCircleSpherePoint n z (cubeSphereSecond n i) = z (i, true) / Real.sqrt n := by
  simp [productCircleSpherePoint, productCircleSpherePointNamed, cubeSphereSecond]

/-- The scaled inclusion sends the product of circles to the unit sphere. -/
theorem productCircleSpherePoint_mem_sphere {n : ℕ} (hn : 0 < n)
    {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n) :
    productCircleSpherePoint n z ∈ sphereSet (2 * n + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpair (i : Fin n) :
      (z (i, false) / Real.sqrt n) ^ 2 +
          (z (i, true) / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, div_pow, Real.sq_sqrt hnR.le]
    rw [← add_div, show z (i, false) ^ 2 + z (i, true) ^ 2 = 1 from hz i]
  change MvPolynomial.eval (productCircleSpherePoint n z)
      (sphereQuadratic (2 * n + 1)) = 1
  simp only [sphereQuadratic, map_sum, map_pow, eval_X]
  rw [← (cubeSphereEquiv n).sum_comp (fun j ↦ productCircleSpherePoint n z j ^ 2)]
  simp only [productCircleSpherePoint, Equiv.symm_apply_apply]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [productCircleSpherePointNamed, OfNat.ofNat, Fintype.sum_bool]
  calc
    (0 : ℝ) ^ 2 +
        ∑ i : Fin n,
          ((z (i, true) / Real.sqrt n) ^ 2 + (z (i, false) / Real.sqrt n) ^ 2) =
        ∑ i : Fin n,
          ((z (i, true) / Real.sqrt n) ^ 2 + (z (i, false) / Real.sqrt n) ^ 2) := by
      norm_num
    _ = ∑ _i : Fin n, (1 / (n : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [add_comm, hpair i]
    _ = 1 := by simp [hn.ne']

/-- The linear polynomial substitution associated with the scaled inclusion. -/
def productCircleSubstitution (n : ℕ) :
    MvPolynomial (Fin (2 * n + 1)) ℝ →ₐ[ℝ] MvPolynomial (CubeCircleVar n) ℝ :=
  MvPolynomial.aeval fun j ↦
    match (cubeSphereEquiv n).symm j with
    | none => 0
    | some ib => MvPolynomial.C ((Real.sqrt n)⁻¹) * X ib

/-- Evaluating after the polynomial substitution is evaluation at the scaled inclusion. -/
theorem eval_productCircleSubstitution (n : ℕ) (z : CubeCircleVar n → ℝ)
    (p : MvPolynomial (Fin (2 * n + 1)) ℝ) :
    MvPolynomial.eval z (productCircleSubstitution n p) =
      MvPolynomial.eval (productCircleSpherePoint n z) p := by
  change MvPolynomial.eval z
      (MvPolynomial.eval₂
        (algebraMap ℝ (MvPolynomial (CubeCircleVar n) ℝ))
        (fun j ↦
          match (cubeSphereEquiv n).symm j with
          | none => 0
          | some ib => MvPolynomial.C ((Real.sqrt n)⁻¹) * X ib)
        p) = _
  rw [MvPolynomial.eval_eval₂]
  have hcoeff :
      (MvPolynomial.eval z).comp
          (algebraMap ℝ (MvPolynomial (CubeCircleVar n) ℝ)) = RingHom.id ℝ := by
    ext c
    simp [MvPolynomial.algebraMap_eq]
  rw [hcoeff, MvPolynomial.eval₂_id]
  have hpoint :
      (fun j ↦ MvPolynomial.eval z
        (match (cubeSphereEquiv n).symm j with
        | none => (0 : MvPolynomial (CubeCircleVar n) ℝ)
        | some ib => MvPolynomial.C ((Real.sqrt n)⁻¹) * X ib)) =
        productCircleSpherePoint n z := by
    funext j
    rcases h : (cubeSphereEquiv n).symm j with _ | ib
    · simp [productCircleSpherePoint, productCircleSpherePointNamed, h]
    · simp [productCircleSpherePoint, productCircleSpherePointNamed, h, div_eq_mul_inv,
        mul_comm]
  rw [hpoint]

/-- General total-degree bound for substitution by polynomials of uniformly bounded degree. -/
theorem totalDegree_aeval_le_mul_general {σ τ : Type*} {d : ℕ}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ i, (f i).totalDegree ≤ d)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ d * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro exponent hexponent
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap ℝ (MvPolynomial τ ℝ) (MvPolynomial.coeff exponent p) *
        exponent.prod fun i k ↦ f i ^ k).totalDegree ≤
        (algebraMap ℝ (MvPolynomial τ ℝ)
          (MvPolynomial.coeff exponent p)).totalDegree +
          (exponent.prod fun i k ↦ f i ^ k).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = (exponent.prod fun i k ↦ f i ^ k).totalDegree := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
      simp
    _ ≤ ∑ i ∈ exponent.support, (f i ^ exponent i).totalDegree := by
      simp only [Finsupp.prod]
      exact MvPolynomial.totalDegree_finsetProd exponent.support _
    _ ≤ ∑ i ∈ exponent.support, d * exponent i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (f i ^ exponent i).totalDegree ≤ exponent i * (f i).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
        _ ≤ exponent i * d := Nat.mul_le_mul_left _ (hf i)
        _ = d * exponent i := Nat.mul_comm _ _
    _ = d * exponent.sum (fun _ e ↦ e) := by
      simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ d * p.totalDegree := Nat.mul_le_mul_left d
      (Finset.le_sup (f := fun e ↦ e.sum fun _ k ↦ k) hexponent)

/-- The product-circle substitution does not increase total degree. -/
theorem productCircleSubstitution_totalDegree_le (n : ℕ)
    (p : MvPolynomial (Fin (2 * n + 1)) ℝ) :
    (productCircleSubstitution n p).totalDegree ≤ p.totalDegree := by
  have hvar : ∀ j,
      (match (cubeSphereEquiv n).symm j with
        | none => (0 : MvPolynomial (CubeCircleVar n) ℝ)
        | some ib => MvPolynomial.C ((Real.sqrt n)⁻¹) * X ib).totalDegree ≤ 1 := by
    intro j
    rcases (cubeSphereEquiv n).symm j with _ | ib
    · simp
    · calc
        (MvPolynomial.C ((Real.sqrt n)⁻¹) *
            (X ib : MvPolynomial (CubeCircleVar n) ℝ)).totalDegree ≤
            (MvPolynomial.C ((Real.sqrt n)⁻¹) :
              MvPolynomial (CubeCircleVar n) ℝ).totalDegree +
              (X ib : MvPolynomial (CubeCircleVar n) ℝ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 := by simp
  unfold productCircleSubstitution
  have hdegree := totalDegree_aeval_le_mul_general _ hvar p
  rw [one_mul] at hdegree
  exact hdegree

/-- The substituted sphere relation vanishes at every product-circle point. -/
theorem eval_productCircleSubstitution_sphereRelation {n : ℕ} (hn : 0 < n)
    {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n) :
    MvPolynomial.eval z
      (productCircleSubstitution n (sphereRelation (2 * n + 1))) = 0 := by
  rw [eval_productCircleSubstitution]
  exact eval_sphereRelation_of_mem (productCircleSpherePoint_mem_sphere hn hz)

/-- On the product of circles, the polynomial sphere map retracts to the first coordinates. -/
theorem eval_productCircleSubstitution_cubeSphereCoordinate {n : ℕ} (hn : 0 < n)
    {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n) (i : Fin n) :
    MvPolynomial.eval z (productCircleSubstitution n (cubeSphereCoordinate n i)) =
      z (i, false) := by
  rw [eval_productCircleSubstitution, eval_cubeSphereCoordinate,
    productCircleSpherePoint_first, productCircleSpherePoint_second]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
  have hmass :
      (n : ℝ) * ((z (i, false) / Real.sqrt n) ^ 2 +
        (z (i, true) / Real.sqrt n) ^ 2) = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt hnR.le, ← add_div]
    rw [show z (i, false) ^ 2 + z (i, true) ^ 2 = 1 from hz i]
    field_simp
  rw [hmass]
  have hratio : ((2 * n + 1 : ℝ) - 1) / (2 * n) = 1 := by
    field_simp
    ring
  rw [hratio, one_pow]
  field_simp

/-- The lifted polynomial restricts to the original polynomial on the product of circles. -/
theorem eval_productCircleSubstitution_cubeSphereLift {n : ℕ} (hn : 0 < n)
    {z : CubeCircleVar n → ℝ} (hz : z ∈ ProductCircle n)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval z (productCircleSubstitution n (cubeSphereLift n p)) =
      MvPolynomial.eval (fun i ↦ z (i, false)) p := by
  rw [eval_productCircleSubstitution, eval_cubeSphereLift_eq_map]
  have hmap :
      cubeSphereMap n (productCircleSpherePoint n z) = fun i ↦ z (i, false) := by
    funext i
    rw [cubeSphereMap]
    rw [← eval_productCircleSubstitution]
    exact eval_productCircleSubstitution_cubeSphereCoordinate hn hz i
  rw [hmap]

end QuarticConvergence
end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.MarkovInequality.BernsteinInequality
section
/-
  OptimalConvergenceRates/MarkovInequality/BernsteinInequality.lean

  Bernstein-type first-derivative bound at the center of [-1,1].
-/




open Polynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates

private noncomputable def markovAuxR (q : Polynomial ℝ) : Polynomial ℝ :=
  (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.derivative q) +
    Polynomial.X * Polynomial.derivative q

private theorem chebyshevT_eval_zero_of_nat_odd (d : ℕ) (hodd : Odd d) :
    (chebyshevT d).eval 0 = 0 := by
  rw [chebyshevT_eq_T_nat]
  exact Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℝ) (n := (d : ℤ))
    ((Int.odd_coe_nat d).mpr hodd)

private theorem chebyshevT_derivative_eval_zero_abs_le_nat (d : ℕ) :
    |Polynomial.eval 0 (Polynomial.derivative (chebyshevT d))| ≤ (d : ℝ) := by
  rw [chebyshevT_eq_T_nat, Polynomial.Chebyshev.T_derivative_eq_U]
  simp only [Polynomial.eval_mul, Polynomial.eval_intCast]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  have hU : |Polynomial.eval 0 (Polynomial.Chebyshev.U ℝ (↑d - 1))| ≤ 1 := by
    by_cases hEven : Even ((d : ℤ) - 1)
    · rw [Polynomial.Chebyshev.U_eval_zero_of_even (R := ℝ) hEven]
      rw [← Int.cast_abs, Int.abs_negOnePow, Int.cast_one]
    · have hOdd : Odd ((d : ℤ) - 1) := Int.not_even_iff_odd.mp hEven
      rw [Polynomial.Chebyshev.U_eval_zero_of_odd (R := ℝ) hOdd]
      norm_num
  calc (d : ℝ) * |Polynomial.eval 0 (Polynomial.Chebyshev.U ℝ (↑d - 1))|
      ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg d)
    _ = (d : ℝ) := by ring

private theorem chebyshevT_markovAuxR_eval_zero_of_odd (d : ℕ) (hodd : Odd d) :
    (markovAuxR (chebyshevT d)).eval 0 = 0 := by
  unfold markovAuxR
  have hdiff := congrArg (fun q : Polynomial ℝ => q.eval 0) (chebyshevT_differential_identity d)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, zero_pow two_ne_zero, zero_mul, add_zero] at hdiff
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, zero_pow two_ne_zero, zero_mul, add_zero]
  rw [hdiff]
  rw [chebyshevT_eval_zero_of_nat_odd d hodd, mul_zero]

private theorem univariate_bernstein_first_derivative_zero_normalized_odd
    {n : ℕ} (hn : 2 ≤ n) (hnodd : Odd n)
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ n)
    (hp : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |p.eval x| ≤ 1) :
    |(Polynomial.derivative p).eval 0| ≤ (n : ℝ) := by
  have hp_nodes : ∀ i : Fin (n + 1),
      |p.eval (chebyshevExtremalNode n i)| ≤
        |(chebyshevT n).eval (chebyshevExtremalNode n i)| := by
    intro i
    have hmem : chebyshevExtremalNode n i ∈ Set.Icc (-1 : ℝ) 1 := by
      unfold chebyshevExtremalNode
      exact Polynomial.Chebyshev.node_mem_Icc
    rw [chebyshevT_eval_extremalNode_abs]
    exact hp _ hmem.1 hmem.2
  have hcomp := duffin_schaeffer_first_derivative_comparison hn p (chebyshevT n)
    (chebyshevExtremalNode n)
    (chebyshevExtremalNode_strictMono n)
    (chebyshevExtremalNode_left (by omega))
    (chebyshevExtremalNode_right n)
    hdeg
    (natDegree_chebyshevT n)
    (chebyshevT_derivative_eq_zero_iff_exists_extremalNode hn)
    (chebyshevT_extremalNode_adjacent_mul_neg n)
    hp_nodes 0 (by norm_num) (by norm_num)
  have hmax : max |(Polynomial.derivative (chebyshevT n)).eval 0|
      |(markovAuxR (chebyshevT n)).eval 0| ≤ (n : ℝ) := by
    rw [chebyshevT_markovAuxR_eval_zero_of_odd n hnodd, abs_zero, max_le_iff]
    exact ⟨chebyshevT_derivative_eval_zero_abs_le_nat n, Nat.cast_nonneg n⟩
  exact hcomp.trans hmax

/-- Bernstein inequality at the center of `[-1, 1]`, with an explicit coarse
constant.  The proof uses Duffin-Schaeffer comparison against an odd Chebyshev
polynomial.  If `d` is even, comparison with `T_{d+1}` gives `(d+1)`, which is
absorbed into `2*d` for positive `d`. -/
theorem univariate_bernstein_first_derivative_zero_bound
    (p : Polynomial ℝ) (d : ℕ) (hdeg : p.natDegree ≤ d)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |p.eval x| ≤ M) :
    |(Polynomial.derivative p).eval 0| ≤ 2 * (d : ℝ) * M := by
  rcases d with _ | d
  · have hp0 : p.natDegree = 0 := Nat.le_zero.mp hdeg
    rw [Polynomial.derivative_of_natDegree_zero hp0, Polynomial.eval_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg 0)) hM
  · rcases d with _ | d
    · have h := markov_first_derivative_bound_degree_one p M hM hdeg hp 0
      have hscale : (1 : ℝ) ^ 2 * M ≤ 2 * (1 : ℝ) * M := by nlinarith [hM]
      simpa using h.trans hscale
    · by_cases hM0 : M = 0
      · have hp_zero : p = 0 := by
          apply Polynomial.eq_zero_of_infinite_isRoot
          apply (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
          intro t ht
          have htIcc := Set.mem_Icc_of_Ioo ht
          have hb := hp t htIcc.1 htIcc.2
          rw [hM0] at hb
          exact abs_nonpos_iff.mp hb
        subst hp_zero
        simp [hM0]
      · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
        set q : Polynomial ℝ := Polynomial.C M⁻¹ * p with hq
        have hqdeg_succ : q.natDegree ≤ d + 2 := by
          calc q.natDegree ≤ p.natDegree := by
                rw [hq]
                exact Polynomial.natDegree_C_mul_le M⁻¹ p
            _ ≤ d + 2 := hdeg
        have hqbound : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |q.eval y| ≤ 1 := by
          intro y hy1 hy2
          rw [hq, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hM)]
          rw [inv_mul_le_iff₀ hMpos]
          simpa using hp y hy1 hy2
        have hderiv : Polynomial.derivative q = Polynomial.C M⁻¹ * Polynomial.derivative p := by
          rw [hq, Polynomial.derivative_mul]
          simp
        have htarget : |(Polynomial.derivative q).eval 0| ≤ 2 * ((d + 2 : ℕ) : ℝ) := by
          by_cases hodd : Odd (d + 2)
          · have hn : 2 ≤ d + 2 := by omega
            have h := univariate_bernstein_first_derivative_zero_normalized_odd
              hn hodd q hqdeg_succ hqbound
            have hle : ((d + 2 : ℕ) : ℝ) ≤ 2 * ((d + 2 : ℕ) : ℝ) := by
              calc
                ((d + 2 : ℕ) : ℝ) = 1 * ((d + 2 : ℕ) : ℝ) := by ring
                _ ≤ 2 * ((d + 2 : ℕ) : ℝ) := by
                  exact mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2)
                    (Nat.cast_nonneg (d + 2))
            exact h.trans hle
          · have hodd2 : Odd (d + 3) := by
              rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
              rw [show d + 3 = d + 2 + 1 by omega, hm]
              exact ⟨m, by omega⟩
            have hn : 2 ≤ d + 3 := by omega
            have hdeg2 : q.natDegree ≤ d + 3 := le_trans hqdeg_succ (by omega)
            have h := univariate_bernstein_first_derivative_zero_normalized_odd
              hn hodd2 q hdeg2 hqbound
            have hle : ((d + 3 : ℕ) : ℝ) ≤ 2 * ((d + 2 : ℕ) : ℝ) := by
              have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
              calc
                ((d + 3 : ℕ) : ℝ) = (d : ℝ) + 3 := by norm_num
                _ ≤ (d : ℝ) + 4 := by norm_num
                _ ≤ (d : ℝ) + (d : ℝ) + 4 := by linarith
                _ = 2 * ((d + 2 : ℕ) : ℝ) := by norm_num; ring
            exact h.trans hle
        rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hM)] at htarget
        calc |(Polynomial.derivative p).eval 0|
            = M * (M⁻¹ * |(Polynomial.derivative p).eval 0|) := by
                rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hMpos), one_mul]
          _ ≤ M * (2 * ((d + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htarget hM
          _ = 2 * ((d + 1 + 1 : ℕ) : ℝ) * M := by norm_num; ring

end OptimalConvergenceRates

end
end

-- Source module OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.CenteredBounds
section
/-
  Public cube-centering lemmas for fixed-degree hierarchy estimates.

  These statements use the repository's existing `Hypercube`, `polyMin`,
  `polyMax`, `polySupNorm`, and `IsNonnegOn` APIs directly.
-/


open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace QuarticConvergence

variable {n : ℕ}

/-- The oscillation `polyMax p - polyMin p` is nonnegative. -/
theorem polyMax_sub_polyMin_nonneg (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ polyMax p - polyMin p :=
  sub_nonneg.mpr (polyMin_le_polyMax p)

/-- Centering a polynomial at its cube minimum makes it nonnegative on the cube. -/
theorem centerAtPolyMin_nonnegative (p : MvPolynomial (Fin n) ℝ) :
    IsNonnegOn (p - MvPolynomial.C (polyMin p)) (Hypercube n) := by
  intro x hx
  simp only [map_sub, MvPolynomial.eval_C]
  exact sub_nonneg.mpr (polyMin_le_eval p x hx)

/-- Centering at the cube minimum makes the new minimum exactly zero. -/
@[simp] theorem polyMin_centerAtPolyMin (p : MvPolynomial (Fin n) ℝ) :
    polyMin (p - MvPolynomial.C (polyMin p)) = 0 := by
  rw [polyMin_sub_C, sub_self]

/-- Centering at the cube minimum makes the new maximum the original oscillation. -/
@[simp] theorem polyMax_centerAtPolyMin (p : MvPolynomial (Fin n) ℝ) :
    polyMax (p - MvPolynomial.C (polyMin p)) = polyMax p - polyMin p := by
  exact polyMax_sub_C p (polyMin p)

/-- The cube sup norm after centering at the minimum is exactly the oscillation.

This is the cube analogue of `sphereSupNorm_center_eq_oscillation` and is the
normalization identity needed to turn nonnegative-polynomial estimates into
estimates for arbitrary objectives.
-/
theorem polySupNorm_centerAtPolyMin_eq (p : MvPolynomial (Fin n) ℝ) :
    polySupNorm (p - MvPolynomial.C (polyMin p)) = polyMax p - polyMin p := by
  let q := p - MvPolynomial.C (polyMin p)
  apply le_antisymm
  · calc
      polySupNorm q ≤ polyMax q :=
        polySupNorm_le_polyMax_of_nonneg q (centerAtPolyMin_nonnegative p)
      _ = polyMax p - polyMin p := polyMax_centerAtPolyMin p
  · obtain ⟨x, hx, hmax⟩ := polyMax_mem p
    have hnorm := polySupNorm_eval_le q (polySupNorm q) le_rfl x hx
    simp only [q, map_sub, MvPolynomial.eval_C, hmax] at hnorm
    rw [abs_of_nonneg (polyMax_sub_polyMin_nonneg p)] at hnorm
    exact hnorm

/-- Subtracting the cube minimum never increases total degree. -/
theorem centerAtPolyMin_totalDegree_le (p : MvPolynomial (Fin n) ℝ) :
    (p - MvPolynomial.C (polyMin p)).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_sub_C_le p (polyMin p)

/-- A convenient bounded-degree form of `centerAtPolyMin_totalDegree_le`. -/
theorem centerAtPolyMin_totalDegree_le_of_le {p : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) :
    (p - MvPolynomial.C (polyMin p)).totalDegree ≤ d :=
  (centerAtPolyMin_totalDegree_le p).trans hp

end QuarticConvergence
end OptimalConvergenceRates

end
end

