-- Grouped Lean 4.33 port of the upstream modules listed below.
-- Copyright upstream authors. Licensed under Apache-2.0.
import BGHPort.G16Extra
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import BGHPort.G17

-- Source module OptimalConvergenceRates.ScaledRobinson.HomogenizationCore
section
/-
  OptimalConvergenceRates/ScaledRobinson/HomogenizationCore.lean

  Algebraic infrastructure for the scaled Robinson homogenization.
-/







open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace ScaledRobinson
set_option maxHeartbeats 1300000

/-- The variable equivalence that treats `X 2` as the univariate polynomial variable and
`X 0, X 1` as coefficient variables. -/
def fin3ToOptionFin2 : Fin 3 ≃ Option (Fin 2) where
  toFun i := if h : (i : ℕ) = 2 then none else some ⟨i, by omega⟩
  invFun o := match o with
    | none => 2
    | some j => ⟨j, by omega⟩
  left_inv := by
    intro i
    fin_cases i <;> simp
  right_inv := by
    intro o
    cases o with
    | none => simp
    | some j => fin_cases j <;> simp

/-- View a ternary polynomial as a univariate polynomial in `z`, with coefficients in
`ℝ[x,y]`. -/
def zAsPolynomialEquiv :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  (MvPolynomial.renameEquiv ℝ fin3ToOptionFin2).trans
    (MvPolynomial.optionEquivLeft ℝ (Fin 2))

@[simp]
theorem zAsPolynomialEquiv_X_zero :
    zAsPolynomialEquiv (X 0 : MvPolynomial (Fin 3) ℝ) =
      Polynomial.C (X 0 : MvPolynomial (Fin 2) ℝ) := by
  simp [zAsPolynomialEquiv, fin3ToOptionFin2]

@[simp]
theorem zAsPolynomialEquiv_X_one :
    zAsPolynomialEquiv (X 1 : MvPolynomial (Fin 3) ℝ) =
      Polynomial.C (X 1 : MvPolynomial (Fin 2) ℝ) := by
  simp [zAsPolynomialEquiv, fin3ToOptionFin2]

@[simp]
theorem zAsPolynomialEquiv_X_two :
    zAsPolynomialEquiv (X 2 : MvPolynomial (Fin 3) ℝ) = Polynomial.X := by
  simp [zAsPolynomialEquiv, fin3ToOptionFin2]

/-- Reflection in the homogenizing variable, `z ↦ -z`, on ternary polynomials. -/
def zReflect3 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) ℝ), X 1, -X 2]

/-- Substitution `z ↦ z^2` on ternary polynomials. -/
def zSquareSubst3 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval
    ![(X 0 : MvPolynomial (Fin 3) ℝ), X 1,
      (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2]

@[simp]
theorem zReflect3_X_zero : zReflect3 (X 0 : MvPolynomial (Fin 3) ℝ) = X 0 := by
  simp [zReflect3]

@[simp]
theorem zReflect3_X_one : zReflect3 (X 1 : MvPolynomial (Fin 3) ℝ) = X 1 := by
  simp [zReflect3]

@[simp]
theorem zReflect3_X_two : zReflect3 (X 2 : MvPolynomial (Fin 3) ℝ) = -X 2 := by
  simp [zReflect3]

@[simp]
theorem zSquareSubst3_X_zero :
    zSquareSubst3 (X 0 : MvPolynomial (Fin 3) ℝ) = X 0 := by
  simp [zSquareSubst3]

@[simp]
theorem zSquareSubst3_X_one :
    zSquareSubst3 (X 1 : MvPolynomial (Fin 3) ℝ) = X 1 := by
  simp [zSquareSubst3]

@[simp]
theorem zSquareSubst3_X_two :
    zSquareSubst3 (X 2 : MvPolynomial (Fin 3) ℝ) =
      (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 := by
  simp [zSquareSubst3]

/-- Exponent map induced by `z ↦ z^2`: it doubles only the third exponent. -/
def zSquareExp3AddMonoidHom : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := d.update (2 : Fin 3) (2 * d (2 : Fin 3))
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' d e := by
    ext i
    fin_cases i <;> simp
    omega

/-- The monomial-domain map induced by `z ↦ z^2` fixes `X 0`. -/
theorem zSquareExp3_mapDomain_X_zero :
    (AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ zSquareExp3AddMonoidHom :
        MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ)
      (X (0 : Fin 3)) = (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) := by
  rw [MvPolynomial.X]
  change AddMonoidAlgebra.mapDomain zSquareExp3AddMonoidHom
      (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 3) 1) (1 : ℝ)) =
    AddMonoidAlgebra.single (Finsupp.single (0 : Fin 3) 1) (1 : ℝ)
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext j
  fin_cases j <;> simp [zSquareExp3AddMonoidHom]

/-- The monomial-domain map induced by `z ↦ z^2` fixes `X 1`. -/
theorem zSquareExp3_mapDomain_X_one :
    (AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ zSquareExp3AddMonoidHom :
        MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ)
      (X (1 : Fin 3)) = (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) := by
  rw [MvPolynomial.X]
  change AddMonoidAlgebra.mapDomain zSquareExp3AddMonoidHom
      (AddMonoidAlgebra.single (Finsupp.single (1 : Fin 3) 1) (1 : ℝ)) =
    AddMonoidAlgebra.single (Finsupp.single (1 : Fin 3) 1) (1 : ℝ)
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext j
  fin_cases j <;> simp [zSquareExp3AddMonoidHom]

/-- The monomial-domain map induced by `z ↦ z^2` sends `X 2` to `X 2 ^ 2`. -/
theorem zSquareExp3_mapDomain_X_two :
    (AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ zSquareExp3AddMonoidHom :
        MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ)
      (X (2 : Fin 3)) = (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 := by
  rw [MvPolynomial.X]
  change AddMonoidAlgebra.mapDomain zSquareExp3AddMonoidHom
      (AddMonoidAlgebra.single (Finsupp.single (2 : Fin 3) 1) (1 : ℝ)) =
    (MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1) (1 : ℝ)) ^ 2
  rw [AddMonoidAlgebra.mapDomain_single]
  change MvPolynomial.monomial (zSquareExp3AddMonoidHom (Finsupp.single (2 : Fin 3) 1))
      (1 : ℝ) = (MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1) (1 : ℝ)) ^ 2
  rw [show zSquareExp3AddMonoidHom (Finsupp.single (2 : Fin 3) 1) =
      Finsupp.single (2 : Fin 3) 2 by
    ext j
    fin_cases j <;> simp [zSquareExp3AddMonoidHom]]
  rw [← MvPolynomial.X_pow_eq_monomial]
  rfl

/-- The substitution `z ↦ z^2` is the monomial-domain map that doubles the third exponent. -/
theorem zSquareSubst3_eq_mapDomain :
    zSquareSubst3 =
      (AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ zSquareExp3AddMonoidHom :
        MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact zSquareSubst3_X_zero.trans zSquareExp3_mapDomain_X_zero.symm
  · exact zSquareSubst3_X_one.trans zSquareExp3_mapDomain_X_one.symm
  · exact zSquareSubst3_X_two.trans zSquareExp3_mapDomain_X_two.symm

/-- The exponent map for `z ↦ z^2` is injective. -/
theorem zSquareExp3AddMonoidHom_injective : Function.Injective zSquareExp3AddMonoidHom := by
  intro d e h
  ext i
  have hi := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
  by_cases hi2 : i = (2 : Fin 3)
  · subst i
    simp [zSquareExp3AddMonoidHom] at hi
    omega
  · fin_cases i
    · simpa [zSquareExp3AddMonoidHom] using hi
    · simpa [zSquareExp3AddMonoidHom] using hi
    · contradiction

/-- The support of a square-substituted polynomial is the image of the support under the
exponent map that doubles the third exponent. -/
theorem zSquareSubst3_support (p : MvPolynomial (Fin 3) ℝ) :
    (zSquareSubst3 p).support = Finset.image zSquareExp3AddMonoidHom p.support := by
  rw [zSquareSubst3_eq_mapDomain]
  change MvPolynomial.support (AddMonoidAlgebra.mapDomain zSquareExp3AddMonoidHom p) =
    Finset.image zSquareExp3AddMonoidHom p.support
  exact Finsupp.mapDomain_support_of_injective zSquareExp3AddMonoidHom_injective (AddMonoidAlgebra.coeff p)

/-- The source weighted degree of one exponent is the ordinary total degree after
substituting `z^2` for the third variable. -/
theorem sourceWeight3_eq_zSquareExp3_sum (d : Fin 3 →₀ ℕ) :
    (∑ i ∈ d.support, d i * (![1, 1, 2] i)) =
      (zSquareExp3AddMonoidHom d).sum (fun _ e => e) := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  rw [Finset.sum_subset (s₁ := d.support) (s₂ := Finset.univ)]
  · rw [Fin.sum_univ_three]
    conv_rhs => rw [Fin.sum_univ_three]
    simp [zSquareExp3AddMonoidHom]
    omega
  · intro i _
    exact Finset.mem_univ i
  · intro i _ hi
    have hzero : d i = 0 := by simpa [Finsupp.mem_support_iff] using hi
    rw [hzero]
    simp

@[simp]
theorem zReflect3_C (a : ℝ) :
    zReflect3 (MvPolynomial.C a : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C a := by
  simp [zReflect3]

/-- Univariate reflection `z ↦ -z` on polynomials in `z` with coefficients in `ℝ[x,y]`,
viewed as an `ℝ`-algebra hom. -/
def zPolynomialReflect :
    Polynomial (MvPolynomial (Fin 2) ℝ) →ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  { (Polynomial.aeval (-Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℝ))).toRingHom with
    commutes' := by
      intro r
      simp }

/-- Univariate substitution `z ↦ z^2` on polynomials in `z` with coefficients in
`ℝ[x,y]`, viewed as an `ℝ`-algebra hom. -/
def zPolynomialSquareSubst :
    Polynomial (MvPolynomial (Fin 2) ℝ) →ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  { (Polynomial.aeval
      (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ))).toRingHom with
    commutes' := by
      intro r
      simp }

/-- Under `zAsPolynomialEquiv`, reflecting the ternary homogenizing variable is the
univariate substitution `z ↦ -z`. -/
theorem zAsPolynomialEquiv_zReflect3 (p : MvPolynomial (Fin 3) ℝ) :
    zAsPolynomialEquiv (zReflect3 p) = zPolynomialReflect (zAsPolynomialEquiv p) := by
  have h : zAsPolynomialEquiv.toAlgHom.comp zReflect3 =
      zPolynomialReflect.comp zAsPolynomialEquiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [zPolynomialReflect]
  exact AlgHom.congr_fun h p

/-- The univariate square-substitution map is polynomial expansion by the factor `2`. -/
theorem zPolynomialSquareSubst_eq_expand
    (P : Polynomial (MvPolynomial (Fin 2) ℝ)) :
    zPolynomialSquareSubst P = Polynomial.expand (MvPolynomial (Fin 2) ℝ) 2 P := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
      unfold zPolynomialSquareSubst
      rw [Polynomial.expand_monomial]
      change Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ))
          (Polynomial.monomial n c) = Polynomial.monomial (n * 2) c
      rw [Polynomial.aeval_monomial]
      change Polynomial.C c * (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ)) ^ n =
          Polynomial.monomial (n * 2) c
      rw [show (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ)) ^ n =
          Polynomial.X ^ (n * 2) by
        rw [← pow_mul]
        rw [show 2 * n = n * 2 by omega]]
      rw [Polynomial.C_mul_X_pow_eq_monomial]
  | add P Q hP hQ =>
      simp [map_add, hP, hQ]

/-- The univariate square-substitution map is injective. -/
theorem zPolynomialSquareSubst_injective : Function.Injective zPolynomialSquareSubst := by
  intro P Q hPQ
  apply Polynomial.expand_injective (R := MvPolynomial (Fin 2) ℝ) (n := 2) (by norm_num)
  rw [← zPolynomialSquareSubst_eq_expand P, ← zPolynomialSquareSubst_eq_expand Q]
  exact hPQ


/-- Under `zAsPolynomialEquiv`, substituting `z^2` for the ternary homogenizing variable is
the univariate substitution `z ↦ z^2`. -/
theorem zAsPolynomialEquiv_zSquareSubst3 (p : MvPolynomial (Fin 3) ℝ) :
    zAsPolynomialEquiv (zSquareSubst3 p) =
      zPolynomialSquareSubst (zAsPolynomialEquiv p) := by
  have h : zAsPolynomialEquiv.toAlgHom.comp zSquareSubst3 =
      zPolynomialSquareSubst.comp zAsPolynomialEquiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [zPolynomialSquareSubst]
  exact AlgHom.congr_fun h p

/-- The ternary square-substitution map is injective. -/
theorem zSquareSubst3_injective : Function.Injective zSquareSubst3 := by
  intro p q hpq
  apply zAsPolynomialEquiv.injective
  apply zPolynomialSquareSubst_injective
  rw [← zAsPolynomialEquiv_zSquareSubst3, ← zAsPolynomialEquiv_zSquareSubst3]
  exact congrArg zAsPolynomialEquiv hpq

/-- Square-substitution of a monomial gives the corresponding even monomial. -/
theorem zPolynomialSquareSubst_monomial_even
    (n : ℕ) (c : MvPolynomial (Fin 2) ℝ) (hn : Even n) :
    zPolynomialSquareSubst (Polynomial.monomial (n / 2) c) =
      Polynomial.monomial n c := by
  obtain ⟨k, hk⟩ := hn
  subst n
  rw [show (k + k) / 2 = k by omega]
  unfold zPolynomialSquareSubst
  change Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ))
      (Polynomial.monomial k c) = Polynomial.monomial (k + k) c
  rw [Polynomial.aeval_monomial]
  change Polynomial.C c * (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ)) ^ k =
      Polynomial.monomial (k + k) c
  rw [← pow_mul]
  rw [show 2 * k = k + k by omega]
  rw [Polynomial.C_mul_X_pow_eq_monomial]

/-- Multiplying by `z` after square-substitution gives the corresponding odd monomial. -/
theorem X_mul_zPolynomialSquareSubst_monomial_odd
    (n : ℕ) (c : MvPolynomial (Fin 2) ℝ) (hn : ¬ Even n) :
    Polynomial.X * zPolynomialSquareSubst (Polynomial.monomial (n / 2) c) =
      Polynomial.monomial n c := by
  have hn_decomp : n = 2 * (n / 2) + 1 := by
    have hmod_ne : n % 2 ≠ 0 := by
      intro h0
      apply hn
      use n / 2
      have hdecomp := Nat.mod_add_div n 2
      omega
    have hmod_lt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have hmod : n % 2 = 1 := by omega
    have hdecomp := Nat.mod_add_div n 2
    omega
  rw [hn_decomp]
  rw [show (2 * (n / 2) + 1) / 2 = n / 2 by omega]
  unfold zPolynomialSquareSubst
  change Polynomial.X *
      Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ))
        (Polynomial.monomial (n / 2) c) =
    Polynomial.monomial (2 * (n / 2) + 1) c
  rw [Polynomial.aeval_monomial]
  change Polynomial.X *
      (Polynomial.C c * (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ)) ^ (n / 2)) =
    Polynomial.monomial (2 * (n / 2) + 1) c
  rw [← pow_mul]
  rw [show Polynomial.X * (Polynomial.C c * Polynomial.X ^ (2 * (n / 2))) =
      Polynomial.C c * Polynomial.X ^ (2 * (n / 2) + 1) by ring]
  rw [Polynomial.C_mul_X_pow_eq_monomial]

/-- Every polynomial in `z` splits as an even-in-`z` part plus `z` times an even-in-`z`
part, written through the square-substitution map. -/
theorem exists_zPolynomialSquareSubst_even_odd
    (P : Polynomial (MvPolynomial (Fin 2) ℝ)) :
    ∃ A B : Polynomial (MvPolynomial (Fin 2) ℝ),
      P = zPolynomialSquareSubst A + Polynomial.X * zPolynomialSquareSubst B := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
      by_cases hn : Even n
      · refine ⟨Polynomial.monomial (n / 2) c, 0, ?_⟩
        rw [zPolynomialSquareSubst_monomial_even n c hn]
        simp
      · refine ⟨0, Polynomial.monomial (n / 2) c, ?_⟩
        rw [X_mul_zPolynomialSquareSubst_monomial_odd n c hn]
        simp
  | add P Q hP hQ =>
      obtain ⟨A, B, hAB⟩ := hP
      obtain ⟨C, D, hCD⟩ := hQ
      refine ⟨A + C, B + D, ?_⟩
      rw [hAB, hCD]
      simp [map_add]
      ring

/-- Every ternary polynomial splits as an even-in-`z` square-substitution part plus `z`
times another even-in-`z` square-substitution part. -/
theorem exists_zSquareSubst3_even_odd (p : MvPolynomial (Fin 3) ℝ) :
    ∃ A B : MvPolynomial (Fin 3) ℝ,
      p = zSquareSubst3 A + (X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 B := by
  obtain ⟨A, B, hAB⟩ := exists_zPolynomialSquareSubst_even_odd (zAsPolynomialEquiv p)
  refine ⟨zAsPolynomialEquiv.symm A, zAsPolynomialEquiv.symm B, ?_⟩
  apply zAsPolynomialEquiv.injective
  rw [map_add, map_mul, zAsPolynomialEquiv_X_two]
  rw [zAsPolynomialEquiv_zSquareSubst3, zAsPolynomialEquiv_zSquareSubst3]
  simp only [AlgEquiv.apply_symm_apply]
  exact hAB

/-- Square-substituted ternary polynomials are invariant under `z ↦ -z`. -/
theorem zReflect3_zSquareSubst3 (p : MvPolynomial (Fin 3) ℝ) :
    zReflect3 (zSquareSubst3 p) = zSquareSubst3 p := by
  have h : zReflect3.comp zSquareSubst3 = zSquareSubst3 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [zReflect3, zSquareSubst3]
  exact AlgHom.congr_fun h p

/-- A ternary polynomial fixed by `z ↦ -z` is a polynomial in `z^2`. -/
theorem exists_zSquareSubst3_of_zReflect3_eq_self
    {p : MvPolynomial (Fin 3) ℝ} (hp : zReflect3 p = p) :
    ∃ A : MvPolynomial (Fin 3) ℝ, p = zSquareSubst3 A := by
  obtain ⟨A, B, hAB⟩ := exists_zSquareSubst3_even_odd p
  let t : MvPolynomial (Fin 3) ℝ := (X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 B
  have hreflect : zReflect3 p = zSquareSubst3 A - t := by
    rw [hAB]
    dsimp [t]
    simp [zReflect3_zSquareSubst3]
    ring
  have heq : zSquareSubst3 A - t = zSquareSubst3 A + t := by
    rw [← hreflect, hp, hAB]
  have ht_neg : -t = t := by
    exact add_left_cancel (a := zSquareSubst3 A) (by simpa [sub_eq_add_neg] using heq)
  have ht_eq_neg : t = -t := by simpa using congrArg Neg.neg ht_neg
  have htwice_add : t + t = 0 := by
    calc
      t + t = -t + t := by nth_rw 1 [ht_eq_neg]
      _ = 0 := neg_add_cancel t
  have htwice : (2 : MvPolynomial (Fin 3) ℝ) * t = 0 := by
    simpa [two_mul] using htwice_add
  have htwo_ne : (2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (2 : ℝ) from
      (MvPolynomial.C_eq_coe_nat 2).symm]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num)
  have ht : t = 0 := (mul_eq_zero.mp htwice).resolve_left htwo_ne
  refine ⟨A, ?_⟩
  rw [hAB]
  dsimp [t] at ht
  rw [ht, add_zero]

/-- A ternary polynomial negated by `z ↦ -z` is `z` times a polynomial in `z^2`. -/
theorem exists_X_two_mul_zSquareSubst3_of_zReflect3_eq_neg
    {p : MvPolynomial (Fin 3) ℝ} (hp : zReflect3 p = -p) :
    ∃ B : MvPolynomial (Fin 3) ℝ,
      p = (X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 B := by
  obtain ⟨A, B, hAB⟩ := exists_zSquareSubst3_even_odd p
  let s : MvPolynomial (Fin 3) ℝ := zSquareSubst3 A
  let t : MvPolynomial (Fin 3) ℝ := (X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 B
  have hreflect : zReflect3 p = s - t := by
    rw [hAB]
    dsimp [s, t]
    simp [zReflect3_zSquareSubst3]
    ring
  have heq : s - t = -(s + t) := by
    rw [← hreflect, hp, hAB]
  have hs_neg : s = -s := by
    have hcancel : s - t + t = -(s + t) + t := congrArg (fun q => q + t) heq
    simpa [sub_eq_add_neg] using hcancel
  have htwice_add : s + s = 0 := by
    calc
      s + s = s + -s := by nth_rw 2 [hs_neg]
      _ = 0 := add_neg_cancel s
  have htwice : (2 : MvPolynomial (Fin 3) ℝ) * s = 0 := by
    simpa [two_mul] using htwice_add
  have htwo_ne : (2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (2 : ℝ) from
      (MvPolynomial.C_eq_coe_nat 2).symm]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num)
  have hs : s = 0 := (mul_eq_zero.mp htwice).resolve_left htwo_ne
  refine ⟨B, ?_⟩
  rw [hAB]
  dsimp [s, t] at hs ⊢
  rw [hs, zero_add]

/-- The reflection `z ↦ -z` is involutive. -/
theorem zReflect3_involutive (p : MvPolynomial (Fin 3) ℝ) :
    zReflect3 (zReflect3 p) = p := by
  have h : zReflect3.comp zReflect3 =
      (AlgHom.id ℝ (MvPolynomial (Fin 3) ℝ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [zReflect3]
  exact AlgHom.congr_fun h p

/-- Composition rule for the local two-variable scaling map. -/
theorem scale2_comp (a b : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    scale2 a (scale2 b p) = scale2 (b * a) p := by
  simpa [scale2, polyScale] using polyScale_comp (n := 2) a b p

/-- Scaling by one is the identity. -/
theorem scale2_one (p : MvPolynomial (Fin 2) ℝ) :
    scale2 1 p = p := by
  simp [scale2]

/-- Scaling the unit-ball generator gives the scaled-ball generator up to a positive factor. -/
theorem scale2_unitBallGenerator (eps : ℝ) (hEps : eps ≠ 0) :
    scale2 eps UnitBallGenerator = MvPolynomial.C (eps ^ 2) * BallGenerator (eps⁻¹ ^ 2) := by
  unfold scale2 UnitBallGenerator BallGenerator
  simp only [map_sub, map_one, map_pow, MvPolynomial.aeval_X, mul_pow, mul_sub]
  have hconst :
      (MvPolynomial.C eps : MvPolynomial (Fin 2) ℝ) ^ 2 * MvPolynomial.C eps⁻¹ ^ 2 = 1 := by
    rw [← MvPolynomial.C_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul]
    field_simp [hEps]
    simp
  rw [hconst]

/-- Scaling the `eps⁻²` ball generator gives the unit-ball generator up to a factor. -/
theorem scale2_ballGenerator_invSq (eps : ℝ) :
    scale2 eps⁻¹ (BallGenerator (eps⁻¹ ^ 2)) =
      MvPolynomial.C (eps⁻¹ ^ 2) * UnitBallGenerator := by
  unfold scale2 UnitBallGenerator BallGenerator
  simp only [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, mul_pow, mul_sub]
  ring

/-- The local two-variable scaling map has the expected total-degree bound. -/
theorem scale2_totalDegree_le (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (scale2 c p).totalDegree ≤ p.totalDegree := by
  simpa [scale2, polyScale] using polyScale_totalDegree_le (n := 2) c p

/-- Scaling preserves root-degree-bounded SOS witnesses. -/
theorem HasDegreeBoundedSOS.scale {σ : MvPolynomial (Fin 2) ℝ} {r : ℕ}
    (hσ : HasDegreeBoundedSOS σ r) (c : ℝ) :
    HasDegreeBoundedSOS (ScaledRobinson.scale2 c σ) r := by
  obtain ⟨N, Q, hQ, hdeg⟩ := hσ
  refine ⟨N, fun i => ScaledRobinson.scale2 c (Q i), ?_, ?_⟩
  · rw [hQ]
    simp only [map_sum, map_pow]
  · intro i
    exact (scale2_totalDegree_le c (Q i)).trans (hdeg i)

/-- Multiplication by a nonnegative scalar preserves root-degree-bounded SOS witnesses. -/
theorem HasDegreeBoundedSOS.const_mul {σ : MvPolynomial (Fin 2) ℝ} {r : ℕ}
    (hσ : HasDegreeBoundedSOS σ r) {c : ℝ} (hc : 0 ≤ c) :
    HasDegreeBoundedSOS (MvPolynomial.C c * σ) r := by
  obtain ⟨N, Q, hQ, hdeg⟩ := hσ
  refine ⟨N, fun i => MvPolynomial.C (Real.sqrt c) * Q i, ?_, ?_⟩
  · rw [hQ]
    rw [Finset.mul_sum]
    congr 1
    ext i
    rw [mul_pow, ← MvPolynomial.C_pow, Real.sq_sqrt hc]
  · intro i
    calc (MvPolynomial.C (Real.sqrt c) * Q i).totalDegree
        ≤ (MvPolynomial.C (Real.sqrt c)).totalDegree + (Q i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (Q i).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ r := hdeg i

/-- Degree-bounded SOS witnesses are closed under addition. -/
theorem HasDegreeBoundedSOS.add {σ τ : MvPolynomial (Fin 2) ℝ} {r : ℕ}
    (hσ : HasDegreeBoundedSOS σ r) (hτ : HasDegreeBoundedSOS τ r) :
    HasDegreeBoundedSOS (σ + τ) r := by
  obtain ⟨Nσ, Qσ, hQσ, hdegσ⟩ := hσ
  obtain ⟨Nτ, Qτ, hQτ, hdegτ⟩ := hτ
  refine ⟨Nσ + Nτ, Fin.append Qσ Qτ, ?_, ?_⟩
  · rw [hQσ, hQτ, Fin.sum_univ_add]
    simp [Fin.append]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro iσ
      simpa [Fin.append] using hdegσ iσ
    · intro iτ
      simpa [Fin.append] using hdegτ iτ

/-- Ball-module membership is antitone in the radius parameter. -/
theorem BallQuadraticModule_of_lambda_le {lambda lambda0 : ℝ} {r : ℕ}
    (hle : lambda ≤ lambda0) :
    BallQuadraticModule lambda0 r ⊆ BallQuadraticModule lambda r := by
  intro p hp
  obtain ⟨σ0, σ1, hσ0, hσ1, hp_eq⟩ := hp
  refine ⟨σ0 + MvPolynomial.C (lambda0 - lambda) * σ1, σ1, ?_, hσ1, ?_⟩
  · exact hσ0.add ((hσ1.const_mul (sub_nonneg.mpr hle)).mono (Nat.sub_le r 1))
  · rw [hp_eq]
    unfold BallGenerator
    rw [MvPolynomial.C_sub]
    ring

/-- The critical threshold is positive for `m >= 1`. -/
theorem criticalLambda_pos {m : ℕ} (hm : 1 ≤ m) : 0 < criticalLambda m := by
  unfold criticalLambda
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- The odd integer `L = 2*m+1` used in the critical four-square construction. -/
def criticalL (m : ℕ) : ℝ :=
  2 * (m : ℝ) + 1

/-- The critical value is `L^2 - 1`. -/
theorem criticalLambda_eq_criticalL_sq_sub_one (m : ℕ) :
    criticalLambda m = criticalL m ^ 2 - 1 := by
  unfold criticalLambda criticalL
  ring

/-- The axis linear factor at the critical value. -/
theorem criticalLambda_sub_one_eq (m : ℕ) :
    criticalLambda m - 1 = criticalL m ^ 2 - 2 := by
  rw [criticalLambda_eq_criticalL_sq_sub_one]
  ring

/-- The diagonal linear factor at the critical value. -/
theorem criticalLambda_sub_two_div_two_eq (m : ℕ) :
    (criticalLambda m - 2) / 2 = 2 * (m : ℝ) * ((m : ℝ) + 1) - 1 := by
  unfold criticalLambda
  ring

/-- The critical value is at least two for `m >= 1`. -/
theorem two_le_criticalLambda {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ≤ criticalLambda m := by
  unfold criticalLambda
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- Axis specialization of the symmetric cubic identity. -/
theorem Phi_axis {A : Type*} [CommRing A] (a c : A) :
    Phi a 0 c = (a - c) ^ 2 * (a + c) := by
  unfold Phi
  ring

/-- Diagonal specialization of the symmetric cubic identity. -/
theorem Phi_diag {A : Type*} [CommRing A] (a c : A) :
    Phi a a c = c * (a - c) ^ 2 := by
  unfold Phi
  ring

/-- The affine-in-`XY` rearrangement of `Phi(lambda X, lambda Y, S)`. -/
theorem four_mul_Phi_affine {A : Type*} [CommRing A] (lambda X Y S : A) :
    4 * Phi (lambda * X) (lambda * Y) S =
      S * (lambda * (X + Y) - 2 * S) ^ 2 +
        lambda ^ 2 * (4 * lambda * (X + Y) - 5 * S) * ((X + Y) ^ 2 - 4 * (X * Y)) := by
  unfold Phi
  ring

/-- An SOS polynomial whose total degree is at most `2*r` has a root-degree-bounded
SOS representation of order `r`. -/
theorem HasDegreeBoundedSOS.of_isSOS_totalDegree_le
    {σ : MvPolynomial (Fin 2) ℝ} {r : ℕ}
    (hσ : IsSOS σ) (hdeg : σ.totalDegree ≤ 2 * r) :
    HasDegreeBoundedSOS σ r := by
  obtain ⟨N, Q, hQ⟩ := hσ
  exact ⟨N, Q, hQ, sos_summand_totalDegree_le_of_sum_sq_totalDegree hQ hdeg⟩

/-- A degree-bounded SOS witness is, in particular, an SOS witness. -/
theorem HasDegreeBoundedSOS.toIsSOS {σ : MvPolynomial (Fin 2) ℝ} {r : ℕ}
    (hσ : HasDegreeBoundedSOS σ r) : IsSOS σ := by
  obtain ⟨N, Q, hQ, _hdeg⟩ := hσ
  exact ⟨N, Q, hQ⟩

/-- A finite sum of real squares can vanish only when each summand vanishes. -/
theorem sum_sq_eq_zero_iff {N : ℕ} (v : Fin N → ℝ) :
    (∑ i : Fin N, v i ^ 2) = 0 ↔ ∀ i : Fin N, v i = 0 := by
  constructor
  · intro h i
    have hi_le : v i ^ 2 ≤ 0 := by
      calc v i ^ 2
          ≤ ∑ j : Fin N, v j ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        _ = 0 := h
    exact sq_eq_zero_iff.mp (le_antisymm hi_le (sq_nonneg (v i)))
  · intro h
    apply Finset.sum_eq_zero
    intro i _hi
    rw [h i]
    ring

/-- If an SOS polynomial evaluates to zero, every square root in the chosen witness vanishes. -/
theorem IsSOS.eval_zero_of_witness
    {n N : ℕ} {p : MvPolynomial (Fin n) ℝ} {Q : Fin N → MvPolynomial (Fin n) ℝ}
    (hQ : p = ∑ i : Fin N, (Q i) ^ 2) {x : Fin n → ℝ}
    (hx : MvPolynomial.eval x p = 0) :
    ∀ i : Fin N, MvPolynomial.eval x (Q i) = 0 := by
  intro i
  have hsum : (∑ j : Fin N, MvPolynomial.eval x (Q j) ^ 2) = 0 := by
    simpa [hQ, map_sum, map_pow] using hx
  exact (sum_sq_eq_zero_iff fun j : Fin N => MvPolynomial.eval x (Q j)).mp hsum i

/-- A square identity immediately gives an SOS witness. -/
theorem IsSOS_of_four_sq {n : ℕ} {p A B C D : MvPolynomial (Fin n) ℝ}
    (hp : p = A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) : IsSOS p := by
  refine ⟨4, ![A, B, C, D], ?_⟩
  rw [hp]
  simp [Fin.sum_univ_four]

/-- A square polynomial is SOS. -/
theorem IsSOS_sq {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : IsSOS (q ^ 2) :=
  ⟨1, fun _ => q, by simp⟩

/-- Zero is SOS. -/
theorem IsSOS_zero {n : ℕ} : IsSOS (0 : MvPolynomial (Fin n) ℝ) := by
  refine ⟨0, fun i => Fin.elim0 i, ?_⟩
  simp

/-- Multivariate SOS witnesses are closed under addition. -/
theorem IsSOS.add {n : ℕ} {p q : MvPolynomial (Fin n) ℝ} (hp : IsSOS p) (hq : IsSOS q) :
    IsSOS (p + q) := by
  obtain ⟨Np, P, hP⟩ := hp
  obtain ⟨Nq, Q, hQ⟩ := hq
  refine ⟨Np + Nq, Fin.append P Q, ?_⟩
  rw [hP, hQ, Fin.sum_univ_add]
  simp [Fin.append]

/-- Finite sums of SOS polynomials are SOS. -/
theorem IsSOS.finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial (Fin n) ℝ) (hp : ∀ i ∈ s, IsSOS (p i)) :
    IsSOS (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (IsSOS_zero : IsSOS (0 : MvPolynomial (Fin n) ℝ))
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact IsSOS.add (hp a (by simp)) (ih fun i hi => hp i (by simp [hi]))

/-- Multiplication by a square preserves multivariate SOS witnesses. -/
theorem IsSOS.sq_mul {n : ℕ} {s q : MvPolynomial (Fin n) ℝ} (hq : IsSOS q) :
    IsSOS (s ^ 2 * q) := by
  obtain ⟨N, Q, hQ⟩ := hq
  refine ⟨N, fun i => s * Q i, ?_⟩
  rw [hQ, Finset.mul_sum]
  congr 1
  ext i
  ring_nf

/-- Multiplication by a nonnegative scalar preserves multivariate SOS witnesses. -/
theorem IsSOS.const_mul {n : ℕ} {q : MvPolynomial (Fin n) ℝ} (hq : IsSOS q)
    {c : ℝ} (hc : 0 ≤ c) : IsSOS (MvPolynomial.C c * q) := by
  obtain ⟨N, Q, hQ⟩ := hq
  refine ⟨N, fun i => MvPolynomial.C (Real.sqrt c) * Q i, ?_⟩
  rw [hQ, Finset.mul_sum]
  congr 1
  ext i
  rw [mul_pow, ← MvPolynomial.C_pow, Real.sq_sqrt hc]

/-- Multiplication by the square of the homogenizing variable preserves ternary SOS witnesses. -/
theorem IsSOS.z_sq_mul {q : MvPolynomial (Fin 3) ℝ} (hq : IsSOS q) :
    IsSOS ((X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 * q) :=
  IsSOS.sq_mul hq

/-- A square multiplied by `x^2 + y^2 + z^2` is SOS. -/
theorem IsSOS.sphereSq_mul_square (q : MvPolynomial (Fin 3) ℝ) :
    IsSOS (sphereSq * q ^ 2) := by
  refine IsSOS_of_four_sq
    (A := (X 0 : MvPolynomial (Fin 3) ℝ) * q)
    (B := (X 1 : MvPolynomial (Fin 3) ℝ) * q)
    (C := (X 2 : MvPolynomial (Fin 3) ℝ) * q)
    (D := 0) ?_
  unfold sphereSq
  ring

/-- A finite sum of squares multiplied by `x^2 + y^2 + z^2` is SOS. -/
theorem IsSOS.sphereSq_mul_sum_squares {N : ℕ} (Q : Fin N → MvPolynomial (Fin 3) ℝ) :
    IsSOS (sphereSq * ∑ i : Fin N, (Q i) ^ 2) := by
  rw [Finset.mul_sum]
  exact IsSOS.finset_sum (Finset.univ : Finset (Fin N))
    (fun i => sphereSq * (Q i) ^ 2)
    (fun i _ => IsSOS.sphereSq_mul_square (Q i))

/-- Multiplication by `lambda*z^2` preserves ternary SOS witnesses for nonnegative `lambda`. -/
theorem IsSOS.lambda_z_sq_mul {lambda : ℝ} (hLam : 0 ≤ lambda)
    {q : MvPolynomial (Fin 3) ℝ} (hq : IsSOS q) :
    IsSOS (MvPolynomial.C lambda * (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 * q) := by
  simpa [mul_assoc] using IsSOS.const_mul (IsSOS.z_sq_mul hq) hLam

/-- A square multiplied by `lambda*z^2` is SOS for nonnegative `lambda`. -/
theorem IsSOS.lambda_z_sq_mul_square {lambda : ℝ} (hLam : 0 ≤ lambda)
    (q : MvPolynomial (Fin 3) ℝ) :
    IsSOS (MvPolynomial.C lambda * (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 * q ^ 2) := by
  refine IsSOS_of_four_sq
    (A := MvPolynomial.C (Real.sqrt lambda) * (X 2 : MvPolynomial (Fin 3) ℝ) * q)
    (B := 0) (C := 0) (D := 0) ?_
  have hC : MvPolynomial.C lambda =
      (MvPolynomial.C (Real.sqrt lambda) : MvPolynomial (Fin 3) ℝ) ^ 2 := by
    rw [← MvPolynomial.C_pow, Real.sq_sqrt hLam]
  rw [hC]
  ring

/-- A square multiplied by `lambda*z^2*(x^2+y^2+z^2)` is SOS for nonnegative `lambda`. -/
theorem IsSOS.lambda_z_sq_sphereSq_mul_square {lambda : ℝ} (hLam : 0 ≤ lambda)
    (q : MvPolynomial (Fin 3) ℝ) :
    IsSOS (MvPolynomial.C lambda * (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 * sphereSq * q ^ 2) := by
  refine IsSOS_of_four_sq
    (A := MvPolynomial.C (Real.sqrt lambda) * (X 2 : MvPolynomial (Fin 3) ℝ) *
      (X 0 : MvPolynomial (Fin 3) ℝ) * q)
    (B := MvPolynomial.C (Real.sqrt lambda) * (X 2 : MvPolynomial (Fin 3) ℝ) *
      (X 1 : MvPolynomial (Fin 3) ℝ) * q)
    (C := MvPolynomial.C (Real.sqrt lambda) * (X 2 : MvPolynomial (Fin 3) ℝ) *
      (X 2 : MvPolynomial (Fin 3) ℝ) * q)
    (D := 0) ?_
  unfold sphereSq
  have hC : MvPolynomial.C lambda =
      (MvPolynomial.C (Real.sqrt lambda) : MvPolynomial (Fin 3) ℝ) ^ 2 := by
    rw [← MvPolynomial.C_pow, Real.sq_sqrt hLam]
  rw [hC]
  ring

/-- Symmetrizing an SOS witness under `z ↦ -z` preserves the represented invariant form. -/
theorem IsSOS.exists_z_reflection_symmetrized_witness {p : MvPolynomial (Fin 3) ℝ}
    (hp : IsSOS p) (hinv : zReflect3 p = p) :
    ∃ M : ℕ, ∃ Q : Fin M → MvPolynomial (Fin 3) ℝ,
      p = ∑ i : Fin M, (Q i) ^ 2 := by
  obtain ⟨N, H, hH⟩ := hp
  let c : MvPolynomial (Fin 3) ℝ := MvPolynomial.C ((2 : ℝ)⁻¹)
  refine ⟨N + N, Fin.append (fun i : Fin N => c * (H i + zReflect3 (H i)))
    (fun i : Fin N => c * (H i - zReflect3 (H i))), ?_⟩
  have hmap : zReflect3 p = ∑ i : Fin N, (zReflect3 (H i)) ^ 2 := by
    rw [hH]
    simp only [map_sum, map_pow]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [show (∑ i : Fin N, (c * (H i + zReflect3 (H i))) ^ 2) =
      c ^ 2 * ∑ i : Fin N, (H i + zReflect3 (H i)) ^ 2 by
      simp_rw [mul_pow]
      rw [Finset.mul_sum]]
  rw [show (∑ i : Fin N, (c * (H i - zReflect3 (H i))) ^ 2) =
      c ^ 2 * ∑ i : Fin N, (H i - zReflect3 (H i)) ^ 2 by
      simp_rw [mul_pow]
      rw [Finset.mul_sum]]
  have hc_sq : c ^ 2 = MvPolynomial.C ((4 : ℝ)⁻¹) := by
    dsimp [c]
    rw [← MvPolynomial.C_pow]
    congr 1
    norm_num [inv_pow]
  rw [hc_sq]
  have hcombine :
      MvPolynomial.C ((4 : ℝ)⁻¹) * (∑ i : Fin N, (H i + zReflect3 (H i)) ^ 2) +
        MvPolynomial.C ((4 : ℝ)⁻¹) * (∑ i : Fin N, (H i - zReflect3 (H i)) ^ 2) =
      MvPolynomial.C ((4 : ℝ)⁻¹) *
        (∑ i : Fin N, ((H i + zReflect3 (H i)) ^ 2 + (H i - zReflect3 (H i)) ^ 2)) := by
    rw [Finset.sum_add_distrib, mul_add]
  rw [hcombine]
  have hpair :
      (∑ i : Fin N, ((H i + zReflect3 (H i)) ^ 2 + (H i - zReflect3 (H i)) ^ 2)) =
        2 * ((∑ i : Fin N, (H i) ^ 2) + ∑ i : Fin N, (zReflect3 (H i)) ^ 2) := by
    calc
      (∑ i : Fin N, ((H i + zReflect3 (H i)) ^ 2 + (H i - zReflect3 (H i)) ^ 2))
          = ∑ i : Fin N, (2 * (H i) ^ 2 + 2 * (zReflect3 (H i)) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 2 * ((∑ i : Fin N, (H i) ^ 2) + ∑ i : Fin N, (zReflect3 (H i)) ^ 2) := by
            rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [hpair]
  rw [← hH, ← hmap, hinv]
  rw [show (2 : MvPolynomial (Fin 3) ℝ) * (p + p) =
      (4 : MvPolynomial (Fin 3) ℝ) * p by ring]
  rw [show (4 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (4 : ℝ) from
    (MvPolynomial.C_eq_coe_nat 4).symm]
  rw [show MvPolynomial.C ((4 : ℝ)⁻¹) * (MvPolynomial.C (4 : ℝ) * p) =
      (MvPolynomial.C ((4 : ℝ)⁻¹) * MvPolynomial.C (4 : ℝ)) * p by ring]
  rw [← MvPolynomial.C_mul]
  norm_num

/-- Symmetrizing an invariant SOS witness under `z ↦ -z` separates every square root into
its reflection-invariant and reflection-anti-invariant parts. -/
theorem IsSOS.exists_z_reflection_even_odd_witness {p : MvPolynomial (Fin 3) ℝ}
    (hp : IsSOS p) (hinv : zReflect3 p = p) :
    ∃ N : ℕ, ∃ A B : Fin N → MvPolynomial (Fin 3) ℝ,
      p = (∑ i : Fin N, (A i) ^ 2) + ∑ i : Fin N, (B i) ^ 2 ∧
      (∀ i : Fin N, zReflect3 (A i) = A i) ∧
      (∀ i : Fin N, zReflect3 (B i) = -B i) := by
  obtain ⟨N, H, hH⟩ := hp
  let c : MvPolynomial (Fin 3) ℝ := MvPolynomial.C ((2 : ℝ)⁻¹)
  let A : Fin N → MvPolynomial (Fin 3) ℝ := fun i => c * (H i + zReflect3 (H i))
  let B : Fin N → MvPolynomial (Fin 3) ℝ := fun i => c * (H i - zReflect3 (H i))
  refine ⟨N, A, B, ?_, ?_, ?_⟩
  · have hmap : zReflect3 p = ∑ i : Fin N, (zReflect3 (H i)) ^ 2 := by
      rw [hH]
      simp only [map_sum, map_pow]
    dsimp [A, B, c]
    rw [show (∑ i : Fin N,
          (MvPolynomial.C ((2 : ℝ)⁻¹) * (H i + zReflect3 (H i))) ^ 2) =
        MvPolynomial.C ((4 : ℝ)⁻¹) *
          ∑ i : Fin N, (H i + zReflect3 (H i)) ^ 2 by
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
        rw [← MvPolynomial.C_pow]
        norm_num [inv_pow]]
    rw [show (∑ i : Fin N,
          (MvPolynomial.C ((2 : ℝ)⁻¹) * (H i - zReflect3 (H i))) ^ 2) =
        MvPolynomial.C ((4 : ℝ)⁻¹) *
          ∑ i : Fin N, (H i - zReflect3 (H i)) ^ 2 by
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
        rw [← MvPolynomial.C_pow]
        norm_num [inv_pow]]
    rw [show MvPolynomial.C ((4 : ℝ)⁻¹) *
          (∑ i : Fin N, (H i + zReflect3 (H i)) ^ 2) +
        MvPolynomial.C ((4 : ℝ)⁻¹) *
          (∑ i : Fin N, (H i - zReflect3 (H i)) ^ 2) =
        MvPolynomial.C ((4 : ℝ)⁻¹) *
          (∑ i : Fin N,
            ((H i + zReflect3 (H i)) ^ 2 + (H i - zReflect3 (H i)) ^ 2)) by
        rw [Finset.sum_add_distrib, mul_add]]
    rw [show (∑ i : Fin N,
          ((H i + zReflect3 (H i)) ^ 2 + (H i - zReflect3 (H i)) ^ 2)) =
        2 * ((∑ i : Fin N, (H i) ^ 2) + ∑ i : Fin N, (zReflect3 (H i)) ^ 2) by
        calc
          (∑ i : Fin N,
              ((H i + zReflect3 (H i)) ^ 2 + (H i - zReflect3 (H i)) ^ 2))
              = ∑ i : Fin N, (2 * (H i) ^ 2 + 2 * (zReflect3 (H i)) ^ 2) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
          _ = 2 * ((∑ i : Fin N, (H i) ^ 2) +
                ∑ i : Fin N, (zReflect3 (H i)) ^ 2) := by
                rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]]
    rw [← hH, ← hmap, hinv]
    rw [show (2 : MvPolynomial (Fin 3) ℝ) * (p + p) =
        (4 : MvPolynomial (Fin 3) ℝ) * p by ring]
    rw [show (4 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (4 : ℝ) from
      (MvPolynomial.C_eq_coe_nat 4).symm]
    rw [show MvPolynomial.C ((4 : ℝ)⁻¹) * (MvPolynomial.C (4 : ℝ) * p) =
        (MvPolynomial.C ((4 : ℝ)⁻¹) * MvPolynomial.C (4 : ℝ)) * p by ring]
    rw [← MvPolynomial.C_mul]
    norm_num
  · intro i
    dsimp [A, c]
    simp [zReflect3_involutive]
    ring_nf
  · intro i
    dsimp [B, c]
    simp [zReflect3_involutive]
    ring_nf

/-- Multiplication by a scalar constant does not increase total degree. -/
theorem totalDegree_C_mul_le {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  calc (MvPolynomial.C c * p).totalDegree
      ≤ (MvPolynomial.C c : MvPolynomial (Fin n) ℝ).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 0 + p.totalDegree := by simp [MvPolynomial.totalDegree_C]
    _ = p.totalDegree := Nat.zero_add p.totalDegree

/-- Substitution by polynomials of degree at most one does not increase total degree. -/
theorem totalDegree_aeval_le_of_linear {n m : ℕ}
    (f : Fin n → MvPolynomial (Fin m) ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial.coeff d p) *
        d.prod fun i k => f i ^ k).totalDegree
        ≤ (algebraMap ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial.coeff d p)).totalDegree +
            (d.prod fun i k => f i ^ k).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ = (d.prod fun i k => f i ^ k).totalDegree := by
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
          simp
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := by
          simp only [Finsupp.prod]
          exact MvPolynomial.totalDegree_finset_prod d.support _
    _ ≤ ∑ i ∈ d.support, d i := by
          apply Finset.sum_le_sum
          intro i _
          calc
            (f i ^ d i).totalDegree ≤ d i * (f i).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hf i)
            _ = d i := Nat.mul_one (d i)
    _ = d.sum (fun _ e => e) := by rfl
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hd

/-- Substitution by polynomials of degree at most two at most doubles total degree. -/
theorem totalDegree_aeval_le_of_quadratic {n m : ℕ}
    (f : Fin n → MvPolynomial (Fin m) ℝ) (hf : ∀ i, (f i).totalDegree ≤ 2)
    (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ 2 * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial.coeff d p) *
        d.prod fun i k => f i ^ k).totalDegree
        ≤ (algebraMap ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial.coeff d p)).totalDegree +
            (d.prod fun i k => f i ^ k).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ = (d.prod fun i k => f i ^ k).totalDegree := by
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
          simp
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := by
          simp only [Finsupp.prod]
          exact MvPolynomial.totalDegree_finset_prod d.support _
    _ ≤ ∑ i ∈ d.support, 2 * d i := by
          apply Finset.sum_le_sum
          intro i _
          calc
            (f i ^ d i).totalDegree ≤ d i * (f i).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ ≤ d i * 2 := Nat.mul_le_mul_left (d i) (hf i)
            _ = 2 * d i := by omega
    _ = 2 * d.sum (fun _ e => e) := by
          simp only [Finsupp.sum]
          rw [Finset.mul_sum]
    _ ≤ 2 * p.totalDegree :=
          Nat.mul_le_mul_left 2 (Finset.le_sup (f := fun s => s.sum fun _ e => e) hd)

/-- Reflection in the homogenizing variable does not increase total degree. -/
theorem zReflect3_totalDegree_le (p : MvPolynomial (Fin 3) ℝ) :
    (zReflect3 p).totalDegree ≤ p.totalDegree := by
  unfold zReflect3
  apply totalDegree_aeval_le_of_linear
  intro i
  fin_cases i <;> simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]

-- Omit unrelated Robinson examples; only degree and reflection lemmas are needed.
/-- The homogeneous ball generator is homogeneous of degree two. -/
theorem HomBallGenerator_isHomogeneous (lambda : ℝ) :
    (HomBallGenerator lambda).IsHomogeneous 2 := by
  unfold HomBallGenerator
  exact (((MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) 2).C_mul lambda).sub
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) 2)).sub
    (MvPolynomial.isHomogeneous_X_pow (1 : Fin 3) 2)

/-- Substitute the source variable `t = z^2` by the homogeneous ball generator
`lambda*w^2 - x^2 - y^2`. -/
def homBallSourceSubst (lambda : ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval
    ![(X 0 : MvPolynomial (Fin 3) ℝ), X 1, HomBallGenerator lambda]

/-- Weighted source degree for polynomials in `(x,y,t)`, where `x,y` have weight one
and the source variable `t` has weight two. -/
def sourceWeightedDegree3 (p : MvPolynomial (Fin 3) ℝ) : ℕ :=
  p.support.sup fun d => ∑ i ∈ d.support, d i * (![1, 1, 2] i)

/-- Square-substitution cannot lower the weighted source degree: its support is an
injective image and each monomial's weighted source degree becomes ordinary degree. -/
theorem sourceWeightedDegree3_le_zSquareSubst3_totalDegree
    (p : MvPolynomial (Fin 3) ℝ) :
    sourceWeightedDegree3 p ≤ (zSquareSubst3 p).totalDegree := by
  classical
  unfold sourceWeightedDegree3 MvPolynomial.totalDegree
  apply Finset.sup_le
  intro d hd
  rw [sourceWeight3_eq_zSquareExp3_sum d]
  have hdimg : zSquareExp3AddMonoidHom d ∈ (zSquareSubst3 p).support := by
    rw [zSquareSubst3_support]
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  exact Finset.le_sup (s := (zSquareSubst3 p).support)
    (f := fun d => d.sum fun _ e => e) hdimg

/-- The source weighted degree plus the explicit odd `z` factor is the ordinary degree
of the corresponding monomial in `X 2 * zSquareSubst3 p`. -/
theorem sourceWeight3_add_one_eq_X_two_mul_zSquareExp3_sum (d : Fin 3 →₀ ℕ) :
    (∑ i ∈ d.support, d i * (![1, 1, 2] i)) + 1 =
      (Finsupp.single (2 : Fin 3) 1 + zSquareExp3AddMonoidHom d).sum (fun _ e => e) := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  rw [Finset.sum_subset (s₁ := d.support) (s₂ := Finset.univ)]
  · rw [Fin.sum_univ_three]
    conv_rhs => rw [Fin.sum_univ_three]
    simp [zSquareExp3AddMonoidHom]
    omega
  · intro i _
    exact Finset.mem_univ i
  · intro i _ hi
    have hzero : d i = 0 := by simpa [Finsupp.mem_support_iff] using hi
    rw [hzero]
    simp

/-- If `X 2 * zSquareSubst3 p` has degree at most `r + 1`, then the source preimage
has weighted degree at most `r`. This is the degree drop for the odd reflected roots. -/
theorem sourceWeightedDegree3_le_of_X_two_mul_zSquareSubst3_totalDegree_le
    {p : MvPolynomial (Fin 3) ℝ} {r : ℕ}
    (hdeg : ((X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 p).totalDegree ≤ r + 1) :
    sourceWeightedDegree3 p ≤ r := by
  classical
  unfold sourceWeightedDegree3 MvPolynomial.totalDegree at *
  apply Finset.sup_le
  intro d hd
  have hdimg0 : zSquareExp3AddMonoidHom d ∈ (zSquareSubst3 p).support := by
    rw [zSquareSubst3_support]
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hdimg : Finsupp.single (2 : Fin 3) 1 + zSquareExp3AddMonoidHom d ∈
      ((X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 p).support := by
    rw [MvPolynomial.support_X_mul]
    exact Finset.mem_map.mpr ⟨zSquareExp3AddMonoidHom d, hdimg0, rfl⟩
  have hle := Finset.le_sup
    (s := ((X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 p).support)
    (f := fun d => d.sum fun _ e => e) hdimg
  have hle' : (∑ i ∈ d.support, d i * (![1, 1, 2] i)) + 1 ≤
      ((X 2 : MvPolynomial (Fin 3) ℝ) * zSquareSubst3 p).support.sup
        (fun d => d.sum fun _ e => e) := by
    simpa [sourceWeight3_add_one_eq_X_two_mul_zSquareExp3_sum d] using hle
  omega

/-- The ball-source substitution is controlled by the weighted source degree. -/
theorem homBallSourceSubst_totalDegree_le_weighted
    (lambda : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    (homBallSourceSubst lambda p).totalDegree ≤ sourceWeightedDegree3 p := by
  classical
  unfold homBallSourceSubst
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap ℝ (MvPolynomial (Fin 3) ℝ) (MvPolynomial.coeff d p) *
        d.prod (fun i k => (![X 0, X 1, HomBallGenerator lambda] i) ^ k)).totalDegree
        ≤ (algebraMap ℝ (MvPolynomial (Fin 3) ℝ) (MvPolynomial.coeff d p)).totalDegree +
            (d.prod (fun i k => (![X 0, X 1, HomBallGenerator lambda] i) ^ k)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ =
        (d.prod (fun i k => (![X 0, X 1, HomBallGenerator lambda] i) ^ k)).totalDegree := by
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
          simp
    _ ≤ ∑ i ∈ d.support,
          ((![X 0, X 1, HomBallGenerator lambda] i : MvPolynomial (Fin 3) ℝ) ^
                d i).totalDegree := by
          simp only [Finsupp.prod]
          exact MvPolynomial.totalDegree_finset_prod d.support _
    _ ≤ ∑ i ∈ d.support, d i * (![1, 1, 2] i) := by
          apply Finset.sum_le_sum
          intro i _
          calc
            ((![X 0, X 1, HomBallGenerator lambda] i : MvPolynomial (Fin 3) ℝ) ^
                d i).totalDegree
                ≤ d i *
                  (![X 0, X 1, HomBallGenerator lambda] i : MvPolynomial (Fin 3) ℝ).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ ≤ d i * (![1, 1, 2] i) := by
              apply Nat.mul_le_mul_left
              fin_cases i
              · simp [MvPolynomial.totalDegree_X]
              · simp [MvPolynomial.totalDegree_X]
              · exact (HomBallGenerator_isHomogeneous lambda).totalDegree_le
    _ ≤ sourceWeightedDegree3 p := by
          unfold sourceWeightedDegree3
          exact Finset.le_sup
            (s := p.support) (f := fun d => ∑ i ∈ d.support, d i * (![1, 1, 2] i)) hd

end ScaledRobinson
end OptimalConvergenceRates

end
end
