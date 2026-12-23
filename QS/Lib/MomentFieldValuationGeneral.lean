module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
import QS.Lib.MomentFieldValuationExtend
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.Linarith

/-!
# Extending a `ℚ`-valued order to an arbitrary extension field

* `exists_isOrder_extend_general`: for any homomorphism of fields `φ : M →+* K`, every order of
  `M` extends to an order of `K` (values in `ℚ`).

Proof. Let `B` be a transcendence basis of `K/M`, `O = {ordM ≥ 0}` with residue field `κ`, and
`I` the kernel of `O[B] → κ[B]`, a prime since `κ[B]` is a domain. A polynomial outside `I` (one
coefficient a unit of `O`) maps to a nonzero element of `K` (algebraic independence), so
`O[B] → K` factors through the local ring `O[B]_I`, and a valuation subring `A` of `K` dominates
it (Chevalley, `IsLocalRing.exists_factor_valuationRing`). Its valuation `v` is `1` on the images
of polynomials outside `I`: dividing a nonzero `q ∈ M[B]` by a coefficient `c` of least order
gives `v (q(B)) = v (φ c)` (the Gauss content, without Gauss's lemma: `κ[B]` is a domain).
Hence `v M(B)ˣ = v Mˣ`, and since `K` is algebraic over `M(B)`, every `v x` has a power in
`v Mˣ`; `exists_isOrder_of_valuationSubring` gives the order. This is the Gauss extension over
`B` followed by an algebraic extension, in one step.
-/

public section

namespace QS.MomentField

variable {K : Type*} [Field K]

/-- **Chevalley for a localized polynomial ring.** Let `O` be a local ring with residue field
`κ`, `g : O →+* K` and `x : B → K` such that every polynomial in `O[B]` outside the prime
`I = ker(O[B] → κ[B])` has a nonzero value at `x`. Then some valuation subring `A` of `K` contains
all values, has valuation `1` on the values of polynomials outside `I`, and `< 1` on
`g (maximal ideal of O)`: `A` dominates the local ring `O[B]_I`. -/
theorem exists_valuationSubring_mvPolynomial {O : Type*} [CommRing O] [IsLocalRing O] {B : Type*}
    (g : O →+* K) (x : B → K)
    (h0 : ∀ P : MvPolynomial B O, P ∉ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O)) →
      MvPolynomial.eval₂ g x P ≠ 0) :
    ∃ A : ValuationSubring K, (∀ P, MvPolynomial.eval₂ g x P ∈ A) ∧
      (∀ P, P ∉ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O)) →
        A.valuation (MvPolynomial.eval₂ g x P) = 1) ∧
      (∀ o ∈ IsLocalRing.maximalIdeal O, A.valuation (g o) < 1) := by
  set I := RingHom.ker (MvPolynomial.map (σ := B) (IsLocalRing.residue O))
  -- `I` is prime since `κ[B]` is a domain (not inferred for the abbreviation `I`)
  let _ : I.IsPrime := RingHom.ker_isPrime _
  have hunit : ∀ y : I.primeCompl, IsUnit (MvPolynomial.eval₂Hom g x y) :=
    fun y => (h0 y y.2).isUnit
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime I) hunit)
  have hf : ∀ P, IsLocalization.lift (S := Localization.AtPrime I) hunit
      (algebraMap _ (Localization.AtPrime I) P) = MvPolynomial.eval₂ g x P :=
    IsLocalization.lift_eq hunit
  refine ⟨A, fun P => ?_, fun P hP => ?_, fun o ho => ?_⟩
  · have h := hA (algebraMap _ (Localization.AtPrime I) P)
    rwa [hf] at h
  · have hu : IsUnit (algebraMap _ (Localization.AtPrime I) P) :=
      IsLocalization.map_units _ (⟨P, hP⟩ : I.primeCompl)
    have h := (A.valuation_eq_one_iff _).mp (hu.map
      ((IsLocalization.lift (S := Localization.AtPrime I) hunit).codRestrict A.toSubring hA))
    rwa [RingHom.codRestrict_apply, hf] at h
  · have hoI : MvPolynomial.C o ∈ I := by
      rw [RingHom.mem_ker, MvPolynomial.map_C, MvPolynomial.C_eq_zero,
        IsLocalRing.residue_eq_zero_iff]
      exact ho
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime I) I
      (MvPolynomial.C o)).mpr hoI
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmax
    have hn : ¬IsUnit ((IsLocalization.lift (S := Localization.AtPrime I) hunit).codRestrict
        A.toSubring hA (algebraMap _ (Localization.AtPrime I) (MvPolynomial.C o))) :=
      fun hu => hmax (hloc.map_nonunit _ hu)
    have h := (A.valuation_lt_one_iff _).mp ((IsLocalRing.mem_maximalIdeal _).mpr hn)
    rwa [RingHom.codRestrict_apply, hf, MvPolynomial.eval₂_C] at h

/-- **Extension of an order to any extension field.** Every order `ordM` of a field `M` extends
along any homomorphism of fields `φ : M →+* K` to an order of `K`. -/
theorem exists_isOrder_extend_general {M : Type*} [Field M] (φ : M →+* K) {ordM : M → ℚ}
    (hoM : IsOrder ordM) :
    ∃ ord : K → ℚ, IsOrder ord ∧ ∀ a : M, a ≠ 0 → ord (φ a) = ordM a := by
  let _ : Algebra M K := φ.toAlgebra
  obtain ⟨B, -, hB⟩ := exists_isTranscendenceBasis_superset (R := M) (s := (∅ : Set K))
    (by simpa using (algebraicIndependent_empty_iff M K).mpr φ.injective)
  set O := hoM.valuationSubring
  have hφ0 : ∀ a : M, a ≠ 0 → φ a ≠ 0 := fun a ha => (map_ne_zero φ).mpr ha
  have hΨ : ∀ P : MvPolynomial B O,
      MvPolynomial.eval₂ (φ.comp O.subtype) (fun b : B => (b : K)) P =
      MvPolynomial.aeval (fun b : B => (b : K)) (MvPolynomial.map O.subtype P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  obtain ⟨A, hA, hv1, hlt⟩ := exists_valuationSubring_mvPolynomial (φ.comp O.subtype)
    (fun b : B => (b : K)) (by
      intro P hP h0
      have hP0 : P ≠ 0 := by
        rintro rfl
        exact hP (RingHom.ker _).zero_mem
      have h := hB.1 (a₁ := MvPolynomial.map O.subtype P) (a₂ := 0)
        (by rw [map_zero, ← hΨ, h0])
      exact hP0 (MvPolynomial.map_injective _ Subtype.val_injective (h.trans (map_zero _).symm)))
  set v := A.valuation
  refine exists_isOrder_of_valuationSubring φ hoM A ?_ ?_
  -- domination: `φ a ∈ A` iff `ordM a ≥ 0`
  · intro a ha
    constructor
    · intro hφa
      by_contra hneg
      push Not at hneg
      have hb : a⁻¹ ∈ O := hoM.mem_valuationSubring.mpr (Or.inr (by rw [hoM.inv ha]; linarith))
      have hbm : (⟨a⁻¹, hb⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact hoM.not_isUnit_of_pos hb (inv_ne_zero ha) (by rw [hoM.inv ha]; linarith)
      have h1 := hlt _ hbm
      have h2 := (A.valuation_le_one_iff _).mpr hφa
      have h3 : v (φ a⁻¹) * v (φ a) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, map_one]
      have h4 : v (φ a⁻¹) * v (φ a) < 1 := mul_lt_one_of_lt_of_le h1 h2
      rw [h3] at h4
      exact lt_irrefl _ h4
    · intro h
      have h' := hA (MvPolynomial.C (⟨a, hoM.mem_valuationSubring.mpr (Or.inr h)⟩ : O))
      rwa [MvPolynomial.eval₂_C] at h'
  -- powers of values lie in `v (φ M)`
  · -- a nonzero polynomial over `M` has the value of a coefficient of least order
    have hpoly : ∀ q : MvPolynomial B M, q ≠ 0 →
        ∃ c : M, c ≠ 0 ∧ v (MvPolynomial.aeval (fun b : B => (b : K)) q) = v (φ c) := by
      intro q hq
      obtain ⟨m0, hm0, hmin⟩ := q.support.exists_min_image (fun m => ordM (q.coeff m))
        (MvPolynomial.support_nonempty.mpr hq)
      set c := q.coeff m0
      have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
      have hcoeffs : ((MvPolynomial.C c⁻¹ * q).coeffs : Set M) ⊆ Set.range O.subtype := by
        intro y hy
        obtain ⟨m, -, hym⟩ := MvPolynomial.mem_coeffs_iff.mp hy
        have hmem : (MvPolynomial.C c⁻¹ * q).coeff m ∈ O := by
          rw [hoM.mem_valuationSubring, MvPolynomial.coeff_C_mul]
          by_cases hqm : q.coeff m = 0
          · rw [hqm, mul_zero]
            exact Or.inl rfl
          · refine Or.inr ?_
            rw [hoM.mul _ _ (inv_ne_zero hc0) hqm, hoM.inv hc0]
            have := hmin m (MvPolynomial.mem_support_iff.mpr hqm)
            linarith
        exact ⟨⟨_, hmem⟩, hym.symm⟩
      obtain ⟨P, hP⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hcoeffs
      have hP1 : P.coeff m0 = 1 := by
        apply Subtype.ext
        have h := congrArg (fun p => p.coeff m0) hP
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0] at h
        exact h
      have hPI : P ∉ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O)) := by
        intro hPI
        have h := congrArg (fun p => p.coeff m0) (RingHom.mem_ker.mp hPI)
        rw [MvPolynomial.coeff_map, hP1, map_one, AddMonoidAlgebra.coeff_zero] at h
        exact one_ne_zero h
      refine ⟨c, hc0, ?_⟩
      have e : MvPolynomial.eval₂ (φ.comp O.subtype) (fun b : B => (b : K)) P =
          φ c⁻¹ * MvPolynomial.aeval (fun b : B => (b : K)) q := by
        rw [hΨ, hP, map_mul, MvPolynomial.aeval_C]
        rfl
      have h := hv1 P hPI
      rw [e, map_mul, map_inv₀ φ, map_inv₀ v] at h
      exact ((inv_mul_eq_one₀ ((v.ne_zero_iff).mpr (hφ0 c hc0))).mp h).symm
    intro y
    set E := IntermediateField.adjoin M (Set.range (fun b : B => (b : K)))
    have hy : IsAlgebraic E y :=
      IntermediateField.isAlgebraic_adjoin_iff.mpr (hB.isAlgebraic.isAlgebraic y)
    obtain ⟨n, e, hn, -, he⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hy
    obtain ⟨r1, hr1, r2, hr2, hdiv⟩ := IntermediateField.mem_adjoin_iff_div.mp e.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr1 hr2
    obtain ⟨q1, rfl⟩ := hr1
    obtain ⟨q2, rfl⟩ := hr2
    have he' : algebraMap E K e = MvPolynomial.aeval (fun b : B => (b : K)) q1 /
        MvPolynomial.aeval (fun b : B => (b : K)) q2 := hdiv
    by_cases hq1 : q1 = 0
    · refine ⟨n, 0, hn, ?_⟩
      rw [he, he', hq1]
      simp
    by_cases hq2 : q2 = 0
    · refine ⟨n, 0, hn, ?_⟩
      rw [he, he', hq2]
      simp
    obtain ⟨c1, -, h1⟩ := hpoly q1 hq1
    obtain ⟨c2, -, h2⟩ := hpoly q2 hq2
    refine ⟨n, c1 / c2, hn, ?_⟩
    rw [he, he', map_div₀, h1, h2, map_div₀ φ, map_div₀ v]

end QS.MomentField
