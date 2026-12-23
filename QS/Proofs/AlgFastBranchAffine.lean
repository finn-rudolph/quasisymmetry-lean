module

public import QS.Proofs.AlgFastBranchRates
public import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! Restrict a derivation to an affine subalgebra and choose a complex
point in a given proper fibre. We only use valuations for existence
and comparisons, never as differential rings. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K}

def restrictD (D : Derivation ℂ K K) (R : Subalgebra ℂ K) (h : ∀ x ∈ R, D x ∈ R) :
    Derivation ℂ R R where
  toFun x := ⟨D x,h x x.property⟩
  map_add' x y := Subtype.ext (map_add D x.val y.val)
  map_smul' c x := Subtype.ext (D.map_smul c x.val)
  map_one_eq_zero' := Subtype.ext (D.map_one_eq_zero)
  leibniz' x y := Subtype.ext (by
    change D (x.val*y.val) = x.val * D y.val + y.val * D x.val
    rw [D.leibniz,smul_eq_mul,smul_eq_mul])

theorem on_generators (D : Derivation ℂ K K) {S : Set K}
    (hg : R = Algebra.adjoin ℂ S) (h : ∀ x ∈ S, D x ∈ R) : ∀ x ∈ R, D x ∈ R := by
  subst R
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | mul _ _ hx hy ih jh =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx jh) (mul_mem hy ih)

theorem zero_on_generators {S : Set K} (hg : R = Algebra.adjoin ℂ S)
    (δ : Derivation ℂ R R) (χ : R →ₐ[ℂ] ℂ)
    (h : ∀ x : R, x.val ∈ S → χ (δ x) = 0) : ∀ x, χ (δ x) = 0 := by
  have hh : ∀ (x : K) (hx : x ∈ R), χ (δ ⟨x,hx⟩) = 0 := by
    subst R
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact h _ hx
    | algebraMap c =>
      change χ (δ (algebraMap ℂ _ c)) = 0
      rw [δ.map_algebraMap, map_zero]
    | add x y hx hy ih jh =>
      change χ (δ (⟨x,hx⟩+⟨y,hy⟩)) = 0
      rw [map_add,map_add,ih,jh,add_zero]
    | mul x y hx hy ih jh =>
      change χ (δ (⟨x,hx⟩*⟨y,hy⟩)) = 0
      rw [δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,ih,jh,mul_zero,mul_zero,
        add_zero]
  exact fun x => hh x x.property

theorem point {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (I : Ideal A) (h : I ≠ ⊤) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ x ∈ I, χ x = 0 := by
  obtain ⟨M,hM,hle⟩ := I.exists_le_maximal h
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
  let φ : A ⧸ M →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ ℂ M),fun x hx => ?_⟩
  change φ (Ideal.Quotient.mk M x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx),map_zero]

theorem point_of_small [Algebra.FiniteType ℂ R]
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hv : ∀ y ∈ R, v y ≤ 1) : ∃ χ : R →ₐ[ℂ] ℂ, ∀ x : R, v x.val < 1 → χ x = 0 := by
  let I : Ideal R := {
    carrier := {x | v x.val < 1}
    zero_mem' := by change v 0 < 1; simp
    add_mem' := fun hx hy => v.map_add_lt hx hy
    smul_mem' := fun a b hb => by
      change v (a.val*b.val) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hv _ a.property)) hb }
  have hi : I ≠ ⊤ := by
    intro ht
    have hh : v 1 < 1 := (show (1:R) ∈ I by rw [ht]; exact Submodule.mem_top)
    rw [map_one] at hh
    exact lt_irrefl _ hh
  exact point I hi

theorem over_zero {x : K} (ht : Transcendental ℂ x) :
    ∃ V : ValuationSubring K, (∀ c : ℂ, V.valuation (algebraMap ℂ K c) ≤ 1) ∧
      V.valuation x < 1 := by
  let R := Algebra.adjoin ℂ {x}
  let t : R := ⟨x, Algebra.subset_adjoin rfl⟩
  have ht' : ¬ IsUnit t := by
    intro h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
    have hh : u.val ∈ Algebra.adjoin ℂ {x} := u.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hh
    obtain ⟨p,hp⟩ := hh
    change Polynomial.aeval x p = u.val at hp
    have he : Polynomial.X * p = 1 := by
      apply transcendental_iff_injective.mp ht
      rw [map_mul, Polynomial.aeval_X, hp, map_one]
      exact congrArg Subtype.val hu
    have := congrArg (Polynomial.eval 0) he
    simp at this
  obtain ⟨V,hV,hI⟩ := (Ideal.span ({t} : Set R.toSubring)).image_subset_nonunits_valuationSubring
    (mt Ideal.span_singleton_eq_top.mp ht')
  exact ⟨V,fun c => (V.valuation_le_one_iff _).mpr (hV (R.algebraMap_mem c)),
    V.mem_nonunits_iff.mp (hI ⟨t,Ideal.subset_span rfl,rfl⟩)⟩

theorem bounded_generators {S : Set K} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (hc : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1)
    (h : ∀ x ∈ S, v x ≤ 1) : ∀ x ∈ Algebra.adjoin ℂ S, v x ≤ 1 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact hc c
  | add _ _ _ _ ih jh => exact v.map_add_le ih jh
  | mul _ _ _ _ ih jh => rw [map_mul]; exact (mul_le_of_le_one_left zero_le ih).trans jh

end

end QS.ParticularAlg.Fast.Branch
