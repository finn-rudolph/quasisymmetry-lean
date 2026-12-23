module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extending a `ℚ`-valued order along an algebraic extension

* `IsOrder.valuationSubring`: the valuation subring `{f | f = 0 ∨ ord f ≥ 0}` of an order.
* `exists_isOrder_extend`: let `φ : M →+* K` be a homomorphism of fields such that every element
  of `K` is a root of a nonzero polynomial over `M` (via `φ`). Every order `ordM` of `M` extends
  to an order `ord` of `K`: `ord (φ a) = ordM a` for `a ≠ 0`.

Proof (Chevalley, and control of the value group). A valuation subring `A` of `K` dominates
the valuation ring `O = {ordM ≥ 0}` of `M` (`IsLocalRing.exists_factor_valuationRing`);
domination gives `A ∩ φ M = φ O`, so the valuation `v` of `A` compares images of `M` as `ordM`
does. Each nonzero `x` algebraic over `M` has `v x ^ n = v (φ r)` for some `n ≥ 1`, `r ∈ M`
(two terms of its minimal polynomial tie,
`Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`); put `ord x = ordM r / n`. This
does not depend on the choice of `(n, r)`, is additive on products and reverses the order of
`v`, which gives the ultrametric inequality. The value group of `ord` lies in the divisible
hull `ℚ` of the value group of `ordM`.
-/

public section

namespace QS.MomentField

open Polynomial

variable {K : Type*} [Field K]

namespace IsOrder

variable {ord : K → ℚ}

/-- The valuation subring of an order: `0` and the elements of order `≥ 0`. -/
def valuationSubring (ho : IsOrder ord) : ValuationSubring K where
  carrier := {a | OrdGe ord a 0}
  mul_mem' {a b} ha hb := by
    have := ho.ge_mul ha hb
    rwa [add_zero] at this
  one_mem' := Or.inr (by rw [ho.one])
  add_mem' {a b} ha hb := ho.ge_add ha hb
  zero_mem' := Or.inl rfl
  neg_mem' {a} ha := ho.ge_neg ha
  mem_or_inv_mem' a := by
    by_cases ha : a = 0
    · exact Or.inl (Or.inl ha)
    rcases le_total 0 (ord a) with h | h
    · exact Or.inl (Or.inr h)
    · refine Or.inr (Or.inr ?_)
      rw [ho.inv ha]
      linarith

theorem mem_valuationSubring (ho : IsOrder ord) {a : K} :
    a ∈ ho.valuationSubring ↔ OrdGe ord a 0 := Iff.rfl

/-- An element of positive order is not a unit of the valuation subring. -/
theorem not_isUnit_of_pos (ho : IsOrder ord) {a : K} (ha : a ∈ ho.valuationSubring)
    (ha0 : a ≠ 0) (hpos : 0 < ord a) : ¬IsUnit (⟨a, ha⟩ : ho.valuationSubring) := by
  intro hu
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hc' : a * (c : K) = 1 := congrArg Subtype.val hc
  have hc0 : (c : K) ≠ 0 := right_ne_zero_of_mul_eq_one hc'
  have h := ho.mul a c ha0 hc0
  rw [hc', ho.one] at h
  rcases c.2 with h0 | h0
  · exact hc0 h0
  · linarith

end IsOrder

/-- **An order from a valuation subring with controlled values.** Let `φ : M →+* K` be a
homomorphism of fields, `ordM` an order of `M` and `A` a valuation subring of `K` with valuation
`v`, such that `φ a ∈ A ↔ ordM a ≥ 0` for `a ≠ 0` (`A` dominates `{ordM ≥ 0}`), and such that
every `v x` has a positive power in `v (φ M)`. Then `x ↦ ordM r / n`, for any `v x ^ n = v (φ r)`,
`n > 0`, is an order of `K` extending `ordM`. -/
theorem exists_isOrder_of_valuationSubring {M : Type*} [Field M] (φ : M →+* K) {ordM : M → ℚ}
    (hoM : IsOrder ordM) (A : ValuationSubring K)
    (hmem : ∀ a : M, a ≠ 0 → (φ a ∈ A ↔ 0 ≤ ordM a))
    (hpow : ∀ x : K, ∃ n : ℕ, ∃ r : M, 0 < n ∧ A.valuation x ^ n = A.valuation (φ r)) :
    ∃ ord : K → ℚ, IsOrder ord ∧ ∀ a : M, a ≠ 0 → ord (φ a) = ordM a := by
  have hφ0 : ∀ a : M, a ≠ 0 → φ a ≠ 0 := fun a ha => (map_ne_zero φ).mpr ha
  set v := A.valuation
  have hvne : ∀ x : K, x ≠ 0 → v x ≠ 0 := fun x hx => v.ne_zero_iff.mpr hx
  -- `v` compares images of `M` as `ordM` does
  have hcmp : ∀ a b : M, a ≠ 0 → b ≠ 0 → (v (φ a) ≤ v (φ b) ↔ ordM b ≤ ordM a) := by
    intro a b ha hb
    have hvb : 0 < v (φ b) := zero_lt_iff.mpr (hvne _ (hφ0 b hb))
    rw [← div_le_one₀ hvb, ← map_div₀ v, ← map_div₀ φ, A.valuation_le_one_iff,
      hmem _ (div_ne_zero ha hb), hoM.div ha hb]
    constructor <;> intro h <;> linarith
  choose n r hn hr using hpow
  have hr0 : ∀ x : K, x ≠ 0 → r x ≠ 0 := by
    intro x hx h0
    have h := hr x
    rw [h0, map_zero, map_zero] at h
    exact hvne x hx ((pow_eq_zero_iff (hn x).ne').mp h)
  have hnq : ∀ x : K, (0 : ℚ) < n x := fun x => by exact_mod_cast hn x
  -- independence of the choice of `(n, r)`
  have hD : ∀ x : K, x ≠ 0 → ∀ (m : ℕ) (s : M), 0 < m → v x ^ m = v (φ s) →
      ordM (r x) / n x = ordM s / m := by
    intro x hx m s hm hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hs
      exact hvne x hx ((pow_eq_zero_iff hm.ne').mp hs)
    have e : v (φ (r x ^ m)) = v (φ (s ^ n x)) := by
      rw [map_pow, map_pow, map_pow, map_pow, ← hr x, ← hs, ← pow_mul, ← pow_mul, mul_comm]
    have h1 := (hcmp _ _ (pow_ne_zero _ (hr0 x hx)) (pow_ne_zero _ hs0)).mp e.le
    have h2 := (hcmp _ _ (pow_ne_zero _ hs0) (pow_ne_zero _ (hr0 x hx))).mp e.ge
    rw [hoM.pow (hr0 x hx), hoM.pow hs0] at h1 h2
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    rw [div_eq_div_iff (hnq x).ne' hmq.ne']
    linarith
  -- `ord` reverses the order of `v`
  have hmono : ∀ x y : K, x ≠ 0 → y ≠ 0 → v x ≤ v y →
      ordM (r y) / n y ≤ ordM (r x) / n x := by
    intro x y hx hy hxy
    have e : v (φ (r x ^ n y)) ≤ v (φ (r y ^ n x)) := by
      rw [map_pow, map_pow, map_pow, map_pow, ← hr x, ← hr y, ← pow_mul, ← pow_mul,
        mul_comm (n y)]
      exact pow_le_pow_left₀ zero_le hxy _
    have h1 := (hcmp _ _ (pow_ne_zero _ (hr0 x hx)) (pow_ne_zero _ (hr0 y hy))).mp e
    rw [hoM.pow (hr0 x hx), hoM.pow (hr0 y hy)] at h1
    rw [div_le_div_iff₀ (hnq y) (hnq x)]
    linarith
  refine ⟨fun x => ordM (r x) / n x, ⟨?_, ?_⟩, ?_⟩
  · intro x y hx hy
    have e : v (x * y) ^ (n x * n y) = v (φ (r x ^ n y * r y ^ n x)) := by
      simp only [map_mul, map_pow, mul_pow]
      rw [← hr x, ← hr y, ← pow_mul, ← pow_mul, mul_comm (n y) (n x)]
    show ordM (r (x * y)) / n (x * y) = ordM (r x) / n x + ordM (r y) / n y
    rw [hD (x * y) (mul_ne_zero hx hy) _ _ (Nat.mul_pos (hn x) (hn y)) e,
      hoM.mul _ _ (pow_ne_zero _ (hr0 x hx)) (pow_ne_zero _ (hr0 y hy)), hoM.pow (hr0 x hx),
      hoM.pow (hr0 y hy)]
    have := (hnq x).ne'
    have := (hnq y).ne'
    push_cast
    field_simp
  · intro x y hx hy hxy
    show min (ordM (r x) / n x) (ordM (r y) / n y) ≤ ordM (r (x + y)) / n (x + y)
    rcases le_max_iff.mp (v.map_add x y) with h | h
    · exact (min_le_left _ _).trans (hmono _ _ hxy hx h)
    · exact (min_le_right _ _).trans (hmono _ _ hxy hy h)
  · intro a ha
    show ordM (r (φ a)) / n (φ a) = ordM a
    rw [hD (φ a) (hφ0 a ha) 1 a one_pos (pow_one _)]
    simp

/-- **Extension of an order along an algebraic extension.** If every element of `K` is a root
of a nonzero polynomial over `M` (via the field homomorphism `φ`), every order `ordM` of `M`
extends to an order of `K`. -/
theorem exists_isOrder_extend {M : Type*} [Field M] (φ : M →+* K) {ordM : M → ℚ}
    (hoM : IsOrder ordM) (halg : ∀ x : K, ∃ p : M[X], p ≠ 0 ∧ p.eval₂ φ x = 0) :
    ∃ ord : K → ℚ, IsOrder ord ∧ ∀ a : M, a ≠ 0 → ord (φ a) = ordM a := by
  set O := hoM.valuationSubring
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (φ.comp O.subtype)
  have hφ0 : ∀ a : M, a ≠ 0 → φ a ≠ 0 := fun a ha => (map_ne_zero φ).mpr ha
  refine exists_isOrder_of_valuationSubring φ hoM A ?_ ?_
  -- domination: `φ a ∈ A` iff `ordM a ≥ 0`
  · intro a ha
    refine ⟨fun hφa => ?_, fun h => hA ⟨a, Or.inr h⟩⟩
    by_contra hneg
    push Not at hneg
    have hb : a⁻¹ ∈ O := Or.inr (by rw [hoM.inv ha]; linarith)
    have hu : IsUnit ((φ.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hb⟩) := by
      refine IsUnit.of_mul_eq_one ⟨φ a, hφa⟩ ?_
      apply Subtype.ext
      simp [map_inv₀, inv_mul_cancel₀ (hφ0 a ha)]
    exact hoM.not_isUnit_of_pos hb (inv_ne_zero ha) (by rw [hoM.inv ha]; linarith)
      (hloc.map_nonunit _ hu)
  -- the power relation of algebraic elements
  · intro x
    let _ : Algebra M K := φ.toAlgebra
    obtain ⟨p, hp, hpx⟩ := halg x
    obtain ⟨n, r, hn, -, h⟩ :=
      A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (K := M)
        ⟨p, hp, by rwa [aeval_def]⟩
    exact ⟨n, r, hn, h⟩

end QS.MomentField
