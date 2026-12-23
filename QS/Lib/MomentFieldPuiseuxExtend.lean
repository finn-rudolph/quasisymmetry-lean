module

public import QS.Lib.MomentFieldOrder
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extending a derivation along `L ⊆ L(x)`

For `exists_puiseux_order` (`MomentFieldPuiseux`): the coordinate derivations of
`ℝ(i, s, t, z, h)` are built one generator at a time.

* `extDeriv d x u p = Σ d(pₙ) xⁿ + p'(x) u` for `p ∈ L[X]`: the value at `x` of the derivation of
  `L[X]` that acts as `d` on the coefficients and sends `X` to `u`; `extDeriv_mul` is its Leibniz
  rule over evaluation at `x`.
* `exists_derivOn_adjoin`: if `extDeriv d x u` vanishes on the kernel of evaluation at `x`, then
  `p(x)/q(x) ↦ (Δp·q(x) - p(x)·Δq)/q(x)²` is well defined: a derivation of `L(x)` extending `d`
  with `x ↦ u`.
* `exists_derivOn_adjoin_transcendental`: any value `u ∈ L(x)` if `x` is transcendental over `L`.
* `exists_derivOn_adjoin_algebraic`: the extension along an algebraic `x` in characteristic zero
  (`x ↦ -Σ d(mₙ) xⁿ / m'(x)`, `m` the minimal polynomial, separable).
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- The coefficient part `Σ d(pₙ) xⁿ` of the extended derivation. -/
noncomputable def coeffDeriv {L : IntermediateField ℝ K} (d : K → K) (x : K) (p : L[X]) : K :=
  p.sum fun n c => d (c : K) * x ^ n

/-- `Δ p = Σ d(pₙ) xⁿ + p'(x) u`, the derivation of `L[X]` (coefficients by `d`, `X ↦ u`) followed
by evaluation at `x`. -/
noncomputable def extDeriv {L : IntermediateField ℝ K} (d : K → K) (x u : K) (p : L[X]) : K :=
  coeffDeriv d x p + aeval x (derivative p) * u

section Delta

variable {L : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn L d) (x u : K)
include hd

theorem coeffDeriv_add (p q : L[X]) :
    coeffDeriv d x (p + q) = coeffDeriv d x p + coeffDeriv d x q := by
  unfold coeffDeriv
  refine sum_add_index _ _ _ (fun n => by simp [hd.zero]) fun n a b => ?_
  rw [IntermediateField.coe_add, hd.add _ a.2 _ b.2]
  ring

theorem coeffDeriv_monomial (n : ℕ) (c : L) :
    coeffDeriv d x (monomial n c) = d (c : K) * x ^ n := by
  unfold coeffDeriv
  exact sum_monomial_index _ _ (by simp [hd.zero])

omit hd in
theorem coeffDeriv_zero : coeffDeriv d x (0 : L[X]) = 0 := by
  unfold coeffDeriv
  exact sum_zero_index _

theorem coeffDeriv_mul (p q : L[X]) :
    coeffDeriv d x (p * q) = coeffDeriv d x p * aeval x q + aeval x p * coeffDeriv d x q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, coeffDeriv_add hd, coeffDeriv_add hd, h₁, h₂, map_add]
    ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, coeffDeriv_add hd, coeffDeriv_add hd, h₁, h₂, map_add]
      ring
    | monomial m b =>
      rw [monomial_mul_monomial, coeffDeriv_monomial hd, coeffDeriv_monomial hd,
        coeffDeriv_monomial hd, aeval_monomial, aeval_monomial, IntermediateField.coe_mul,
        hd.mul _ a.2 _ b.2, IntermediateField.algebraMap_apply,
        IntermediateField.algebraMap_apply]
      ring

theorem extDeriv_add (p q : L[X]) :
    extDeriv d x u (p + q) = extDeriv d x u p + extDeriv d x u q := by
  unfold extDeriv
  rw [coeffDeriv_add hd, derivative_add, map_add]
  ring

theorem extDeriv_mul (p q : L[X]) :
    extDeriv d x u (p * q) = extDeriv d x u p * aeval x q + aeval x p * extDeriv d x u q := by
  unfold extDeriv
  rw [coeffDeriv_mul hd, derivative_mul, map_add, map_mul, map_mul]
  ring

theorem extDeriv_C (c : L) : extDeriv d x u (C c) = d (c : K) := by
  unfold extDeriv
  rw [← monomial_zero_left, coeffDeriv_monomial hd, monomial_zero_left, derivative_C, map_zero]
  ring

theorem extDeriv_one : extDeriv d x u (1 : L[X]) = 0 := by
  rw [← C_1, extDeriv_C hd, IntermediateField.coe_one, hd.one]

theorem extDeriv_X : extDeriv d x u (X : L[X]) = u := by
  unfold extDeriv
  rw [← monomial_one_one_eq_X, coeffDeriv_monomial hd, IntermediateField.coe_one, hd.one,
    monomial_one_one_eq_X, derivative_X, map_one]
  ring

omit hd in
theorem extDeriv_zero : extDeriv d x u (0 : L[X]) = 0 := by
  unfold extDeriv
  rw [coeffDeriv_zero x, derivative_zero, map_zero]
  ring

end Delta

theorem aeval_mem_adjoin_insert {L : IntermediateField ℝ K} (x : K) (p : L[X]) :
    aeval x p ∈ IntermediateField.adjoin ℝ (insert x (L : Set K)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, IntermediateField.algebraMap_apply]
    exact mul_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ c.2))
      (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) n)

theorem coeffDeriv_mem {L : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn L d) (x : K)
    (p : L[X]) : coeffDeriv d x p ∈ IntermediateField.adjoin ℝ (insert x (L : Set K)) := by
  unfold coeffDeriv Polynomial.sum
  refine sum_mem fun n _ => mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin _ _
    (Set.mem_insert _ _)) n)
  exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (hd.mem _ (p.coeff n).2))

theorem extDeriv_mem {L : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn L d) (x : K) {u : K}
    (hu : u ∈ IntermediateField.adjoin ℝ (insert x (L : Set K))) (p : L[X]) :
    extDeriv d x u p ∈ IntermediateField.adjoin ℝ (insert x (L : Set K)) :=
  add_mem (coeffDeriv_mem hd x p) (mul_mem (aeval_mem_adjoin_insert x _) hu)

/-- Every element of `L(x)` is `p(x)/q(x)` with `q(x) ≠ 0`. -/
theorem exists_rep_of_mem_adjoin_insert {L : IntermediateField ℝ K} {x f : K}
    (hf : f ∈ IntermediateField.adjoin ℝ (insert x (L : Set K))) :
    ∃ p q : L[X], aeval x q ≠ 0 ∧ f = aeval x p / aeval x q := by
  have e : IntermediateField.adjoin ℝ (insert x (L : Set K)) =
      (IntermediateField.adjoin L ({x} : Set K)).restrictScalars ℝ := by
    rw [IntermediateField.restrictScalars_adjoin, Set.union_singleton]
  rw [e, IntermediateField.mem_restrictScalars, IntermediateField.mem_adjoin_simple_iff] at hf
  obtain ⟨r, s, hrs⟩ := hf
  by_cases hs : aeval x s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hrs, hs, div_zero, map_zero, zero_div]
  · exact ⟨r, s, hs, hrs⟩

/-- **Extension of a derivation along `L ⊆ L(x)`.** If `Δ = extDeriv d x u` vanishes on every
polynomial vanishing at `x`, then `d` extends to a derivation of `L(x)` with `x ↦ u`. -/
theorem exists_derivOn_adjoin {L : IntermediateField ℝ K} {d : K → K} (hd : IsDerivOn L d)
    {x u : K} (hu : u ∈ IntermediateField.adjoin ℝ (insert x (L : Set K)))
    (hker : ∀ p : L[X], aeval x p = 0 → extDeriv d x u p = 0) :
    ∃ d' : K → K, IsDerivOn (IntermediateField.adjoin ℝ (insert x (L : Set K))) d' ∧
      (∀ c ∈ L, d' c = d c) ∧ d' x = u := by
  classical
  set L' := IntermediateField.adjoin ℝ (insert x (L : Set K))
  set Δ := extDeriv d x u
  let form : L[X] → L[X] → K := fun p q =>
    (Δ p * aeval x q - aeval x p * Δ q) / aeval x q ^ 2
  have wd : ∀ p q p₂ q₂ : L[X], aeval x q ≠ 0 → aeval x q₂ ≠ 0 →
      aeval x p / aeval x q = aeval x p₂ / aeval x q₂ → form p q = form p₂ q₂ := by
    intro p q p₂ q₂ hq hq₂ he
    have E1 : aeval x p * aeval x q₂ = aeval x p₂ * aeval x q := by
      rw [div_eq_div_iff hq hq₂] at he
      exact he
    have hk : aeval x (p * q₂ - p₂ * q) = 0 := by
      rw [map_sub, map_mul, map_mul, E1, sub_self]
    have E0 : extDeriv d x u (p * q₂ - p₂ * q) = 0 := hker _ hk
    have E2' := extDeriv_add hd x u (p * q₂ - p₂ * q) (p₂ * q)
    rw [sub_add_cancel, E0, zero_add, extDeriv_mul hd, extDeriv_mul hd] at E2'
    have E2 : Δ p * aeval x q₂ + aeval x p * Δ q₂ = Δ p₂ * aeval x q + aeval x p₂ * Δ q := E2'
    simp only [form]
    rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq₂)]
    linear_combination (aeval x q * aeval x q₂) * E2 -
      (Δ q * aeval x q₂ + Δ q₂ * aeval x q) * E1
  let d' : K → K := fun f =>
    if h : ∃ pq : L[X] × L[X], aeval x pq.2 ≠ 0 ∧ f = aeval x pq.1 / aeval x pq.2 then
      form h.choose.1 h.choose.2 else 0
  have hd' : ∀ p q : L[X], aeval x q ≠ 0 → d' (aeval x p / aeval x q) = form p q := by
    intro p q hq
    have h : ∃ pq : L[X] × L[X], aeval x pq.2 ≠ 0 ∧
        aeval x p / aeval x q = aeval x pq.1 / aeval x pq.2 := ⟨(p, q), hq, rfl⟩
    simp only [d']
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact wd _ _ _ _ h.choose_spec.1 hq h.choose_spec.2.symm
  have hagree : ∀ c ∈ L, d' c = d c := by
    intro c hc
    have e : c = aeval x (C (⟨c, hc⟩ : L)) / aeval x (1 : L[X]) := by
      rw [aeval_C, map_one, div_one, IntermediateField.algebraMap_apply]
    rw [e, hd' _ _ (by simp)]
    simp only [form, Δ]
    rw [extDeriv_C hd, extDeriv_one hd, map_one, aeval_C, IntermediateField.algebraMap_apply]
    simp
  refine ⟨d', ⟨?_, ?_, ?_, ?_⟩, hagree, ?_⟩
  · intro f hf
    obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert hf
    rw [hd' p q hq]
    exact div_mem (sub_mem (mul_mem (extDeriv_mem hd x hu p) (aeval_mem_adjoin_insert x q))
      (mul_mem (aeval_mem_adjoin_insert x p) (extDeriv_mem hd x hu q)))
      (pow_mem (aeval_mem_adjoin_insert x q) 2)
  · intro f hf g hg
    obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert hf
    obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_rep_of_mem_adjoin_insert hg
    have hqq : aeval x (q * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq₂
    have e : aeval x p / aeval x q + aeval x p₂ / aeval x q₂ =
        aeval x (p * q₂ + p₂ * q) / aeval x (q * q₂) := by
      rw [map_add, map_mul, map_mul, map_mul]
      field_simp
    rw [e, hd' _ _ hqq, hd' _ _ hq, hd' _ _ hq₂]
    simp only [form, Δ, extDeriv_add hd, extDeriv_mul hd, map_add, map_mul]
    field_simp
    ring
  · intro f hf g hg
    obtain ⟨p, q, hq, rfl⟩ := exists_rep_of_mem_adjoin_insert hf
    obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_rep_of_mem_adjoin_insert hg
    have hqq : aeval x (q * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq₂
    have e : aeval x p / aeval x q * (aeval x p₂ / aeval x q₂) =
        aeval x (p * p₂) / aeval x (q * q₂) := by
      rw [map_mul, map_mul]
      field_simp
    rw [e, hd' _ _ hqq, hd' _ _ hq, hd' _ _ hq₂]
    simp only [form, Δ, extDeriv_mul hd, map_mul]
    field_simp
    ring
  · intro c
    rw [hagree _ (L.algebraMap_mem c), hd.const]
  · have e : x = aeval x (X : L[X]) / aeval x (1 : L[X]) := by simp
    rw [e, hd' _ _ (by simp)]
    simp only [form, Δ, extDeriv_X hd, extDeriv_one hd, map_one, aeval_X]
    ring

/-- Along a transcendental element any value `u ∈ L(x)` can be prescribed. -/
theorem exists_derivOn_adjoin_transcendental {L : IntermediateField ℝ K} {d : K → K}
    (hd : IsDerivOn L d) {x u : K} (hx : Transcendental L x)
    (hu : u ∈ IntermediateField.adjoin ℝ (insert x (L : Set K))) :
    ∃ d' : K → K, IsDerivOn (IntermediateField.adjoin ℝ (insert x (L : Set K))) d' ∧
      (∀ c ∈ L, d' c = d c) ∧ d' x = u := by
  refine exists_derivOn_adjoin hd hu fun p hp => ?_
  by_cases hp0 : p = 0
  · rw [hp0, extDeriv_zero x u]
  · exact absurd ⟨p, hp0, hp⟩ hx

/-- Along an algebraic element (characteristic zero) a derivation extends. -/
theorem exists_derivOn_adjoin_algebraic [CharZero K] {L : IntermediateField ℝ K} {d : K → K}
    (hd : IsDerivOn L d) {x : K} (hx : IsAlgebraic L x) :
    ∃ d' : K → K, IsDerivOn (IntermediateField.adjoin ℝ (insert x (L : Set K))) d' ∧
      ∀ c ∈ L, d' c = d c := by
  set m := minpoly L x
  have hint := hx.isIntegral
  have hsep : m.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hm' : aeval x (derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval L x)
  set u := -coeffDeriv d x m / aeval x (derivative m)
  have hu : u ∈ IntermediateField.adjoin ℝ (insert x (L : Set K)) :=
    div_mem (neg_mem (coeffDeriv_mem hd x m)) (aeval_mem_adjoin_insert x _)
  have hm0 : extDeriv d x u m = 0 := by
    unfold extDeriv
    rw [show u = -coeffDeriv d x m / aeval x (derivative m) from rfl]
    field_simp
    ring
  obtain ⟨d', h1, h2, -⟩ := exists_derivOn_adjoin hd hu fun p hp => by
    obtain ⟨r, rfl⟩ := minpoly.dvd L x hp
    rw [extDeriv_mul hd, hm0, minpoly.aeval]
    ring
  exact ⟨d', h1, h2⟩

end QS.MomentField
