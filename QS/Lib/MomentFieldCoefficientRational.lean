module

public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral
import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rational functions of one coordinate

Setting of all `MomentFieldCoefficient*` files: a field `F ⊇ ℝ` with a derivation `D`
(`IsRealDeriv`), an intermediate field `k` killed by `D` (constants) and a coordinate `r` with
`D r = 1`. In the application to periodic moments, `F` is the coefficient field (algebraic over
`ℂ(r)`), `D = d/dr`, `k ⊇ ℂ`.

This file treats the rational functions `k(r) = k⟮r⟯`, whose elements are `p(r)/q(r)`:

* `transcendental_of_deriv_ne_zero`: `D r ≠ 0` makes `r` transcendental over `k`;
* `deriv_mem_adjoin`: `D` maps `k(r)` into itself;
* `exists_int_of_mul_deriv_eq_mul`: `r g' = β g`, `g ≠ 0`, `β ∈ k` forces `β ∈ ℤ` (the order of
  `g` at `r = 0`);
* `eq_zero_of_mul_deriv_eq_const`: `r g' = c ∈ k` forces `c = 0` (no `log r` in `k(r)`);
* `deriv_mem_algebraicClosure`: `D` maps the algebraic closure of a `D`-stable field into itself.

Proofs: write `g = p(r)/q(r)`, turn the equation into a polynomial identity in `k[X]` (`r` is
transcendental), split off the powers of `X` and evaluate at `0`. Nothing here depends on a
physical example.
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

/-- `X (Xᵇ p)' = Xᵇ (b p + X p')`. -/
theorem X_mul_derivative_X_pow_mul {R : Type*} [CommRing R] (b : ℕ) (p : R[X]) :
    X * derivative (X ^ b * p) = X ^ b * (C (b : R) * p + X * derivative p) := by
  rw [derivative_mul, derivative_X_pow]
  rcases b with _ | b
  · simp
  · rw [Nat.add_sub_cancel]
    ring

/-- A nonzero polynomial is `Xᵇ p₁` with `p₁(0) ≠ 0`. -/
theorem exists_eq_X_pow_mul {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0) :
    ∃ (b : ℕ) (p₁ : R[X]), p = X ^ b * p₁ ∧ p₁.eval 0 ≠ 0 := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, ?_⟩
  rwa [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hdvd

variable {F : Type*} [Field F] [Algebra ℝ F] {D : F → F}

/-- The derivative of `p(z)` for `p` with coefficients in any `F`-algebra `A`. -/
theorem IsRealDeriv.aeval_eq_sum (hD : IsRealDeriv D) {A : Type*} [CommRing A] [Algebra A F]
    (p : A[X]) (z : F) :
    D (aeval z p) =
      p.sum (fun n a => D (algebraMap A F a) * z ^ n) + aeval z (derivative p) * D z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hD.add, hp, hq, derivative_add, map_add, Polynomial.sum_add_index]
    · ring
    · intro i
      simp [hD.zero]
    · intro i b₁ b₂
      simp only [map_add, hD.add, add_mul]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, hD.mul, Polynomial.sum_monomial_index]
    · rcases n with _ | n
      · simp [hD.one]
      · rw [hD.pow]
        simp only [map_mul, map_natCast, Nat.add_sub_cancel]
        push_cast
        ring
    · simp [hD.zero]

variable {k : IntermediateField ℝ F}

/-- An element algebraic over a field of constants is a constant (characteristic zero). -/
theorem IsRealDeriv.deriv_eq_zero_of_isAlgebraic [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {z : F} (hz : IsAlgebraic k z) : D z = 0 := by
  have hint := hz.isIntegral
  have hsep : (minpoly k z).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have e := hD.aeval_of_const hk (minpoly k z) z
  rw [minpoly.aeval, hD.zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval k z))

/-- A coordinate (`D r ≠ 0`) is transcendental over the constants. -/
theorem IsRealDeriv.transcendental_of_deriv_ne_zero [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r ≠ 0) : Transcendental k r :=
  fun h => hr (hD.deriv_eq_zero_of_isAlgebraic hk h)

theorem aeval_mem_adjoin_simple (r : F) (p : k[X]) :
    aeval r p ∈ IntermediateField.adjoin k {r} := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  exact ⟨p, 1, by simp⟩

/-- `D` maps `k(r)` into itself when `D r = 1`. -/
theorem IsRealDeriv.deriv_mem_adjoin (hD : IsRealDeriv D) (hk : ∀ c ∈ k, D c = 0) {r : F}
    (hr : D r = 1) {g : F} (hg : g ∈ IntermediateField.adjoin k {r}) :
    D g ∈ IntermediateField.adjoin k {r} := by
  rw [IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨p, q, rfl⟩ := hg
  by_cases hq : aeval r q = 0
  · rw [hq, div_zero, hD.zero]
    exact zero_mem _
  rw [hD.div hq, hD.aeval_of_const hk, hD.aeval_of_const hk, hr, mul_one, mul_one]
  have := aeval_mem_adjoin_simple (k := k) r
  exact div_mem (sub_mem (mul_mem (this _) (this _)) (mul_mem (this _) (this _)))
    (pow_mem (this _) 2)

/-- The polynomial identity behind `r (p/q)' = β (p/q)` and `r (p/q)' = c`. -/
private theorem poly_identity (hD : IsRealDeriv D) (hk : ∀ c ∈ k, D c = 0) {r : F}
    (hr : D r = 1) (hrt : Transcendental k r) {p q : k[X]} (hq : aeval r q ≠ 0) {S : k[X]}
    (h : r * D (aeval r p / aeval r q) * aeval r q ^ 2 = aeval r S) :
    X * (derivative p * q - p * derivative q) = S := by
  by_contra hne
  apply hrt
  refine ⟨_, sub_ne_zero.mpr hne, ?_⟩
  rw [hD.div hq, hD.aeval_of_const hk, hD.aeval_of_const hk, hr] at h
  field_simp at h
  simp only [map_sub, map_mul, aeval_X]
  linear_combination h

/-- **Rational exponents.** In `k(r)`, `r g' = β g` with `g ≠ 0` and `β ∈ k` forces `β ∈ ℤ`
(`β` is the order of `g` at `r = 0`). -/
theorem IsRealDeriv.exists_int_of_mul_deriv_eq_mul [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {g : F}
    (hg : g ∈ IntermediateField.adjoin k {r}) (hg0 : g ≠ 0) {β : k} (h : r * D g = β * g) :
    ∃ m : ℤ, β = (m : k) := by
  have hrt := hD.transcendental_of_deriv_ne_zero hk (hr ▸ one_ne_zero)
  rw [IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨p, q, rfl⟩ := hg
  have hq : aeval r q ≠ 0 := fun h0 => hg0 (by rw [h0, div_zero])
  have hp : aeval r p ≠ 0 := fun h0 => hg0 (by rw [h0, zero_div])
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have key := poly_identity hD hk hr hrt hq (S := C β * (p * q)) (by
    rw [h]
    simp only [map_mul, aeval_C, IntermediateField.algebraMap_apply]
    field_simp)
  obtain ⟨b, p₁, rfl, hp₁⟩ := exists_eq_X_pow_mul hp0
  obtain ⟨a, q₁, rfl, hq₁⟩ := exists_eq_X_pow_mul hq0
  have e1 := X_mul_derivative_X_pow_mul b p₁
  have e2 := X_mul_derivative_X_pow_mul a q₁
  have key' : X ^ (a + b) * (C (b : k) * p₁ * q₁ - C (a : k) * p₁ * q₁
      + X * (derivative p₁ * q₁ - p₁ * derivative q₁)) = X ^ (a + b) * (C β * p₁ * q₁) := by
    linear_combination key - (X ^ a * q₁) * e1 + (X ^ b * p₁) * e2
  have key'' := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) key')
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, zero_mul, add_zero] at key''
  refine ⟨(b : ℤ) - a, ?_⟩
  have h2 : ((b : k) - a - β) * (eval 0 p₁ * eval 0 q₁) = 0 := by linear_combination key''
  have h3 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hp₁ hq₁)
  push_cast
  linear_combination -h3

/-- **No logarithm in `k(r)`.** In `k(r)`, `r g' = c` with `c ∈ k` forces `c = 0`. -/
theorem IsRealDeriv.eq_zero_of_mul_deriv_eq_const [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {g : F}
    (hg : g ∈ IntermediateField.adjoin k {r}) {c : k} (h : r * D g = c) : c = 0 := by
  have hrt := hD.transcendental_of_deriv_ne_zero hk (hr ▸ one_ne_zero)
  rw [IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨p, q, rfl⟩ := hg
  by_cases hq : aeval r q = 0
  · rw [hq, div_zero, hD.zero, mul_zero] at h
    have h' : (c : F) = 0 := h.symm
    exact_mod_cast h'
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have key := poly_identity hD hk hr hrt hq (S := C c * q ^ 2) (by
    rw [h]
    simp)
  by_cases hp0 : p = 0
  · subst hp0
    simp only [derivative_zero, zero_mul, sub_zero, mul_zero] at key
    have := (mul_eq_zero.mp key.symm).resolve_right (pow_ne_zero 2 hq0)
    exact C_eq_zero.mp this
  obtain ⟨b, p₁, rfl, hp₁⟩ := exists_eq_X_pow_mul hp0
  obtain ⟨a, q₁, rfl, hq₁⟩ := exists_eq_X_pow_mul hq0
  have e1 := X_mul_derivative_X_pow_mul b p₁
  have e2 := X_mul_derivative_X_pow_mul a q₁
  set R := C (b : k) * p₁ * q₁ - C (a : k) * p₁ * q₁
      + X * (derivative p₁ * q₁ - p₁ * derivative q₁) with hR
  have key' : X ^ (a + b) * R = X ^ (a + a) * (C c * q₁ ^ 2) := by
    rw [hR]
    linear_combination key - (X ^ a * q₁) * e1 + (X ^ b * p₁) * e2
  rcases le_or_gt a b with hab | hab
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : X ^ (a + a) * (X ^ j * R) = X ^ (a + a) * (C c * q₁ ^ 2) := by
      rw [← key']
      ring
    have h2 := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h1)
    have h3 : c * eval 0 q₁ ^ 2 = 0 := by
      rcases j with _ | j
      · simp only [hR, pow_zero, one_mul, eval_mul, eval_pow, eval_C, eval_X, eval_add,
          eval_sub, zero_mul, add_zero] at h2
        linear_combination -h2
      · simp only [eval_mul, eval_pow, eval_C, eval_X, zero_pow (Nat.succ_ne_zero j),
          zero_mul] at h2
        linear_combination -h2
    exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hq₁)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : X ^ (b + j + 1 + b) * R = X ^ (b + j + 1 + b) * (X ^ (j + 1) * (C c * q₁ ^ 2)) := by
      rw [key']
      ring
    have h2 := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h1)
    simp only [hR, eval_mul, eval_pow, eval_C, eval_X, eval_add, eval_sub,
      zero_pow (Nat.succ_ne_zero j), zero_mul, add_zero] at h2
    have h3 : ((j : F) + 1) * (((eval 0 p₁ : k) : F) * ((eval 0 q₁ : k) : F)) = 0 := by
      have h2' := congrArg (fun t : k => (t : F)) h2
      push_cast at h2'
      linear_combination -h2'
    have hpq : (((eval 0 p₁ : k) : F) * ((eval 0 q₁ : k) : F)) ≠ 0 := by
      have := mul_ne_zero hp₁ hq₁
      exact_mod_cast this
    exact absurd ((mul_eq_zero.mp h3).resolve_right hpq) (by exact_mod_cast Nat.succ_ne_zero j)

/-- `D` maps the algebraic closure of a `D`-stable intermediate field into itself
(characteristic zero: differentiate the minimal polynomial). -/
theorem IsRealDeriv.deriv_mem_algebraicClosure [hK : CharZero F] (hD : IsRealDeriv D)
    {M : IntermediateField k F} (hM : ∀ y ∈ M, D y ∈ M) {x : F}
    (hx : x ∈ algebraicClosure M F) : D x ∈ algebraicClosure M F := by
  set L := algebraicClosure M F
  have hint : IsIntegral M x := mem_algebraicClosure_iff'.mp hx
  have hsep : (minpoly M x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval M x)
  have e := hD.aeval_eq_sum (minpoly M x) x
  rw [minpoly.aeval, hD.zero] at e
  have hDx : D x = -((minpoly M x).sum (fun n a => D (algebraMap M F a) * x ^ n)) /
      aeval x (derivative (minpoly M x)) := by
    rw [eq_div_iff hne]
    linear_combination -e
  have hML : ∀ y ∈ M, y ∈ L := fun y hy => by
    simpa using IntermediateField.algebraMap_mem L (⟨y, hy⟩ : M)
  have haev : ∀ p : M[X], aeval x p ∈ L := fun p => by
    rw [show x = ((⟨x, hx⟩ : L) : F) from rfl, IntermediateField.aeval_coe]
    exact SetLike.coe_mem _
  rw [hDx]
  refine div_mem (neg_mem ?_) (haev _)
  rw [Polynomial.sum_def]
  refine sum_mem fun n _ => mul_mem (hML _ (hM _ ?_)) (pow_mem hx n)
  simp

end QS.MomentField
