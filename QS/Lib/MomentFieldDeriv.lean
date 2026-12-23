module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivations of a field by their rules

The `MomentField` modules use a map `D : K → K` with additivity, the Leibniz rule and vanishing
on real constants (`IsRealDeriv`). This avoids conflicting instances on `ℂ⸨X⸩`. Here we derive
the usual consequences.
-/

@[expose] public section

namespace QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- `D` is additive, satisfies the Leibniz rule and kills the real constants. -/
structure IsRealDeriv (D : K → K) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = D a * b + a * D b
  const : ∀ c : ℝ, D (algebraMap ℝ K c) = 0

namespace IsRealDeriv

variable {D : K → K} (hD : IsRealDeriv D)
include hD

theorem zero : D 0 = 0 := by
  have := hD.add 0 0
  rw [add_zero] at this
  linear_combination -this

theorem one : D 1 = 0 := by
  have := hD.const 1
  rwa [map_one] at this

theorem neg (a : K) : D (-a) = -D a := by
  have := hD.add a (-a)
  rw [add_neg_cancel, hD.zero] at this
  linear_combination -this

theorem sub (a b : K) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, hD.add, hD.neg, ← sub_eq_add_neg]

theorem ofNat (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : K) = 0 := by
  have := hD.const (OfNat.ofNat n)
  rwa [map_ofNat] at this

theorem natCast (n : ℕ) : D (n : K) = 0 := by
  have := hD.const n
  rwa [map_natCast] at this

theorem sq (a : K) : D (a ^ 2) = 2 * a * D a := by
  rw [pow_two, hD.mul]
  ring

theorem pow (a : K) (n : ℕ) : D (a ^ (n + 1)) = (n + 1) * a ^ n * D a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hD.mul, ih]
    push_cast
    ring

theorem cube (a : K) : D (a ^ 3) = 3 * a ^ 2 * D a := by
  rw [show a ^ 3 = a ^ 2 * a by ring, hD.mul, hD.sq]
  ring

theorem div_ofNat (a : K) (n : ℕ) [n.AtLeastTwo] :
    D (a / OfNat.ofNat n) = D a / OfNat.ofNat n := by
  have e : (OfNat.ofNat n : K)⁻¹ = algebraMap ℝ K (OfNat.ofNat n)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [div_eq_mul_inv, hD.mul, e, hD.const, mul_zero, add_zero, ← e, div_eq_mul_inv]

theorem const_mul (c : ℝ) (a : K) : D (algebraMap ℝ K c * a) = algebraMap ℝ K c * D a := by
  rw [hD.mul, hD.const, zero_mul, zero_add]

theorem inv {a : K} (ha : a ≠ 0) : D a⁻¹ = -D a * a⁻¹ ^ 2 := by
  have h1 := hD.mul a a⁻¹
  rw [mul_inv_cancel₀ ha, hD.one] at h1
  have e : D a⁻¹ = a⁻¹ * (a * D a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [e]
  linear_combination (-a⁻¹) * h1

theorem div {a b : K} (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [div_eq_mul_inv, hD.mul, hD.inv hb]
  field_simp
  ring

end IsRealDeriv

/-- A derivation of `K` whose field of constants is `ℝ + ℝ i` for an element `i` with `i² = -1`
(for `ℂ⸨X⸩` with the ordinary derivative, `i = C √-1`). -/
structure IsComplexConstants (D : K → K) (I : K) : Prop where
  deriv : IsRealDeriv D
  I_sq : I ^ 2 = -1
  deriv_I : D I = 0
  const : ∀ f, D f = 0 → ∃ a b : ℝ, f = algebraMap ℝ K a + algebraMap ℝ K b * I

end QS.MomentField
