module

public import QS.Lib.CertSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Unit monomial codes used in `QS.Lib.CertDeriv`. -/
public section

namespace QS.Cert

/-! ### Unit codes -/

theorem digit_unit (j : ℕ) : ∀ i, digit (256 ^ j) i = if i = j then 1 else 0 := by
  induction j with
  | zero =>
    intro i
    cases i with
    | zero => simp [digit]
    | succ i => rw [digit_succ]; simp [digit_zero_left]
  | succ j ih =>
    intro i
    cases i with
    | zero => simp [digit_zero, pow_succ]
    | succ i =>
      rw [digit_succ, pow_succ, Nat.mul_div_cancel _ (by norm_num), ih]
      simp

theorem mono_unit {A : Type*} [CommMonoid A] (x : ℕ → A) (j : ℕ) : mono x (256 ^ j) = x j := by
  have hj : j < 256 ^ j := Nat.lt_pow_self (by norm_num)
  rw [mono_eq_prod x (le_refl _)]
  simp_rw [digit_unit j, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_eq']
  simp [hj]

theorem digit_add_unit (a j : ℕ) : digit (a + 256 ^ j) j = (digit a j + 1) % 256 := by
  unfold digit
  rw [Nat.add_div_right _ (by positivity)]
  omega

theorem mono_add_unit {A : Type*} [CommMonoid A] (x : ℕ → A) (a j : ℕ) (h : digit a j < 255) :
    mono x (a + 256 ^ j) = mono x a * x j := by
  rw [mono_add x a (256 ^ j) (fun i => ?_), mono_unit]
  rw [digit_unit]
  split_ifs with hi
  · subst hi; omega
  · simpa using digit_lt a i

end QS.Cert
