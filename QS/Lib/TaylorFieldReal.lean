module

public import QS.Lib.TaylorFieldLaurent
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Real positivity arguments for Taylor series

Real data have real Taylor series; the complex field `ℂ⸨X⸩` receives them through
`realToLaurent`. For real power series, a vanishing sum of two squares forces both
to vanish, by the first nonzero coefficient. Thus `p² + Y_c²` is nonzero in the
Laurent field unless `p = Y_c = 0`.
-/

@[expose] public section

namespace QS.TaylorField

open PowerSeries LaurentSeries

/-- The coefficient `2n` of a square whose coefficients below `n` vanish. -/
theorem coeff_two_mul_sq {R : Type*} [CommRing R] {φ : R⟦X⟧} {n : ℕ}
    (hφ : ∀ i < n, coeff i φ = 0) : coeff (2 * n) (φ ^ 2) = coeff n φ ^ 2 := by
  rw [sq, coeff_mul, Finset.sum_eq_single (n, n)]
  · ring
  · intro b hb hbne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    rcases lt_or_ge b.1 n with h1 | h1
    · rw [hφ _ h1, zero_mul]
    · have h2 : b.2 < n := by
        by_contra h2
        apply hbne
        ext <;> simp <;> lia
      rw [hφ _ h2, mul_zero]
  · intro hn
    exfalso
    apply hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ring

/-- A vanishing sum of two squares of real power series. -/
theorem sq_add_sq_eq_zero {p q : ℝ⟦X⟧} (h : p ^ 2 + q ^ 2 = 0) : p = 0 ∧ q = 0 := by
  classical
  by_contra hne
  have hex : ∃ n, coeff n p ≠ 0 ∨ coeff n q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ⟨PowerSeries.ext fun n => by simpa using (hall n).1,
      PowerSeries.ext fun n => by simpa using (hall n).2⟩
  have hmin : ∀ i < Nat.find hex, coeff i p = 0 ∧ coeff i q = 0 := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hc := congrArg (coeff (2 * Nat.find hex)) h
  rw [map_add, coeff_two_mul_sq fun i hi => (hmin i hi).1,
    coeff_two_mul_sq fun i hi => (hmin i hi).2, map_zero] at hc
  have h0 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hc
  rcases Nat.find_spec hex with hp | hq
  · exact hp (pow_eq_zero_iff two_ne_zero |>.mp h0.1)
  · exact hq (pow_eq_zero_iff two_ne_zero |>.mp h0.2)

/-- The field form: for real series not both zero, `P² + Q² ≠ 0` in `ℂ⸨X⸩`. -/
theorem realToLaurent_sq_add_sq_ne_zero {p q : ℝ⟦X⟧} (h : ¬(p = 0 ∧ q = 0)) :
    realToLaurent p ^ 2 + realToLaurent q ^ 2 ≠ 0 := by
  intro h'
  apply h
  apply sq_add_sq_eq_zero
  apply realToLaurent_injective
  rw [map_add, map_pow, map_pow, h', map_zero]

end QS.TaylorField
