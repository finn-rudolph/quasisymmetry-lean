module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Circle

/-! Fourier coefficients on one period. Integration by parts and the uniform bound. -/

public section

namespace QS

open Complex Real Set

/-- One integration by parts over a period. -/
theorem fourierCoeffOn_two_pi_of_hasDerivAt {g g' : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (hper : g (2 * π) = g 0) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn two_pi_pos g n * (I * n) = fourierCoeffOn two_pi_pos g' n := by
  have h := fourierCoeffOn_of_hasDerivAt two_pi_pos hn (fun x _ => hg x)
    (hg'.intervalIntegrable _ _)
  rw [h, hper, sub_self, mul_zero, zero_sub]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  ring_nf

/-- A coefficient is bounded by a bound of the function on one period. -/
theorem norm_fourierCoeffOn_le {h : ℝ → ℂ} {C : ℝ} (hC : ∀ x ∈ Icc 0 (2 * π), ‖h x‖ ≤ C)
    (n : ℤ) : ‖fourierCoeffOn two_pi_pos h n‖ ≤ C := by
  rw [fourierCoeffOn_eq_integral, norm_smul, sub_zero]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
    (f := fun x => fourier (-n) (x : AddCircle (2 * π)) • h x) fun x hx => by
      rw [uIoc_of_le two_pi_pos.le] at hx
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact hC x (Ioc_subset_Icc_self hx)
  rw [sub_zero, abs_of_pos two_pi_pos] at hb
  have hpos : (0 : ℝ) < 1 / (2 * π) := by positivity
  rw [Real.norm_of_nonneg hpos.le]
  calc 1 / (2 * π) * ‖∫ x in (0 : ℝ)..2 * π, fourier (-n) (x : AddCircle (2 * π)) • h x‖
      ≤ 1 / (2 * π) * (C * (2 * π)) := mul_le_mul_of_nonneg_left hb hpos.le
    _ = C := by field_simp

end QS
