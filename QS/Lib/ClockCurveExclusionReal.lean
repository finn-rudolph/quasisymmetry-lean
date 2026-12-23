module

public import QS.Lib.ClockCurveExclusionFull
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Reality constraints on the coefficients of the full-speed expansion. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

theorem star_D : conj u.D₀ = u.D₀ - 2*Complex.I*u.B := by
  simp only [D₀, B, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem star_g : 3*conj u.g = 3*u.g + 2*Complex.I*u.B := by
  simp only [g, Δ, B, map_mul, map_sub, map_div₀, map_neg, map_one, map_add, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

theorem real_g : conj u.g = u.g ↔ u.B = 0 := by
  have h := u.star_g
  constructor
  · intro e
    rw [e] at h
    exact (mul_eq_zero.mp (show 2*Complex.I*u.B = 0 by linear_combination -h)).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · intro e
    rw [e] at h
    linear_combination h/3

namespace Coeff

variable {u} {r L : ℂ} (h : u.Coeff r L)
include h

theorem real_C (he : conj u.g = u.g) : u.C₂₁ = 0 := by
  have hc := congrArg (starRingEnd ℂ) h.profile
  simp only [C₀, C₂₁, map_mul, map_pow, map_sub, map_add, map_ofNat, map_one, he,
    Complex.conj_ofReal, Complex.conj_I] at hc
  apply mul_left_cancel₀ Complex.I_ne_zero
  have hp := h.profile
  unfold C₀ C₂₁ at *
  linear_combination (hc - hp)/12

theorem missing_second (ha : ¬ u.present 2 2) :
    u.B = 0 ∧ u.C₂₁ = 0 ∧ (2*u.g-1) * (2*(u.D₀+3*u.g)-1) = 1 := by
  have hb := not_ne_iff.mp (mt h.second_ne.mp ha)
  unfold second at hb
  have he : (2*u.g-1) * (2*(u.D₀+3*u.g)-1) = 1 := by linear_combination -2*hb
  have ht : conj (u.D₀+3*u.g) = u.D₀+3*u.g := by
    rw [map_add, map_mul, map_ofNat, u.star_D, u.star_g]
    ring
  have he' := congrArg (starRingEnd ℂ) he
  simp only [map_mul, ht, map_sub, map_ofNat, map_one] at he'
  have hn : 2*(u.D₀+3*u.g)-1 ≠ 0 := right_ne_zero_of_mul_eq_one he
  have hg := mul_right_cancel₀ hn (he'.trans he.symm)
  have hr : conj u.g = u.g := by linear_combination hg/2
  exact ⟨u.real_g.mp hr, h.real_C hr, he⟩

theorem exceptional (hg : u.g = -1) (ha : ¬ u.present 2 2) :
    u.B = 0 ∧ u.C₂₁ = 0 ∧ u.D₀ = 10/3 ∧ u.d₀ = 26/3 := by
  obtain ⟨hb,hc,he⟩ := h.missing_second ha
  rw [hg] at he
  have hd : u.D₀ = 10/3 := by linear_combination -he/6
  refine ⟨hb,hc,hd,?_⟩
  rw [u.D₀_eq, u.Δ_eq, hg, hb] at hd
  linear_combination -hd

end Coeff

end

end QS.ClockCurve.Curve
