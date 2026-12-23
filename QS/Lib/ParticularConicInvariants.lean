module

public import QS.Lib.ParticularConicPole
public import QS.Lib.ParticularConicRates
import QS.Lib.ParticularConicObstruction
import QS.Lib.TaylorFieldLaurent
import Mathlib.Tactic.Ring

/-! The two constants and the signed geometry of one germ.
The choice of b depends only on the profiles. -/

public section

namespace QS.ParticularConic

open PressurePlace
open scoped WithZero LaurentSeries

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y n : F} {b : ℚ}

private theorem constantValue {v : Valuation F ℤᵐ⁰} (hv : IsPlace v) {z : F}
    (hd : D (F.val z) = 0) (hz : v (z - (b : F)) < 1) : z = (b : F) := by
  let c := (F.val z).coeff 0
  have he : z = algebraMap ℂ F c := by
    apply F.val.injective
    change F.val z = F.val (algebraMap ℂ F c)
    rw [AlgHom.commutes, complexC]
    exact (TaylorField.derivative_eq_zero_iff _).mp hd
  have hc : c = (b : ℂ) := by
    by_contra h
    have h1 := valC hv (sub_ne_zero.mpr h)
    rw [map_sub, map_ratCast, ← he] at h1
    exact hz.ne h1
  rw [he, hc, map_ratCast]

theorem norm_rate_zero (hc : Curve k) (h : Bounds k x p Y n b) :
    D (F.val p ^ 2 + F.val Y ^ 2) = 0 := by
  rw [← map_pow, ← map_pow, ← map_add]
  by_contra hn
  obtain ⟨v, hv, hvf, _⟩ := hc.pole hn
  exact (not_lt_of_ge (h.norm v hv)) hvf

theorem energy_rate_zero (hc : Curve k) (h : Bounds k x p Y n b) (hb : b = 0 ∨ b = 1 / 2)
    (hk : D (F.val k) = (F.val p - F.val x) * F.val k)
    (he : D (energy (F.val k) (F.val x) (F.val n)) =
      2 * F.val p * energy (F.val k) (F.val x) (F.val n) +
        remainder (F.val k) (F.val x) (F.val p) (F.val Y) (F.val n)) :
    D (energy (F.val k) (F.val x) (F.val n)) = 0 := by
  have he' : D (F.val (energy k x n)) =
      F.val (2 * p * energy k x n + remainder k x p Y n) := by
    simp only [energy, remainder, map_mul, map_ofNat, map_div₀, map_pow, map_add F.val, map_sub]
    exact he
  have emap : energy (F.val k) (F.val x) (F.val n) = F.val (energy k x n) := by
    simp only [energy, map_mul, map_add, map_div₀, map_pow]
  rw [emap]
  by_contra hn
  obtain ⟨v, hv, hvf, hlog⟩ := hc.pole hn
  have h0 : energy k x n ≠ 0 := by
    intro e
    rw [e, map_zero] at hvf
    exact (not_lt_of_ge zero_le_one) hvf
  apply noEnergyPole h hb hv hvf
  intro hvk hL
  refine hlog hvk _ _ ?_ ?_ hL
  · rw [he', ← map_mul, add_mul, div_mul_cancel₀ _ h0]
  · rw [map_sub, hk]

private theorem ratio_at_pole (hc : Curve k) (h : Bounds k x p Y n b)
    (hd : F.val x ≠ 0 → D (F.val p / F.val x) = 0) :
    F.val x ≠ 0 ∧ F.val p = (b : ℂ⸨X⸩) * F.val x := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  obtain ⟨v, hv, hvk, _⟩ := hc.pole hc.moving
  obtain ⟨hx, _, _, hl⟩ := h.pole v hv hvk
  have hx0 : x ≠ 0 := by
    intro e
    rw [e, map_zero] at hx
    exact zero_ne_one hx
  have hx' := (map_ne_zero F.val).mpr hx0
  have hr : p / x = (b : F) := by
    refine constantValue hv (by rw [map_div₀]; exact hd hx') ?_
    rw [show p / x - (b : F) = (p - (b : F) * x) / x by
      rw [sub_div, mul_div_cancel_right₀ _ hx0], v.map_div, hx, div_one]
    exact hl
  have hh := congrArg F.val ((div_eq_iff hx0).mp hr)
  rw [map_mul, map_ratCast] at hh
  exact ⟨hx', hh⟩

theorem germRelations (hc : Curve k) (h : Bounds k x p Y n b) (hb : b = 0 ∨ b = 1 / 2)
    (hn : F.val n ≠ 0) (hdn : D (F.val n) = 0)
    (hk : D (F.val k) = (F.val p - F.val x) * F.val k)
    (hx : D (F.val x) = F.val x ^ 2 + F.val n ^ 2 * (1 - ((F.val k ^ 2) ^ 2)⁻¹) +
      2 * F.val n * F.val Y / F.val k ^ 2)
    (hr : F.val p ^ 2 + F.val Y ^ 2 = 0 → F.val p = 0) :
    F.val p = (b : ℂ⸨X⸩) * F.val x ∧
    F.val n * F.val Y = -(b : ℂ⸨X⸩) * shift (F.val k) (F.val x) (F.val n) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  have hk0 : F.val k ≠ 0 := fun e => hc.moving (by rw [e, constants.deriv.zero])
  have he := energy_rate constants.deriv hk0 hdn hk hx
  have hH := energy_rate_zero hc h hb hk he
  have ho := orthogonal (he.symm.trans hH)
  obtain ⟨hx0, hp⟩ := ratio_at_pole hc h fun hx0 =>
    ratio_const constants.deriv hk0 hx0 hn hdn (norm_rate_zero hc h) hH hr ho
  exact ⟨hp, shift_eq hx0 ho hp⟩

end QS.ParticularConic
