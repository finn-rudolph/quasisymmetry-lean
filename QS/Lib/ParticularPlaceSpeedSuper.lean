module

public import QS.Lib.ParticularPlaceSpeedFinal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply Q directly with the reciprocal of the norm. This avoids
an iteration through the smaller signed exponents at infinity. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {t : F} {b : ℚ}

open Rows

theorem Speed.norm_equation (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hk : ord v k ≠ 0)
    (hg : 1 < v (p ^ 2 + Y ^ 2)) (hg' : v (k ^ 2) < v (p ^ 2 + Y ^ 2)) :
    ord v (p ^ 2 + Y ^ 2) / ord v k + b = 2 := by
  have hv := l.scale.place
  have hm := limit_inv_pole hg
  have hw := limit_inv_mul v (pole_ne hg)
  have ha := spin_over_norm l.scale.small (l.rate.reg hv) hg
  have hd := l.scale.log m.nk hk l.vel (pole_ne hg)
  rw [one_mul] at hd
  have hr : HasLimit v (k ^ 2 * (p ^ 2 + Y ^ 2)⁻¹) 0 := limit_zero.mpr (by
    rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ (zero_lt_one.trans hg)]; exact hg')
  obtain ⟨_, hu⟩ := l.scale.det_limit (pole_ne hg) (hw.reg hv)
  have he := hq.balance l.scale (inv_ne_zero (pole_ne hg)) l.log (h.log_inv (pole_ne hg) hd)
    hm l.tilt l.rate l.height (l.spin m) ha hr hw hu
  unfold weighted at he
  let g := ord v (p ^ 2 + Y ^ 2) / ord v k
  have hn : (g : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero (ord_ne_of_pole hg) hk
  have hz : (g : ℂ) + b = 2 := by
    apply mul_left_cancel₀ hn
    unfold g
    rw [Rat.cast_div]
    linear_combination he / 4
  exact_mod_cast hz

theorem Speed.norm_size (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hk : 1 < v k) (hb : 0 < b) :
    v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2) := by
  by_contra! hg
  have h₀ := (sq_pole hk).trans hg
  have hd := (ord_neg m.nk).mpr hk
  have he := l.norm_equation m hq hd.ne h₀ hg
  have h1 : 2 < ord v (p ^ 2 + Y ^ 2) / ord v k := by
    rw [lt_div_iff_of_neg hd, two_mul, ← (ord_isOrder v).mul k k m.nk m.nk, ← sq,
      ord_lt (pole_ne h₀) (pow_ne_zero 2 m.nk)]
    exact hg
  linarith only [he, h1, hb]

theorem Speed.norm_limit (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hk : 1 < v k) (hb : 0 < b) (hy : v (t * Y) ≤ 1) :
    HasLimit v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) (-1 / 4) := by
  have hv := l.scale.place
  have hh : v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans (sq_pole hk))]
    exact l.norm_size m hq hk hb
  obtain ⟨g, hh⟩ := h.residue hv hh
  obtain ⟨_, hu⟩ := l.scale.det_limit hg (hh.reg hv)
  have hw := sq_zero (limit_zero.mp (limit_inv_pole hk))
  have hd := h.log_inv m.nk l.vel
  have he := Scale.log_mul (inv_ne_zero m.nk) (inv_ne_zero m.nk) hd hd
  rw [← sq] at he
  have ha := limit_zero.mpr (mul_small hy hw)
  rw [mul_right_comm] at ha
  have hr : HasLimit v (k ^ 2 * k⁻¹ ^ 2) 1 := by rw [inv_pow]; exact limit_mul_inv v (pow_ne_zero 2 m.nk)
  have hf := hq.balance l.scale (pow_ne_zero 2 (inv_ne_zero m.nk)) l.log he (limit_zero.mpr hw)
    l.tilt l.rate l.height (l.spin m) ha hr hh hu
  unfold weighted at hf
  have heq : g = -1 / 4 := by
    apply mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b : ℂ) ≠ 0)
    linear_combination hf / 8
  rwa [heq] at hh

end QS.PressurePlace
