module

public import QS.Lib.ParticularPlaceTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Tilt

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {b y t u : ℂ} {z L : F}

theorem norm (f : FiniteData n k x p Y)
    (hl : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k → Lift v y t u k x (p - x) Y)
    (h : Curve F k) :
    ∃ d : ℂ, p ^ 2 + Y ^ 2 - 4 * algebraMap ℂ F y * k ^ 2 = algebraMap ℂ F d := by
  apply h.constant
  intro v hv
  rcases le_or_gt (v k) 1 with hk | hk
  · exact v.map_sub_le (f.regular hv hk).2.2 (reg_mul
      (reg_mul (hv.num 4) (hv.const_le _)) (reg_pow hk 2))
  have hl' := hl v hv hk
  have hy : v Y ≤ 1 := by
    simpa using v.map_add_le (Fast.lower_power (sq_pole hk) hl'.1).le (hv.const_le t)
  have hz := (lift_z (a := 1 / 2) (z := p / 2) hv hk hl' (by
    rw [map_div₀, map_one, map_ofNat]; ring)).1
  convert v.map_add_le (reg_mul (hv.num 4) hz) (reg_pow hy 2) using 2
  ring

theorem double (f : FiniteData n k x p Y) (m : Motion h n x p Y)
    (hl : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k → Lift v y t u k x (p - x) Y)
    (ha : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F 2 * algebraMap ℂ F n) :
    p = 2 * x := by
  have hs (v : Valuation F ℤᵐ⁰) (hv : IsPlace v) (hk : 1 < v k) :
      HasLimit v (p - algebraMap ℂ F 2 * x) 0 := by
    have he := Fast.lower_power hk (hl v hv hk).2.1
    rw [show x - (p - x) = -(p - algebraMap ℂ F 2 * x) by rw [map_ofNat]; ring, v.map_neg] at he
    exact limit_zero.mpr he
  obtain ⟨a, he⟩ := h.constant (f := p - algebraMap ℂ F 2 * x) (by
    intro v hv
    rcases le_or_gt (v k) 1 with hk | hk
    · exact f.w_reg hv hk m.nk ha
    · exact (hs v hv hk).reg hv)
  obtain ⟨v, hv, hk⟩ := h.pole h.diff_k_ne
  have hh := hs v hv hk
  rw [he] at hh
  rw [(limit_const v a).unique hh hv, map_zero, map_ofNat] at he
  exact sub_eq_zero.mp he

theorem rational (f : FiniteData n k x p Y) (m : Motion h n x p Y)
    (hl : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k → Lift v y t u k x (p - x) Y)
    (ha : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F n)
    (hb : b ≠ 2) :
    ∃ (z : F) (c e a : ℂ), p - algebraMap ℂ F b * x = (2 - algebraMap ℂ F b) * z ∧
      z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c ∧
      k ^ 2 * (x - z) = algebraMap ℂ F e * z + algebraMap ℂ F a := by
  let z := (p - algebraMap ℂ F b * x) / (2 - algebraMap ℂ F b)
  let e := (1 - (1 - b) / (2 - b)) * u
  have hr (v : Valuation F ℤᵐ⁰) (hv : IsPlace v) :
      v (z ^ 2 - algebraMap ℂ F y * k ^ 2) ≤ 1 ∧
      v (k ^ 2 * (x - z) - algebraMap ℂ F e * z) ≤ 1 := by
    rcases le_or_gt (v k) 1 with hk | hk
    · exact finite_z f hv hk m.nk hb ha rfl
    exact lift_z hv hk (hl v hv hk) (lift_z_eq hb rfl)
  obtain ⟨c, hc⟩ := h.constant fun v hv => (hr v hv).1
  obtain ⟨a, he⟩ := h.constant fun v hv => (hr v hv).2
  have hn := (map_ne_zero (algebraMap ℂ F)).mpr (sub_ne_zero.mpr hb.symm)
  rw [map_sub, map_ofNat] at hn
  exact ⟨z, -c, e, a, (mul_div_cancel₀ _ hn).symm, by rw [map_neg, sub_neg_eq_add]; exact sub_eq_iff_eq_add'.mp hc,
    sub_eq_iff_eq_add'.mp he⟩

end QS.PressurePlace.Tilt
