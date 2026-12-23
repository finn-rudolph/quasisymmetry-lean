module

public import QS.Lib.ParticularPlaceBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w g : F} {a b X H : ℂ}

theorem limit_inv_pole (hg : 1 < v g) : HasLimit v g⁻¹ 0 :=
  limit_zero.mpr (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hg)

theorem limit_mul_inv (v : Valuation F ℤᵐ⁰) (hg : g ≠ 0) : HasLimit v (g * g⁻¹) 1 := by
  rw [mul_inv_cancel₀ hg]; exact limit_one v

theorem limit_inv_mul (v : Valuation F ℤᵐ⁰) (hg : g ≠ 0) : HasLimit v (g⁻¹ * g) 1 := by
  rw [inv_mul_cancel₀ hg]; exact limit_one v

theorem Scale.riccati (l : Scale h v t) (m : Motion h n x p Y)
    (ht : HasLimit v (t * (h.diff t / t)) a) (hx : HasLimit v (t * x) X)
    (hh : HasLimit v (t * k⁻¹ ^ 2) H) :
    HasLimit v (t ^ 2 * k⁻¹ ^ 2 * Y) ((-a * X - X ^ 2 - n ^ 2 * (0 ^ 2 - H ^ 2)) / (2 * n)) := by
  have hv := l.place
  have h2 := (limit_two v).mul (limit_const v n) hv
  have h1 := (l.deriv l.ne ht hx).sub (hx.pow hv 2)
  have h2' := ((limit_const v n).pow hv 2).mul ((l.zero.pow hv 2).sub (hh.pow hv 2)) hv
  have e := (h1.sub h2').div h2 hv (mul_ne_zero two_ne_zero m.nn)
  rw [m.tilt] at e
  have eid : ∀ N : F, N ≠ 0 →
      (t * t * (x ^ 2 + N ^ 2 * (1 - ((k ^ 2) ^ 2)⁻¹) + 2 * N * Y / k ^ 2) -
        (t * x) ^ 2 - N ^ 2 * (t ^ 2 - (t * k⁻¹ ^ 2) ^ 2)) / (2 * N) =
        t ^ 2 * k⁻¹ ^ 2 * Y := by
    intro N hN
    field_simp [m.nk]
    ring
  rw [eid _ ((map_ne_zero _).mpr m.nn)] at e
  exact e

theorem spin_over_norm (ht : v t < 1) (hp : v (t * p) ≤ 1)
    (hg : 1 < v (p ^ 2 + Y ^ 2)) : HasLimit v (t * (p ^ 2 + Y ^ 2)⁻¹ * Y) 0 := by
  have hw := limit_zero.mp (limit_inv_pole hg)
  rw [mul_right_comm]
  apply limit_zero.mpr
  by_cases hy : v (t * Y) ≤ 1
  · exact mul_small hy hw
  have hy' := lt_of_not_ge hy
  let w := (p ^ 2 + Y ^ 2)⁻¹
  have h1 : v ((t * Y) ^ 2 * w) ≤ 1 := by
    rw [show (t * Y) ^ 2 * w = t ^ 2 - (t * p) ^ 2 * w by
      unfold w
      field_simp [pole_ne hg]
      ring]
    exact v.map_sub_le (sq_zero ht).le (reg_mul (reg_pow hp 2) hw.le)
  have he := small_of_reg_div_pole h1 hy'
  rw [mul_comm _ w, mul_div_assoc, sq (t * Y), mul_div_cancel_right₀ _ (pole_ne hy'),
    mul_comm] at he
  exact he

theorem Scale.det_limit (l : Scale h v t) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hw : v (w * (p ^ 2 + Y ^ 2)) ≤ 1) :
    ∃ u : ℂ, HasLimit v (t * w * (Y * h.diff p - p * h.diff Y)) u := by
  apply h.residue l.place
  have he := reg_mul (l.det_reg hg) hw
  rw [show ∀ a b c : F, c ≠ 0 → a * b / c * (w * c) = a * w * b from
    by intros; field_simp] at he
  · exact he
  · exact hg

end QS.PressurePlace
