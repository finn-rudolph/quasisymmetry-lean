module

public import QS.Lib.ParticularPlaceDiagonal
public import QS.Lib.ParticularPlaceResidues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The Q₂ component of the weak-zero test, without a certificate of
the initial polynomial. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {X P b : ℂ} {r : PressureProfiles}

open Rows

theorem zero_Q_factor {n : ℂ} (hn : n ≠ 0)
    (he : (2 * P - X) * X - 1 + 2 * b = 0)
    (hq : (24 * (2 * (P * n - X * n)) ^ 2 +
      (16 * (P * n) + 4 * (X * n)) * (2 * (P * n - X * n)) - 4 * (X * n) * (P * n) +
      8 * n ^ 2 - 12 * n * (b * n)) * ((P * n) ^ 2 + (b * n) ^ 2) = 0) :
    (X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) = 0 ∨ coQ X (P - X) = 0 := by
  rcases mul_eq_zero.mp hq with hc | hg
  · right
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (pow_ne_zero 2 hn))
    unfold coQ
    linear_combination hc + 6 * n ^ 2 * he
  · left
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 4 * hg + n ^ 2 * ((2 * P - X) * X - 1 - 2 * b) * he

theorem Rows.QIdentity.zero_initial (hq : QIdentity h r x p Y) (m : Motion h (r.n : ℂ) x p Y)
    (hv : IsPlace v) (hk : v k < 1) (hz : ZeroData v r.n k x p Y X P b) :
    (X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) = 0 ∨ coQ X (P - X) = 0 := by
  have hl := hz.rate.sub hz.tilt
  rw [← mul_sub] at hl
  have hn := pow_ne_zero 2 m.nk
  have h0 := sq_zero hk
  have l := h.scale hv hn h0 m.nk ((ord_pos m.nk).mpr hk).ne'
    (by rw [m.log_k]; exact hl.reg hv)
  have ht := (limit_two v).mul hl hv
  rw [show 2 * (k ^ 2 * (p - x)) = k ^ 2 * (h.diff (k ^ 2) / k ^ 2) by
    rw [m.speed_sq, mul_div_cancel₀ _ hn]; ring] at ht
  have hh : HasLimit v (k ^ 2 * k⁻¹ ^ 2) 1 := by
    rw [inv_pow]; exact limit_mul_inv v hn
  have hh' := limit_zero.mpr (mul_small h0.le (sq_zero h0))
  have he := hq.diagonal l ht hz.tilt hz.rate hz.spin hh hh'
  simp only [one_pow, mul_one, zero_mul, add_zero] at he
  exact zero_Q_factor m.nn hz.eqn he

end QS.PressurePlace
