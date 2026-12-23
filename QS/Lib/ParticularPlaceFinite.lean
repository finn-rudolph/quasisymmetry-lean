module

public import QS.Lib.ParticularPlaceScaledMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite, nonzero curvature. A pole of G gives a universal
indicial equation, with no order comparison between p and Y. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w u : F} {r : PressureProfiles} {a b X : ℂ}

theorem unit_square (hk : v k = 1) : v (k ^ 2) = 1 := by rw [map_pow, hk, one_pow]

theorem unit_inv (hk : v k = 1) : v k⁻¹ = 1 := by rw [map_inv₀, hk, inv_one]

theorem Scale.same_rate (l : Scale h v t) (m : Motion h n x p Y) (hk : v k = 1)
    (hx : HasLimit v (t * x) X) :
    HasLimit v (t * p) X := by
  apply hx.congr
  rw [← mul_sub, ← m.log_k, ← mul_div_assoc, map_div₀, hk, div_one]
  exact l.kills hk.le

theorem Scale.inv_k (l : Scale h v t) (hk : v k = 1) : HasLimit v (t * k⁻¹ ^ 2) 0 := by
  rw [mul_comm]
  exact limit_zero.mpr (mul_small (unit_square (unit_inv hk)).le l.small)

theorem Rows.QIdentity.finite_equation (hq : Rows.QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (l : Scale h v t) (hk : v k = 1)
    (hg : 1 < v (p ^ 2 + Y ^ 2)) (ht : HasLimit v (t * (h.diff t / t)) a)
    (hx : HasLimit v (t * x) X)
    (hb : HasLimit v (t * (h.diff (p ^ 2 + Y ^ 2)⁻¹ / (p ^ 2 + Y ^ 2)⁻¹)) b) :
    4 * b ^ 2 + 4 * a * b + 10 * X * b + 2 * X ^ 2 + 6 * a * X = 0 := by
  have hv := l.place
  have hp := l.same_rate m hk hx
  have hm := limit_inv_pole hg
  have hw := limit_inv_mul v (pole_ne hg)
  have hh := l.inv_k hk
  have hy := l.riccati m ht hx hh
  have ha := spin_over_norm l.small (hp.reg hv) hg
  have hr := limit_zero.mpr (mul_small (unit_square hk).le (limit_zero.mp hm))
  obtain ⟨u, hu⟩ := l.det_limit (pole_ne hg) (hw.reg hv)
  have he := hq.balance l (inv_ne_zero (pole_ne hg)) ht hb hm hx hp hh hy ha hr hw hu
  unfold Rows.weighted at he
  have hn := m.nn
  simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at he
  field_simp at he
  linear_combination he / 2

/-- The local parameter need not be unramified. -/
theorem Curve.center (h : Curve F k) (hv : IsPlace v) (hk : v k = 1) :
    ∃ u : F, u ≠ 0 ∧ v u < 1 ∧ h.diff u = h.diff k := by
  obtain ⟨c, hc⟩ := h.residue hv hk.le
  refine ⟨k - algebraMap ℂ F c, ?_, hc, by rw [h.diff_sub, h.diff_const, sub_zero]⟩
  intro he
  have h0 := congrArg h.diff he
  rw [h.diff_sub, h.diff_const, sub_zero, h.diff_zero] at h0
  exact h.diff_k_ne h0

theorem Motion.stationary (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k = 1)
    (hu : u ≠ 0) (hu0 : v u < 1) (hx : v x ≤ 1)
    (hl : v (h.diff u / u) ≤ 1) : v p ≤ 1 ∧ v Y ≤ 1 := by
  have ho := ((ord_pos hu).mpr hu0).ne'
  have hd := (h.log_lt_of_reg hv hu ho hk.le).le.trans hl
  rw [m.speed, map_mul, hk, one_mul] at hd
  have ht := (h.log_lt_of_reg hv hu ho hx).le.trans hl
  rw [m.tilt] at ht
  have hc := reg_mul (reg_pow (hv.const_le n) 2)
    (v.map_sub_le (map_one v).le (unit_inv (unit_square (unit_square hk))).le)
  have h1 := v.map_sub_le ht (v.map_add_le (reg_pow hx 2) hc)
  rw [add_sub_cancel_left, map_div₀, unit_square hk, div_one, map_mul, hv.two_n m.nn, one_mul] at h1
  exact ⟨by simpa using v.map_add_le hd hx, h1⟩

end QS.PressurePlace
