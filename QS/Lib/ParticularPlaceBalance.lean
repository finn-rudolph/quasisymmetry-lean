module

public import QS.Lib.ParticularPlaceWeighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w g : F} {r : PressureProfiles} {a b : ℂ}

open Rows

theorem Curve.diff_inv (h : Curve F k) (g : F) (hg : g ≠ 0) :
    h.diff g⁻¹ = - (h.diff g / g) * g⁻¹ := by
  have h1 : h.diff 1 = 0 := by simpa using h.diff_const 1
  have e := h.diff_mul g⁻¹ g
  rw [inv_mul_cancel₀ hg, h1] at e
  apply mul_right_cancel₀ hg
  rw [mul_assoc, inv_mul_cancel₀ hg, mul_one]
  rw [eq_neg_of_add_eq_zero_left e.symm, div_eq_inv_mul]

theorem Curve.log_inv (h : Curve F k) (hg : g ≠ 0)
    (hl : HasLimit v (t * (h.diff g / g)) a) :
    HasLimit v (t * (h.diff g⁻¹ / g⁻¹)) (-a) := by
  rw [h.diff_inv g hg, mul_div_cancel_right₀ _ (inv_ne_zero hg), mul_neg]
  exact hl.neg

theorem Rows.QIdentity.balance (hq : QIdentity h r x p Y)
    (l : Scale h v t) (hw : w ≠ 0) {X P H V A W R C U : ℂ}
    (ht : HasLimit v (t * (h.diff t / t)) a) (hb : HasLimit v (t * (h.diff w / w)) b)
    (hm : HasLimit v w W) (hx : HasLimit v (t * x) X) (hp : HasLimit v (t * p) P)
    (hh : HasLimit v (t * k⁻¹ ^ 2) H) (hy : HasLimit v (t ^ 2 * k⁻¹ ^ 2 * Y) V)
    (ha : HasLimit v (t * w * Y) A) (hk : HasLimit v (k ^ 2 * w) R)
    (hc : HasLimit v (w * (p ^ 2 + Y ^ 2)) C)
    (hu : HasLimit v (t * w * (Y * h.diff p - p * h.diff Y)) U) :
    weighted 0 W X P H V A R (-a * P) C (-b * C) (-(a + b) * (-b * C)) U
      r.n (dCoef r) (fCoef r) (r.b 1 1) r.I₂ r.pp = 0 := by
  have he := weighted_limit l.place l.zero hm hx hp hh hy ha hk (l.deriv l.ne ht hp)
    hc (l.deriv hw hb hc) (l.deriv_two hw hb ht hc) hu
    r.n (dCoef r) (fCoef r) (r.b 1 1) r.I₂ r.pp
  rw [hq.weighted_zero] at he
  exact he.unique (limit_zero.mpr (by simp)) l.place

end QS.PressurePlace
