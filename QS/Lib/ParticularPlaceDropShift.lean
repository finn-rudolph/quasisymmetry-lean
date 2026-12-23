module

public import QS.Lib.ParticularPlaceMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w : F} {r : PressureProfiles} {b : ℚ} {g : ℂ}

open Face Rows

theorem Speed.regular_norm (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hk : v k < 1) (hb : b < -2) : v (p ^ 2 + Y ^ 2) ≤ 1 := by
  by_contra! hg
  have hd := (ord_pos m.nk).mpr hk
  have hh := (ord_neg (pole_ne hg)).mpr hg
  have he := l.norm_equation m hq hd.ne' hg ((sq_zero hk).trans hg)
  linarith only [hb, he, div_neg_of_neg_of_pos hh hd]

theorem Scale.signed_value (l : Scale h v t)
    (hj : J ^ 2 = -1) (hp : HasLimit v (t * p) 1) (hy : HasLimit v (t * Y) (-J))
    (hg : HasLimit v (w * (p ^ 2 + Y ^ 2)) g) :
    HasLimit v (w * t⁻¹ * (p - algebraMap ℂ F J * Y)) (g / 2) := by
  have hu := signed_unit l.place hj hp hy
  have hn := hu.unit l.place (by norm_num)
  have hn' := v.ne_zero_iff.mp (hn.symm ▸ (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0))
  have he := hg.div hu l.place (by norm_num)
  rwa [signed_norm l.ne hj, mul_left_comm, mul_div_cancel_left₀ _ hn', ← mul_assoc] at he

theorem Speed.shift (l : Speed h v x p t b) (m : Motion h n x p Y)
    (hk : v k < 1) (hj : J ^ 2 = -1) (hq : v (p - algebraMap ℂ F J * Y) ≤ 1) :
    v (x - algebraMap ℂ F (J * n) / k ^ 2) ≤ 1 := by
  let s := x - algebraMap ℂ F (J * n) / k ^ 2
  have hv := l.scale.place
  have he : t * h.diff s = t * s ^ 2 + t * (algebraMap ℂ F n) ^ 2 +
      (t * k⁻¹ ^ 2) * (2 * algebraMap ℂ F (J * n) * (p - algebraMap ℂ F J * Y)) := by
    unfold s
    rw [m.signed hj, inv_pow, div_eq_mul_inv (2 * _ * _)]
    ring
  have hs : v (t * s) < 1 := by
    unfold s
    rw [mul_sub, div_eq_mul_inv, ← inv_pow, mul_left_comm t (algebraMap ℂ F _)]
    exact v.map_sub_lt (limit_zero.mp l.tilt) (mul_small (hv.const_le _) (limit_zero.mp l.height))
  have h1 := (reg_mul l.scale.small.le (reg_pow (hv.const_le n) 2))
  have h2 := reg_mul (l.height.reg hv) (reg_mul (hv.two_n (mul_ne_zero (sign_ne hj) m.nn)).le hq)
  change v s ≤ 1
  by_contra! hp
  have h3 : v (t * s ^ 2) < v s := by
    rw [sq, ← mul_assoc, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_one.trans hp) hs
  have hd := h.log_eq hv m.nk ((ord_pos m.nk).mpr hk).ne' (pole_ne hp) (ord_ne_of_pole hp)
  have hh := v.map_add_lt (v.map_add_lt h3 (h1.trans_lt hp)) (h2.trans_lt hp)
  rw [← he, map_mul, hd, ← mul_assoc, ← map_mul, l.vel.unit hv one_ne_zero, one_mul] at hh
  exact lt_irrefl _ hh

end QS.PressurePlace
