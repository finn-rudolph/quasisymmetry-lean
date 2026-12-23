module

public import QS.Lib.ParticularPlaceSpeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles}

open Rows

theorem speed_size (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hv : IsPlace v) (hk : ord v k ≠ 0)
    (hl : 1 < v (p - x)) (hx : v x < v (p - x))
    (hh : v (k⁻¹ ^ 2) < v (p - x)) :
    v Y ≤ max (v k) (v (p - x)) := by
  by_contra! hy
  have h₁ := (le_max_left _ _).trans_lt hy
  have h₂ := (le_max_right _ _).trans_lt hy
  have l := m.speed_chart hv hk hl hx hh
  have hp : v p ≤ v (p - x) := by
    have he := v.map_add_le (show v (p - x) ≤ v (p - x) from le_rfl) hx.le
    rwa [sub_add_cancel] at he
  have hY := hl.trans h₂
  have hq' := l.spin_size m hq hg rfl hk (hp.trans_lt h₂) hY h₁
  have h3 := (ord_neg (pole_ne hl)).mpr hl
  have h4 := (ord_neg (pole_ne hY)).mpr hY
  rcases hk.lt_or_gt with hk | hk
  · have h5 : 1 < ord v Y / ord v k := by
      rw [lt_div_iff_of_neg hk, one_mul, ord_lt (pole_ne hY) m.nk]
      exact h₁
    linarith only [h5, hq', div_pos_of_neg_of_neg h3 hk]
  · linarith only [hq', div_neg_of_neg_of_pos h3 hk, div_neg_of_neg_of_pos h4 hk]

theorem weak_speed (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hv : IsPlace v) (hk : 1 < v k)
    (hx : v x ≤ 1) (hl : 1 < v (p - x)) (hL : v (p - x) ≤ v k) :
    v Y ≤ v k := by
  have hh := reg_pow ((limit_inv_pole hk).reg hv) 2
  simpa only [max_eq_left hL] using speed_size m hq hg hv (ord_ne_of_pole hk) hl
    (hx.trans_lt hl) (hh.trans_lt hl)

end QS.PressurePlace
