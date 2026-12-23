module

public import QS.Lib.ClockCurveExclusionPrincipal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two leading coefficients of F and V identify the chart
at a fixed place, even when either of the first pairs is absent. -/

public section

namespace QS.ClockCurve.Curve.FullAt

variable {u : Curve} {v : EndPlace u} {r L s M : ℂ}

theorem unique (h : FullAt v r L) (g : FullAt v s M) : r = s ∧ L = M := by
  have he := (v.small_inv v.pole).mul (v.reg.sub_mem g.f_top h.f_top)
  have hi : v.small (c (2*u.g*(r-s))) := by
    convert he using 1
    simp only [map_mul,map_sub,map_ofNat]
    have hz := u.nz
    field_simp
    ring
  have hh := mul_ne_zero two_ne_zero h.ng
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hi.const_zero).resolve_left hh)
  subst s
  have hl := (show v.small _ from g.v_top).sub h.v_top
  have hx : v.small (c (4*u.g*r*(L-M))) := by
    convert hl using 1
    simp only [map_mul,map_sub,map_ofNat,S,map_one]
    ring
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp hx.const_zero).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h.ng) h.nr))⟩

end QS.ClockCurve.Curve.FullAt
