module

public import QS.Lib.ClockEndBalanceIndicialPoly
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The matched second oscillator adds a third unknown. Modulo
seven the homogeneous cubic determinant has no projective root. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial

theorem no_seven : ∀ a b : ZMod 7,
    45*a^3+9*a^2*b-53*a*b^2-25*b^3 = 0 → a = 0 ∧ b = 0 := by decide +kernel

theorem no_cubic (l : ℚ) : 45*l^3+9*l^2-53*l-25 ≠ 0 := by
  intro h
  have hd : (l.den:ℚ) ≠ 0 := by exact_mod_cast l.den_ne_zero
  have hh : (45:ℤ)*l.num^3+9*l.num^2*l.den-53*l.num*(l.den:ℤ)^2-25*(l.den:ℤ)^3 = 0 := by
    have he : (45:ℚ)*l.num^3+9*(l.num:ℚ)^2*l.den-53*l.num*(l.den:ℚ)^2-25*(l.den:ℚ)^3 = 0 := by
      rw [← Rat.num_div_den l] at h
      field_simp at h
      linear_combination h
    exact_mod_cast he
  have ht := congrArg (fun n : ℤ => (n:ZMod 7)) hh
  push_cast at ht
  obtain ⟨hn,hd⟩ := no_seven _ _ ht
  have hn' : 7 ∣ l.num.natAbs := by
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
    exact Int.natAbs_dvd_natAbs.mpr hv
  have hv := Nat.dvd_gcd hn' ((ZMod.natCast_eq_zero_iff _ _).mp hd)
  rw [l.reduced.gcd_eq_one] at hv
  norm_num at hv

namespace System

variable {a b x v : ℂ} {l : ℚ}

theorem matched_homogeneous (h : System (2/3) 1 (-1/6) l a b 0 v)
    (hv : 6*(l:ℂ)*v+5*a = 0) (hl : -1 ≤ l) (hl' : l < 0) : a = 0 ∧ b = 0 ∧ v = 0 := by
  have hq := h.q
  have hc := h.c
  unfold qval at hq
  unfold cval at hc
  push_cast at hq hc
  have he : a-(2*l+5/3)*b = 0 := by
    have hn : (l:ℂ)+3 ≠ 0 := by exact_mod_cast (show l+3 ≠ 0 by linarith)
    apply mul_left_cancel₀ hn
    linear_combination 3*hq
  have hb : b = 0 := by
    have hn : ((45*l^3+9*l^2-53*l-25:ℚ):ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (no_cubic l)
    push_cast at hn
    simp only [pow_succ,pow_zero,Rat.cast_mul,Rat.cast_one] at hn
    apply mul_left_cancel₀ hn
    linear_combination 9*(l:ℂ)*hc-(3*(l:ℂ)*(13*l+14)-15)*he-3*hv
  rw [hb,mul_zero,sub_zero] at he
  rw [he,mul_zero,add_zero] at hv
  exact ⟨he,hb,(mul_eq_zero.mp hv).resolve_left
    (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hl'.ne))⟩

theorem matched_column (h : System (2/3) 1 (-1/6) (-1/3) a b x v)
    (hv : 6*((-1/3:ℚ):ℂ)*v+5*a = 0) : a = 0 ∧ b = -3*x/2 ∧ v = 0 := by
  have hq := h.q
  have hc := h.c
  unfold qval at hq
  unfold cval at hc
  push_cast at hq hc hv
  have ha : a = 0 := by linear_combination 3*(hc+hv-25*hq/4)/8
  refine ⟨ha,?_,?_⟩
  · linear_combination ha-9*hq/8
  linear_combination (5*ha-hv)/2

end System

end QS.ClockCurve.Curve.Rates.Indicial
