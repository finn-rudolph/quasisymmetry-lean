module

public import QS.Lib.ClockEndBalanceIndicialPoly
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Factor the homogeneous Q and C determinant. The 7/16 case
has one exceptional index where M will be needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

noncomputable section

def det (r s g l : ℂ) :=
  (4*g+1)*(16*l^2*g-l^2+32*l*r*g+66*l*s*g-l*s+9*r^2+150*r*s*g-13*r*s-42*g+4)
  - 2*g*(2*l+4*r-s)*(16*l*g+7*l+18*r+74*s*g+5*s)

namespace System

variable {a b g x v : ℂ} {l r s : ℚ}

theorem homogeneous (h : System r s g l a b 0 0) (hs : s = 1 ∨ s = -1)
    (hl : -2 < l) (hl' : l < 0) (hg : 4*g+1 ≠ 0) (hd : det r s g l ≠ 0) :
    a = 0 ∧ b = 0 := by
  have hq := h.q
  have hc := h.c
  unfold qval at hq
  unfold cval at hc
  have hn : (l:ℂ)+3*s ≠ 0 := by
    exact_mod_cast (show l+3*s ≠ 0 by rcases hs with h|h <;> linarith)
  have hv : (s:ℂ)^2 = 1 := by rcases hs with he|he <;> simp [he]
  have he : (4*g+1)*a+2*g*(2*l+4*r-s)*b = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination hq-6*g*b*hv
  have hb : b = 0 := by
    apply mul_left_cancel₀ hd
    unfold det
    linear_combination (4*g+1)*hc-(16*(l:ℂ)*g+7*l+18*r+74*s*g+5*s)*he
  rw [hb,mul_zero,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left hg,hb⟩

theorem neg (h : System 1 (-1) (13/2) l a b 0 0) (hl : -1 ≤ l) (hl' : l < 0) :
    a = 0 ∧ b = 0 := by
  apply h.homogeneous (Or.inr rfl) (by linarith) hl' (by norm_num)
  have hh : det (1:ℚ) (-1:ℚ) (13/2) l = -3*(35*(l:ℂ)^2+329*l+858) := by
    unfold det
    push_cast
    ring
  rw [hh]
  apply mul_ne_zero (by norm_num)
  have hh : ((35*l^2+329*l+858:ℚ):ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (show 35*l^2+329*l+858 ≠ 0 by nlinarith [sq_nonneg l])
  rw [pow_two] at hh ⊢
  push_cast at hh
  exact hh

theorem third (h : System (3/4) 1 (-11/8) l a b 0 0)
    (hl : -9/8 ≤ l) (hl' : l < 0) : a = 0 ∧ b = 0 := by
  apply h.homogeneous (Or.inl rfl) (by linarith) hl' (by norm_num)
  have hh : det (3/4:ℚ) (1:ℚ) (-11/8) l = 3*(112*(l:ℂ)^2+112*l-99)/16 := by
    unfold det
    push_cast
    ring
  rw [hh]
  apply div_ne_zero _ (by norm_num)
  apply mul_ne_zero (by norm_num)
  have hh : ((112*l^2+112*l-99:ℚ):ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (show 112*l^2+112*l-99 ≠ 0 by nlinarith)
  rw [pow_two] at hh ⊢
  push_cast at hh
  exact hh

theorem seven (h : System (7/16) 1 (1/32) l a b 0 0)
    (hl : -21/32 ≤ l) (hl' : l < 0) (he : l ≠ -9/16) : a = 0 ∧ b = 0 := by
  apply h.homogeneous (Or.inl rfl) (by linarith) hl' (by norm_num)
  have hh : det (7/16:ℚ) (1:ℚ) (1/32) l =
      -3*(16*(l:ℂ)-3)*(16*l+9)/512 := by
    unfold det
    push_cast
    ring
  rw [hh]
  apply div_ne_zero _ (by norm_num)
  apply mul_ne_zero (mul_ne_zero (by norm_num) _)
  · exact_mod_cast (show 16*l+9 ≠ 0 by intro e; apply he; linarith)
  · exact_mod_cast (show 16*l-3 ≠ 0 by linarith)

theorem seven_pivot (h : System (7/16) 1 (1/32) (-9/16) a b 0 0) :
    elim (7/16) (1/32) (-9/16) a b 0 = 0 ∧ a = b/48 := by
  have he := h.q
  unfold qval at he
  push_cast at he
  constructor
  · unfold elim
    linear_combination 32*he/39
  linear_combination 128*he/351

theorem seven_kill (h : System (7/16) 1 (1/32) (-9/16) a b 0 0)
    (hm : mval (7/16) (1/32) (-9/16) a b 0 0 = 0) : a = 0 ∧ b = 0 := by
  have ha := h.seven_pivot.2
  rw [ha] at hm
  have hh : mval (7/16) (1/32) (-9/16) (b/48) b 0 0 =
      mval (7/16) (1/32) (-9/16) (1/48) 1 0 0 * b := by unfold mval; ring
  rw [hh] at hm
  have hb := (mul_eq_zero.mp hm).resolve_left (by norm_num [mval])
  simp [ha,hb]

theorem third_first (h : System (3/4) 1 (-11/8) (-1/2) a b x 0) :
    a = -35*x/381 ∧ b = -4*x/127 := by
  have h₀ : System (3/4) 1 (-11/8) (-1/2) (a- -35*x/381) (b- -4*x/127) 0 0 := by
    have hq := h.q
    have hc := h.c
    unfold qval at hq
    unfold cval at hc
    constructor
    · unfold qval
      push_cast at *
      linear_combination hq
    unfold cval
    push_cast at *
    linear_combination hc
  obtain ⟨h₁,h₂⟩ := h₀.third (by norm_num) (by norm_num)
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩

theorem third_second (h : System (3/4) 1 (-11/8) (-1/4) a b 0 v) :
    a = 11*v/30 ∧ b = -2*v/5 := by
  have h₀ : System (3/4) 1 (-11/8) (-1/4) (a-11*v/30) (b- -2*v/5) 0 0 := by
    have hq := h.q
    have hc := h.c
    unfold qval at hq
    unfold cval at hc
    constructor
    · unfold qval
      push_cast at *
      linear_combination hq
    unfold cval
    push_cast at *
    linear_combination hc
  obtain ⟨h₁,h₂⟩ := h₀.third (by norm_num) (by norm_num)
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩

end System

end

end QS.ClockCurve.Curve.Rates.Indicial
