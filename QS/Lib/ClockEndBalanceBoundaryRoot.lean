module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Eliminate the possible resonant modes at the K scale.
The case without matching modes needs only Q₂ and C₃₂. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Cap.Boundary

noncomputable section

def F (r s a : ℂ) :=
  4*a*(r-s-1) + (s^2-1)^2*(16*r^2+22*r*s+s^2-4)

def G (r s a b : ℂ) :=
  2*a*(s-1)*(4*r*s+6*r-22*s^2-49*s-27) + 24*b +
    (s^2-1)^2*(-256*r^4-288*r^3*s+248*r^2*s^2-112*r^2+324*r*s^3-336*r*s+11*s^4-67*s^2+56)

def H (r s a b : ℂ) :=
  12*a^2 + a*(s-1)*(192*r^2*s^2+240*r^2*s+48*r^2-246*r*s^3-278*r*s^2-30*r*s-6*r-
    12*s^4-109*s^3-121*s^2+21*s+45) + 24*b*(2*r-2*s-3) +
    (s^2-1)^2*(1024*r^5*s+4992*r^4*s^2-3072*r^4+7360*r^3*s^3-7040*r^3*s+
      3720*r^2*s^4-5736*r^2*s^2+1656*r^2+199*r*s^5-1502*r*s^3+1339*r*s+
      3*s^6-18*s^4+126*s^2-111)

private theorem no_match {r : ℚ} {s : ℂ} (hr : 0 < r)
    (hf : F r s 0 = 0) (hg : G r s 0 0 = 0) : s^2 = 1 := by
  by_contra h
  have hn := pow_ne_zero 2 (sub_ne_zero.mpr h)
  simp only [F,G,mul_zero,zero_mul,zero_add] at hf hg
  have hp := (mul_eq_zero.mp hf).resolve_left hn
  have hq := (mul_eq_zero.mp hg).resolve_left hn
  let z := (r:ℂ)
  let a := 6084*z^3+83*z
  let b := 4576*z^4-1112*z^2-6
  have hl : a*s+b = 0 := by
    unfold a b z
    linear_combination (hq - (11*s^2+82*r*s-1732*(r:ℂ)^2-23)*hp)/6
  have he : (2*z-3)*(2*z+3)*(8*z-1)*(8*z+1)*(676*z^4-26*z^2+1) = 0 := by
    have hh : a^2*(16*z^2-4)+b^2-22*z*b*a = 0 := by
      unfold z
      linear_combination a^2*hp + (b-a*s-22*r*a)*hl
    unfold a b at hh
    linear_combination hh/4
  have ht : (2*r-3)*(2*r+3)*(8*r-1)*(8*r+1)*(676*r^4-26*r^2+1) = 0 := by
    unfold z at he
    apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
    push_cast
    exact he
  have hq' : 0 < 676*r^4-26*r^2+1 := by nlinarith [sq_nonneg (52*r^2-1)]
  simp only [mul_eq_zero,hq'.ne',show 8*r+1 ≠ 0 by linarith,show 2*r+3 ≠ 0 by linarith,
    or_false] at ht
  unfold a b z at hl
  apply h
  rcases ht with ht | ht
  · rw [show r = 3/2 by linarith] at hl
    push_cast at hl
    have hs : s = -1 := by linear_combination hl/20658
    rw [hs]; norm_num
  · rw [show r = 1/8 by linarith] at hl
    push_cast at hl
    have hs : s = 1 := by linear_combination 128*hl/2849
    rw [hs]; norm_num

private theorem first {s a : ℂ} (hf : F (1/4) s a = 0)
    (hg : G (1/4) s a 0 = 0) (hh : H (1/4) s a 0 = 0) : s^2 = 1 := by
  by_contra h
  have hs : s-1 ≠ 0 := by intro e; apply h; rw [sub_eq_zero.mp e,one_pow]
  unfold F at hf
  unfold G at hg
  have he : 9*(s^2-1)^3*(s-1)*(7*s-1) = 0 := by
    linear_combination (4*s+3)*hg + (-44*s^3-52*s^2+45*s+51)*hf
  have hx := (mul_eq_zero.mp he).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr h))) hs)
  have h₁ : s = 1/7 := by linear_combination hx/7
  rw [h₁] at hf hh
  have ha : a = -49536/84035 := by linear_combination -7*hf/25
  norm_num [H,ha] at hh

private theorem second {s b : ℂ} (hf : F (1/3) s 0 = 0)
    (hg : G (1/3) s 0 b = 0) (hh : H (1/3) s 0 b = 0) : s^2 = 1 := by
  by_contra h
  unfold F at hf
  unfold G at hg
  unfold H at hh
  have he : (s^2-1)^2*(3994727-13655367*s) = 0 := by
    linear_combination 243*(hh - (2/3-2*s-3)*hg) -
      9*(81*s^4+1791*s^3+4245*s^2-28634*s+198165)*hf
  have hx := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h))
  have hs : s = 3994727/13655367 := by linear_combination -hx/13655367
  norm_num [hs] at hf

theorem root {r : ℚ} {s a b : ℂ} (hr : 0 < r)
    (ha : a ≠ 0 → 4*r = 1) (hb : b ≠ 0 → 6*r = 2)
    (hf : F r s a = 0) (hg : G r s a b = 0) (hh : H r s a b = 0) :
    s^2 = 1 := by
  by_cases h₁ : a = 0
  · subst a
    by_cases h₂ : b = 0
    · subst b
      exact no_match hr hf hg
    rw [show r = 1/3 by linarith [hb h₂]] at hf hg hh
    push_cast at hf hg hh
    exact second hf hg hh
  have h₂ : b = 0 := by by_contra h; linarith [ha h₁,hb h]
  subst b
  rw [show r = 1/4 by linarith [ha h₁]] at hf hg hh
  push_cast at hf hg hh
  exact first hf hg hh

end

end QS.ClockCurve.Curve.Cap.Boundary
