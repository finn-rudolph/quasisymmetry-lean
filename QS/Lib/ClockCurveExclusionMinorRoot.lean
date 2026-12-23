module

public import QS.Lib.ClockCurveExclusionIndicial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Two leading linear forms of Q and C at full speed, normalized
by −2n(s−3) and −6n. Their determinant is minus the indicial polynomial. -/

@[expose] public section

namespace QS.ClockCurve.Curve

noncomputable section

def Response (n t a b s : ℂ) :=
  Complex.I*a*(4*t^2+1)+n*b*(t*(4*s-6)) = 0 ∧
  Complex.I*a*(t*(16*s*t^2+7*s-74*t^2-23))+
    n*b*(16*s^2*t^2-s^2-98*s*t^2+s+108*t^2) = 0

namespace Response

variable {n t a b : ℂ} {s : ℚ}

theorem invert (h : Response n t a b s) (hn : n ≠ 0) (hd : det (t^2) s ≠ 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · apply (mul_eq_zero.mp (show det (t^2) s*a = 0 from ?_)).resolve_left hd
    apply mul_left_cancel₀ Complex.I_ne_zero
    unfold det
    linear_combination
      -(16*(s:ℂ)^2*t^2-s^2-98*s*t^2+s+108*t^2)*h₁ + (t*(4*s-6))*h₂
  · apply (mul_eq_zero.mp (show det (t^2) s*b = 0 from ?_)).resolve_left hd
    apply mul_left_cancel₀ hn
    unfold det
    linear_combination t*(16*(s:ℂ)*t^2+7*s-74*t^2-23)*h₁ - (4*t^2+1)*h₂

theorem below (h : Response n t 1 0 s) (ht : t ≠ 0) (hs : s < 1) : False := by
  obtain ⟨h₁,h₂⟩ := h
  have he : Complex.I*t*(3*(s:ℂ)-9/2) = 0 := by
    linear_combination h₂ - t*(4*(s:ℂ)-37/2)*h₁
  have hh := (mul_eq_zero.mp he).resolve_left (mul_ne_zero Complex.I_ne_zero ht)
  have hr : 3*s-9/2 = 0 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact hh
  linarith

end Response

end

end QS.ClockCurve.Curve

end

/-! A second necessary determinant for a fractional correction. -/

@[expose] public section

namespace QS.ClockCurve.Curve

noncomputable section

def ThirdResponse (n t a b s : ℂ) :=
  Complex.I*a*((232*s-852)*t^4+(64*s-184)*t^2+2)+
    n*b*(t*((248*s^2-1280*s+1324)*t^2-6*s^2+22*s-44)) = 0

def detM (g s : ℂ) :=
  (64*s^2-320*s+184)*g^2+(-32*s^2-72*s+44)*g-6*s^2+14*s-32

theorem Response.third {n t a b s : ℂ} (h : Response n t a b s)
    (hm : ThirdResponse n t a b s) (hn : n ≠ 0) (ht : t ≠ 0)
    (hne : ¬ (a = 0 ∧ b = 0)) : detM (t^2) s = 0 := by
  by_contra hd
  apply hne
  have hq := h.1
  unfold ThirdResponse at hm
  constructor
  · apply (mul_eq_zero.mp (show detM (t^2) s*a = 0 from ?_)).resolve_left hd
    apply mul_left_cancel₀ (mul_ne_zero ht Complex.I_ne_zero)
    unfold detM
    linear_combination t*((248*s^2-1280*s+1324)*t^2-6*s^2+22*s-44)*hq -
      (t*(4*s-6))*hm
  · apply (mul_eq_zero.mp (show detM (t^2) s*b = 0 from ?_)).resolve_left hd
    apply mul_left_cancel₀ (mul_ne_zero ht hn)
    unfold detM
    linear_combination (4*t^2+1)*hm - ((232*s-852)*t^4+(64*s-184)*t^2+2)*hq

end

end QS.ClockCurve.Curve

end

/-! The Q,C and Q,M minors alone force the unique possible
noninteger exponent between one and two. -/

public section

namespace QS.ClockCurve.Curve

private theorem eliminate {x g : ℂ} (hx : x-4 ≠ 0)
    (hd : 12*g^2+(16*x^2-40*x+30)*g+x^2-x = 0) (hm : detM g x = 0) :
    (x-2)*(2*x-3)^2*(5*x-3)*(4*x^2-8*x+7) = 0 := by
  let a := 32*x^3-112*x^2+116*x-39
  let b := 2*x^3-4*x^2+2*x-3
  let t := 16*x^2-40*x+30
  have hh : a*g+b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-32:ℂ) ≠ 0) hx)
    unfold a b
    unfold detM at hm
    linear_combination 12*hm - (64*x^2-320*x+184)*hd
  have he : 12*b^2-t*a*b+(x^2-x)*a^2 = 0 := by
    unfold t
    linear_combination a^2*hd+(12*(b-a*g)-(16*x^2-40*x+30)*a)*hh
  unfold a b t at he
  linear_combination -he/9

theorem lower_root {s : ℚ} {g : ℂ} (h : s < 1)
    (hd : det g s = 0) (hm : detM g s = 0) : s = 3/5 ∧ g = -1 := by
  have hs : (s:ℂ)-4 ≠ 0 := by
    exact_mod_cast (by linarith : s-4 ≠ 0)
  have he := eliminate hs hd hm
  have hr : (s-2)*(2*s-3)^2*(5*s-3)*(4*s^2-8*s+7) = 0 := by exact_mod_cast he
  have hn : 4*s^2-8*s+7 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (s-1)])
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hn)).resolve_left
    (mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith)))
  have ha : s = 3/5 := by linarith
  refine ⟨ha,?_⟩
  rw [det,ha] at hd
  rw [detM,ha] at hm
  push_cast at hd hm
  linear_combination (12*hm - (64*(3/5)^2-320*(3/5)+184)*hd) / (-32*(3/5-4)*(-351/125))

theorem minor_root {s : ℚ} {g : ℂ} (h₁ : 1 < s) (h₂ : s < 2)
    (hd : det g s = 0) (hm : detM g s = 0) : s = 3/2 ∧ g = -1/4 := by
  have hs : (s:ℂ)-4 ≠ 0 := by
    exact_mod_cast (by linarith : s-4 ≠ 0)
  have he := eliminate hs hd hm
  have hr : (s-2)*(2*s-3)^2*(5*s-3)*(4*s^2-8*s+7) = 0 := by exact_mod_cast he
  have hn : 4*s^2-8*s+7 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (s-1)])
  have hh := sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hr).resolve_right hn)).resolve_right (by linarith))).resolve_left
      (by linarith))
  have ha : s = 3/2 := by linarith
  refine ⟨ha,?_⟩
  rw [det,ha] at hd
  push_cast at hd
  have hb : (g+1/4)^2 = 0 := by linear_combination hd/12
  linear_combination sq_eq_zero_iff.mp hb

end QS.ClockCurve.Curve
