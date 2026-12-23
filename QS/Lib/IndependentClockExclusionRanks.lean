module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Linear tests for common zeros of the two minors after removing the S-3 factor. We eliminate
the spin square by a 2 by 2 determinant, including the zero-rate comparison in the same test. -/

@[expose] public section

namespace QS.ClockExclusion.Rank

noncomputable section

variable {K : Type*} [Field K]

theorem resultant {a b c d e f g : K}
    (hq : a*g^2+b*g+c = 0) (hm : d*g^2+e*g+f = 0) :
    (a*f-d*c)^2-(a*e-d*b)*(b*f-e*c) = 0 := by
  have h₁ : (a*e-d*b)*g + (a*f-d*c) = 0 := by linear_combination a*hm-d*hq
  have h₂ : b*f-e*c = (a*e-d*b)*g^2 := by linear_combination b*hm-e*hq
  rw [h₂]
  linear_combination (a*f-d*c-(a*e-d*b)*g)*h₁

def B (s : K) := 16*s^2 - 40*s + 30
def C (s : K) := s^2 - s
def D (s : K) := 32*s^2 - 160*s + 92
def E (s : K) := -16*s^2 - 36*s + 22
def F (s : K) := -3*s^2 + 7*s - 16

def factor (s : K) :=
  -192*(s-4)^2*(s-2)*(2*s-3)^2*(5*s-3)*(4*s^2-8*s+7)

theorem full {s g : K}
    (hq : 12*g^2 + B s*g + C s = 0) (hm : D s*g^2 + E s*g + F s = 0) :
    factor s = 0 := by
  have hh := resultant hq hm
  convert hh using 1
  unfold factor B C D E F
  ring

theorem low {s : ℚ} (hs : s < 3/5) : factor (s:ℂ) ≠ 0 := by
  have hf : factor s ≠ 0 := by
    unfold factor
    have hp : 0 < 4*s^2-8*s+7 := by nlinarith [sq_nonneg (s-1)]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero _ ?_)) ?_) (pow_ne_zero _ ?_)) ?_) hp.ne' <;>
      exact ne_of_lt (by linarith)
  unfold factor at *
  exact_mod_cast hf

theorem full_rank {s : ℚ} {g : ℂ} (hs : s < 3/5)
    (hq : 12*g^2 + B (s:ℂ)*g + C (s:ℂ) = 0)
    (hm : D (s:ℂ)*g^2 + E (s:ℂ)*g + F (s:ℂ) = 0) :
    False := low hs (full hq hm)

theorem thirds {s : ℂ} (hq : 15*s^2-7*s-14 = 0) (hm : 45*s^2-25*s-26 = 0) :
    False := by
  have he : s = 4 := by linear_combination (3/4)*hq - (1/4)*hm
  rw [he] at hq
  norm_num at hq

theorem sixteenths {s : ℂ} (hq : (16*s-9)*(16*s+3) = 0)
    (hm : 592*s^2+1040*s-2577 = 0) : False := by
  rcases mul_eq_zero.mp hq with h | h
  · have he : s = 9/16 := by linear_combination h/16
    rw [he] at hm
    norm_num at hm
  have he : s = -3/16 := by linear_combination h/16
  rw [he] at hm
  norm_num at hm

end
end QS.ClockExclusion.Rank
