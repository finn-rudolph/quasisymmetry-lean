module

public import QS.Proofs.PlaceSpinLiftSpinCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! No common zero of the two minors in the interval through 1/2.
Taking the determinant of two quadratic equations in g avoids
the higher row in this order comparison. -/

public section

namespace QS.PressurePlace.LiftJet.Spin

private theorem resultant {a b c d e f g : ℂ}
    (h : a*g^2+b*g+c = 0) (k : d*g^2+e*g+f = 0) :
    (d*c-a*f)^2 - (d*b-a*e)*(e*c-b*f) = 0 := by
  have h₁ : d*c-a*f = -(d*b-a*e)*g := by linear_combination d*h-a*k
  have h₂ : e*c-b*f = (d*b-a*e)*g^2 := by linear_combination e*h-b*k
  rw [h₁,h₂]; ring

theorem full_cut {R : ℚ} (hR : R ≤ 1/2) {g : ℂ}
    (hc : (R:ℂ)^2 - R + g * (16*(R:ℂ)^2 - 40*R + 30 + 12*g) = 0)
    (hm : -3*(R:ℂ)^2 + 7*R -16 + g *
      (-16*(R:ℂ)^2 -36*R + 22 + g*(32*(R:ℂ)^2 -160*R+92)) = 0) : False := by
  have he := resultant (g := g) (a := 12) (b := 16*(R:ℂ)^2-40*R+30)
    (c := (R:ℂ)^2-R) (d := 32*(R:ℂ)^2-160*R+92) (e := -16*(R:ℂ)^2-36*R+22)
    (f := -3*(R:ℂ)^2+7*R-16) (by linear_combination hc) (by linear_combination hm)
  have he' : -192*((R:ℂ)-4)^2*(R-2)*(2*R-3)^2*(5*R-3)*(4*R^2-8*R+7) = 0 := by
    linear_combination he
  have hf : -192*(R-4)^2*(R-2)*(2*R-3)^2*(5*R-3)*(4*R^2-8*R+7) = 0 := by
    exact_mod_cast he'
  have hg : 0 < 4*R^2-8*R+7 := by nlinarith [sq_nonneg (R-1)]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hf
  rcases hf with ((((_ | h) | h) | h) | h) | h <;> norm_num at * <;> linarith

theorem slow_cut {R : ℚ} (hp : 0 < R) (hR : R ≤ 1/2)
    (hc : 10*(R:ℂ)^2 - 7*R - 21 = 0) : False := by
  have he : 10*R^2 - 7*R - 21 = 0 := by exact_mod_cast hc
  nlinarith

theorem seven_cut {R : ℚ} (hp : 0 < R)
    (hc : (7*(R:ℂ)-9)*(7*R+3) = 0)
    (hm : 1813*(R:ℂ)^2+7280*R-41232 = 0) : False := by
  rcases mul_eq_zero.mp hc with he | he
  · rw [show (R:ℂ) = 9/7 by linear_combination he/7] at hm
    norm_num at hm
  · have hh : 7*R+3 = 0 := by exact_mod_cast he
    linarith

end QS.PressurePlace.LiftJet.Spin
