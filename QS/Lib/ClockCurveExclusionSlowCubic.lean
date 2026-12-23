module

public import QS.Lib.ClockCurveExclusionSlowPoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coefficients of L times the Q row on a slow orbit. -/

@[expose] public section

namespace QS.ClockCurve.Low

noncomputable section

variable {F : Type*} [Field F]

def cubic (m v d t : F) :=
  (-9)*(d*f m v t-12*L m v t)*L m v t + (2-4*d)*(-9)*T m v t -
  6*(-9)*E m v t*L m v t + 2*(-9)*C m v t - 2*pp v d*L m v t +
  4*W v d*L m v t - 8*(-9)*W v d*G m v t + (-2*L m v t+4*E m v t)*W v d^2 +
  81*(2*G m v t*L m v t+J m v t-4*E m v t*G m v t-
    (2*X v t+8*P v t)*r*q m t*Gp m v t+4*r^2*Gpp m v t*L m v t)

def a₃ (m v d : F) := -21*d + 28*m*v - 14*m - 28*v + 132

def a₂ (m v d : F) :=
  (-41405*d^2 + 35280*d*m*v - 17640*d*m - 179928*d*v + 603116*d + 8820*m^2 +
    98784*m*v^2 - 430416*m*v + 190512*m - 239904*v^2 + 1335600*v - 2186672)/1176

def a₁ (m v d : F) :=
  -(-57967*d^2*v + 49392*d*m*v^2 + 4704*d*m*v - 30576*d*m - 296352*d*v^2 +
    859372*d*v - 89376*m^2*v^2 + 151116*m^2*v - 47040*m^2 + 197568*m*v^3 -
    548016*m*v^2 - 19152*m*v + 208320*m - 395136*v^3 + 2181648*v^2 -
    3163792*v)/1176

def a₀ (m v d : F) :=
  -(-24843*d^2*m*v - 8281*d^2*m + 16562*d^2*v + 21168*d*m^2*v^2 - 3528*d*m^2*v -
    7644*d*m^2 - 235200*d*m*v^2 + 392724*d*m*v + 112840*d*m + 61152*d*v^2 -
    225680*d*v + 12348*m^3*v - 1764*m^3 + 310464*m^2*v^3 - 580944*m^2*v^2 +
    156408*m^2*v + 52080*m^2 - 395136*m*v^3 + 1765008*m*v^2 - 1522032*m*v -
    384400*m + 56448*v^3 - 416640*v^2 + 768800*v)/1176

-- Expand the cubic and compare its four coefficients (about 40 monomials).
set_option maxHeartbeats 1200000 in
theorem cubic_eq [CharZero F] (m v d t : F) :
    cubic m v d t = a₃ m v d*t^3+a₂ m v d*t^2+a₁ m v d*t+a₀ m v d := by
  unfold cubic a₃ a₂ a₁ a₀ C pp b W Gpp Gp G J E T f L P X r q
  ring

theorem cubic_no (m v d : ℂ)
    (h₃ : a₃ m v d = 0) (h₂ : a₂ m v d = 0) (h₁ : a₁ m v d = 0)
    (h₀ : a₀ m v d = 0) : False := by
  unfold a₃ at h₃
  have hd : d = 4*m*v/3 - 2*m/3 - 4*v/3 + 44/7 := by linear_combination -h₃/21
  subst d
  apply no_slow m v
  · unfold R₂
    unfold a₂ at h₂
    linear_combination 9261*h₂
  · unfold R₁
    unfold a₁ at h₁
    linear_combination 9261*h₁
  · unfold R₀
    unfold a₀ at h₀
    linear_combination 9261*h₀

end

end QS.ClockCurve.Low
