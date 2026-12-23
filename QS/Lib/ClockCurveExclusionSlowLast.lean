module

public import QS.Lib.ClockCurveExclusionLowValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Final low-dimensional equations at speed −2/3. Clear the common numerical denominator 9261
after eliminating d. -/

@[expose] public section

namespace QS.ClockCurve.Low

noncomputable section

def R₂ (m v : ℂ) :=
  -209230*m^2*v^2 + 209230*m^2*v + 17150*m^2 - 322420*m*v^2 -
  225736*m*v + 193473*m - 579670*v^2 + 744156*v - 248670

def R₁ (m v : ℂ) :=
  292922*m^2*v^3 + 102214*m^2*v^2 - 641410*m^2*v + 209916*m^2 +
  451388*m*v^3 - 195958*m*v^2 + 282807*m*v - 127008*m +
  811538*v^3 - 1139292*v^2 + 411966*v

def R₀ (m v : ℂ) :=
  125538*m^3*v^3 - 83692*m^3*v^2 - 64484*m^3*v + 2744*m^3 -
  680512*m^2*v^3 + 1758750*m^2*v^2 - 748937*m^2*v + 14112*m^2 +
  811538*m*v^3 - 1024142*m*v^2 + 275886*m*v + 18144*m -
  34300*v^3 + 70560*v^2 - 36288*v

-- Buchberger reduction of the three explicit bivariate polynomials.
set_option maxHeartbeats 1200000 in
theorem no_slow (m v : ℂ) (h₂ : R₂ m v = 0) (h₁ : R₁ m v = 0) (h₀ : R₀ m v = 0) : False := by
  unfold R₂ at h₂
  unfold R₁ at h₁
  unfold R₀ at h₀
  grobner

end

end QS.ClockCurve.Low
