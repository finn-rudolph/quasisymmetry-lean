module

public import QS.Lib.ClockDivergentCode

/-! Termwise weight and support checks in the two slot conventions.
The weight checks for the quartic rows are already in ClockDiskInputWeightFour. -/

public section

namespace QS.ClockCurve.Curve.Divergent

open PressurePlace IntegerJet.Coeffs RowLift

-- Check all monomials of the five raw rows, including the 7811 terms of C₄₂.
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

theorem lower :
    (DiskWeight.check 2 jet_Q2_0 = true ∧ within 39 jet_Q2_0 = true) ∧
    (DiskWeight.check 3 jet_C32_0 = true ∧ within 39 jet_C32_0 = true) ∧
    (DiskWeight.check 3 jet_Q3_0 = true ∧ within 39 jet_Q3_0 = true) := by
  decide +kernel

theorem upper :
    within 48 Quartic.row42 = true ∧ within 48 Quartic.row = true := by
  decide +kernel

end QS.ClockCurve.Curve.Divergent
