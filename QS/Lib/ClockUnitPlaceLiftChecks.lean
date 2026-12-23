module

public import QS.Lib.ClockUnitPlaceLiftCode

/-! Fractional and integer coefficient checks where curvature is a unit. -/

public section

namespace QS.ClockCurve.Curve.UnitPlace.Lift

theorem q_ok : eqn (q false) qTest = true := by decide +kernel
theorem c_ok : eqn (cRow false) cTest = true := by decide +kernel
theorem m_ok : eqn (mRow false) mTest = true := by decide +kernel
theorem projectM : eqn combM (projected detM) = true := by decide +kernel
theorem projectN : eqn combN (projected detN) = true := by decide +kernel

theorem checks : Checks := ⟨q_ok,c_ok,m_ok,projectM,projectN⟩

end QS.ClockCurve.Curve.UnitPlace.Lift
