module

public import QS.Lib.ClockEndBalanceRatesCode

/-! The degree-three part of M only involves the first two oscillator pairs. -/

public section

namespace QS.ClockCurve.Curve.Rates

open ActiveClock Form RowLift Cap.Boundary Envelope

theorem M₁ : Cap.check Chart.fast.src mid.wt 3 jet_M_0 1 standard
    (m_eq (m₀ R Cap.Boundary.T)) = true := by decide +kernel

theorem M₂ : Cone.check Chart.inner.src weights 2 3 jet_M_0 1 standard
    (m_eq (m₀ Rates.L (.num 1))) = true := by decide +kernel

end QS.ClockCurve.Curve.Rates
