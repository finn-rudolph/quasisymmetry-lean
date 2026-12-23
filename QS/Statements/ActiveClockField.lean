module

public import QS.Defs.PressureClock

@[expose] public section

namespace QS

open Pressure

/-- At P4, P5 or P6 an active pair of the tested degrees forces nonconstant Taylor
curvature and makes the clock algebraic over the field of curvature derivatives.
If curvature is algebraic over the clock, the data lie in one finite extension.
See `statements/ActiveClockField.md`. -/
def ActiveClockField : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), d.RegularOn J → d.CompatibleOn J →
    ∀ s ∈ J, ∀ r : ℕ, 2 ≤ r → r ≤ 4 → TaylorRowsThrough d s r → d.ActiveThroughAt s r →
      (∃ a : ℕ, 0 < a ∧ iteratedDeriv a d.k s ≠ 0) ∧
      IsAlgebraic (d.curvatureField s) (d.clockAt s) ∧
      IsAlgebraic (d.curvatureJetField s 4) (d.clockAt s) ∧
      (¬d.ActiveThroughAt s 2 → IsAlgebraic (d.curvatureJetField s 3) (d.clockAt s)) ∧
      IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s) ∧
      IsAlgebraic (d.curvatureClockField s) (taylorAt d.τ s) ∧
      (IsAlgebraic (d.clockField s) (taylorAt d.k s) → d.FiniteClockStateAt s r)

end QS
