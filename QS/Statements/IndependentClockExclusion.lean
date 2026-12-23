module

public import QS.Defs.IndependentClock

@[expose] public section

namespace QS

open Pressure

/-- For real Taylor data, P4 and C₄₃ = 0 force curvature to be algebraic
over both clocks if either early pair is active.
See `statements/IndependentClockExclusion.md`. -/
def IndependentClockExclusion : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), d.RegularOn J → d.CompatibleOn J →
    ∀ s ∈ J, TaylorRowsThrough d s 2 → taylorAt (C d 4 3) s = 0 →
      d.ActiveThroughAt s 2 →
        IsAlgebraic (d.pairClockField s) (taylorAt d.k s) ∧
        IsAlgebraic (d.clockField s) (taylorAt d.k s)

end QS
