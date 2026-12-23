module

public import QS.Defs.PressureFifthSlots

@[expose] public section

namespace QS

open Pressure

/-- Every full-speed representation at P5 with the selection rule has H ≠ 0 or L ≠ 0.
See `statements/FullSpeedTest.md`. -/
def FullSpeedTest : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), J.Nonempty → IsPreconnected J → d.RegularOn J →
    d.CompatibleOn J → P5 d J → ∀ A ω l₀ U V : ℝ, d.HasConicOn J 1 A ω l₀ →
      d.HasLowerWaveOn J 1 A ω U V → ∀ t : FifthSlots d J ω, t.H ≠ 0 ∨ t.L A ≠ 0

end QS
