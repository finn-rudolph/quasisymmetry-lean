module

public import QS.Defs.PressureFifthSlots

@[expose] public section

namespace QS

open Pressure

/-- Every half-speed representation at P5 with the selection rule has B ≠ 0.
See `statements/HalfSpeedTest.md`. -/
def HalfSpeedTest : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), J.Nonempty → IsPreconnected J → d.RegularOn J →
    d.CompatibleOn J → P5 d J → ∀ A ω l₀ U V : ℝ, d.HasConicOn J 2 A ω l₀ →
      d.HasLowerWaveOn J 2 A ω U V → ∀ t : FifthSlots d J ω, t.B A ≠ 0

end QS
