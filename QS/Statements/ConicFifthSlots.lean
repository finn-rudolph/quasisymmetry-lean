module

public import QS.Defs.ConicFifthValues
public import QS.Defs.PressureFifthSlots

@[expose] public section

namespace QS

open Pressure

/-- On a compatible P5 conic of type 1 or 2 with its lower wave, the fifth rows
admit representations realizing the stated polynomials in the lower inputs.
See `statements/ConicFifthSlots.md`. -/
def ConicFifthSlots : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), J.Nonempty → IsPreconnected J → d.RegularOn J →
    d.CompatibleOn J → P5 d J → ∀ a A ω l₀ U V : ℝ, d.HasConicOn J a A ω l₀ →
      d.HasLowerWaveOn J a A ω U V →
      ∃ t : FifthSlots d J ω,
        (a = 1 → t.H = FifthValues.H d.profiles A ω U V ∧
          t.L A = FifthValues.L d.profiles A ω U V) ∧
        (a = 2 → t.B A = FifthValues.B d.profiles A ω U V)

end QS
