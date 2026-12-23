module

public import QS.Defs.PressureConic

@[expose] public section

namespace QS

/-- With j₂ = 0, a first cubic in index three alone on a type 4/3 conic fails P5.
See `statements/ThirdSpeedExclusion.md`. -/
def ThirdSpeedExclusion : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), J.Nonempty → IsPreconnected J → d.RegularOn J →
    d.profiles.j₂ = 0 → ∀ A ω l₀ U V : ℝ, d.HasConicTypeOn J (4 / 3) A ω l₀ →
      d.HasLowerWaveOn J (4 / 3) A ω U V → 0 < U ^ 2 + V ^ 2 → ¬ Pressure.P5 d J

end QS
