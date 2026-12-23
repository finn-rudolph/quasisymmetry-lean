module

public import QS.Defs.RankOneExamples

@[expose] public section

namespace QS

open FillingExample

/-- Both kernel directions with positive sign and their doubled, reflected
counterparts with negative sign.
See `statements/RankOneCircle.md`. -/
def RankOneCircle_witness : Prop :=
  ∀ p₀ : ℝ, (∃ d, VerticalControl p₀ d) ∧ (∃ d, RadialControl p₀ d) ∧
    DoubledControl verticalPrimitive p₀ ∧ DoubledControl radialPrimitive p₀

end QS
