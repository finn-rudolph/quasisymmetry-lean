module

public import QS.Defs.RankOneExamples

@[expose] public section

namespace QS

open FillingExample

/-- The physical equality case in statements/BinormalMixedRigidity.md.
The mixed cubic is nonzero and the reduced quartic vanishes. -/
def BinormalMixedRigidity_witness : Prop :=
  ∀ p₀ : ℝ, ∃ d, UnitControl mixedPrimitive id p₀ d ∧
    d.data.c.InL ∧ d.data.c.e = -2 ∧ d.data.c.higher 0 4 = 1 / 2 ∧
    d.data.MixedRowsOn Set.univ

end QS
