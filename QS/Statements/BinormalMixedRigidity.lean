module

public import QS.Defs.RankOneRows

@[expose] public section

namespace QS

/-- In gauge L with nonzero mixed cubic, the given rows force constant curvature
and torsion on an open interval, including the equality case H₀₄ = e²/8.
See `statements/BinormalMixedRigidity.md`. -/
def BinormalMixedRigidity : Prop :=
  ∀ (d : RankOne.Data) (J : Set ℝ), J.Nonempty → IsPreconnected J →
    d.c.InL → d.c.e ≠ 0 → d.RegularOn J → d.RiccatiOn J →
    d.MixedRowsOn J → d.ConstantOn J

end QS
