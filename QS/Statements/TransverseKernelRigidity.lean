module

public import QS.Defs.RankOneRows

@[expose] public section

namespace QS

/-- Periodic real data in gauge V satisfying all six rows after the algebraic
solves have constant curvature and torsion, including the zero-state and flat cases.
See `statements/TransverseKernelRigidity.md`. -/
def TransverseKernelRigidity : Prop :=
  ∀ (d : RankOne.Data) (L : ℝ), d.c.InV →
    d.RegularOn Set.univ → d.HasPeriod L → d.RiccatiOn Set.univ →
    d.TransverseRowsOn Set.univ → d.ConstantOn Set.univ

end QS
