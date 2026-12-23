module

public import QS.Defs.PressureFifthSlots

@[expose] public section

namespace QS

/-- P5, the transport selection rule and the local tests Π force constant curvature,
torsion and tilt on the entire connected interval.
See `statements/PressureP5Rigidity.md`. -/
def PressureP5Rigidity : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), J.Nonempty → IsPreconnected J →
    d.RegularOn J → d.CompatibleOn J → (Pressure.P5 d J ∧ Pressure.Pi d J) → d.ConstantOn J

end QS
