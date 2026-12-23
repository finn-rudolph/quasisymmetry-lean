module

public import QS.Defs.PhysicalPressureRows

@[expose] public section

namespace QS

/-- A gauged equilibrium disk gives the Riccati equation and all ten level-six
rows. For smooth inputs the newest pairs give the stated increments.
See `statements/PressureRows.md`. -/
def PressureRows : Prop :=
  (∀ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
    IsBoozerDisk U B p d → d.InGauge →
      ∃ c : TransportPairs, d.HasRadialSplit c ∧ d.HasPressureRows c) ∧
  (∀ (d : PressureData) (J : Set ℝ), d.RegularOn J → Pressure.HasIncrementsOn d J)

end QS
