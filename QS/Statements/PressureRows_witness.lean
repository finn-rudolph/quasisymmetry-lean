module

public import QS.Defs.DiskGauges
public import QS.Defs.PressureProfiles

@[expose] public section

namespace QS

/-- Witnesses of statements/PressureRows.md. Physical input with pressure slope
and, for the increment comparison alone, six active slots on one clock. -/
def PressureRows_witness : Prop :=
  (∃ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
    IsBoozerDisk U B p d ∧ d.InGauge ∧ d.n < 0 ∧ BoozerDisk.slope d.pPhys 0 ≠ 0) ∧
  (∃ d : PressureData,
    let r := d.profiles
    d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧ d.RiccatiOn Set.univ ∧
    r.g = 1 ∧ r.n = -1 ∧ r.j₂ = 0 ∧ r.j₄ = 0 ∧ r.pp = 0 ∧ r.pp2 = 0 ∧ r.pp4 = 0 ∧
    ∀ j m : ℕ, j ≤ 4 → TransportPairs.slot j m →
      ∀ l : ℝ, d.modes.a j m l ^ 2 + d.modes.b j m l ^ 2 = 1)

end QS
