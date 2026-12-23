module

public import QS.Defs.DiskTransport

@[expose] public section

namespace QS

open BoozerDisk

/-- statements/RadialTransport.md, witnesses. Both gauges can need correction.
The isolated homogeneous transport law admits an active second harmonic. -/
def RadialTransport_witness : Prop :=
  (∃ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
    IsBoozerDisk U B p d ∧ d.n < 0 ∧ slope d.pPhys 0 ≠ 0 ∧
    d.c03 ≠ 0 ∧ mean d.β 0 ≠ 0) ∧
  (∃ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
    IsBoozerDisk U B p d ∧ d.n < 0 ∧ slope d.pPhys 0 ≠ 0 ∧ d.InGauge) ∧
  (let f := fun y : ℝ × ℝ × ℝ =>
     (y.2.1 ^ 2 - y.2.2 ^ 2) * Real.cos y.1 - 2 * y.2.1 * y.2.2 * Real.sin y.1
   IsTransported 1 1 (fun _ => -1 / 2) f ∧ radialJet f 2 0 0 = 1)

end QS
