module

public import QS.Defs.DiskTransport

@[expose] public section

namespace QS

/-- Force balance gives the mean and two gauges. A nonzero homogeneous Taylor
coefficient forces an initial interval of constant rational transform with a
common clock for all pairs.
See `statements/RadialTransport.md`. -/
def RadialTransport : Prop :=
  ∀ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk),
    IsBoozerDisk U B p d →
      d.HasRadialForce ∧
      (∃ (e : BoozerDisk) (V : ℝ → ℝ),
        IsBoozerDisk U B p e ∧ d.IsGaugeChange e V ∧ e.InGauge) ∧
      (d.InGauge → ∃ c : TransportPairs, d.HasRadialSplit c)

end QS
