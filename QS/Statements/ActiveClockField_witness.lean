module

public import QS.Defs.PressureClock

@[expose] public section

namespace QS

/-- At a turn with A = 2, negative frequency and I₂/n = 1/6, the quadratic pair is
active at P4 despite a zero cosine coefficient. The pressure jets and shifted norm
vanish and curvature is algebraic over the clock.
See `statements/ActiveClockField.md`. -/
def ActiveClockField_witness : Prop :=
  ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    d.AnalyticOn Set.univ ∧ Pressure.P4 d Set.univ ∧
    d.profiles.pp = 0 ∧ d.profiles.pp2 = 0 ∧ d.profiles.pp4 = 0 ∧
    d.profiles.n < 0 ∧ d.profiles.n ^ 2 = 8 ∧ d.profiles.g * d.profiles.n = -1 / 2 ∧
    deriv d.k 0 = 0 ∧ iteratedDeriv 2 d.k 0 ≠ 0 ∧
    IsAlgebraic (d.clockField 0) (Pressure.taylorAt d.k 0) ∧
    d.modes.a 2 2 0 = 0 ∧
    ∀ l : ℝ, d.Gc l = 0 ∧ d.modes.a 2 2 l ^ 2 + d.modes.b 2 2 l ^ 2 = 1 / 54

end QS
