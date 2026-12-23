module

public import QS.Defs.IndependentClock

@[expose] public section

namespace QS

open Pressure

/-- A first-degree pair is active at P4 on a clock curve with zero pressure slope.
Under the Riccati equation alone, joint independence can occur with all six pairs.
See `statements/IndependentClockDimension.md`. -/
def IndependentClockDimension_witness : Prop :=
  (∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    d.AnalyticOn Set.univ ∧ P4 d Set.univ ∧
    0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 ∧
    d.profiles.pp = 0 ∧ d.profiles.pp2 = 0 ∧ d.profiles.pp4 = 0 ∧
    IsAlgebraic (d.pairClockField 0) (taylorAt d.k 0) ∧
    d.modes.a 1 1 0 = 0 ∧ d.modes.AbsentOn Set.univ 2 2 ∧
    ∀ l : ℝ, 0 < d.Gc l ∧ d.modes.ActiveAt l 1 1) ∧
  (∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    d.AnalyticOn Set.univ ∧ d.RiccatiOn Set.univ ∧
    d.profiles.g = 1 ∧ d.profiles.n = -1 ∧
    d.profiles.pp = 0 ∧ d.profiles.pp2 = 0 ∧ d.profiles.pp4 = 0 ∧
    Transcendental (d.pairClockField 0) (taylorAt d.k 0) ∧
    Transcendental (IntermediateField.adjoin ℂ {taylorAt d.k 0, d.pairClockAt 0})
      (taylorAt d.x 0) ∧
    ∀ j m : ℕ, j ≤ 4 → TransportPairs.slot j m →
      ∀ l : ℝ, d.modes.a j m l ^ 2 + d.modes.b j m l ^ 2 = 1)

end QS
