module

public import QS.Defs.IndependentClock

@[expose] public section

namespace QS

open Pressure

/-- With dependent clocks either early pair can survive the four rows.
With the first pair and a cubic, both remaining P5 tests can fail.
See `statements/IndependentClockExclusion.md`. -/
def IndependentClockExclusion_witness : Prop :=
  (∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    d.AnalyticOn Set.univ ∧ d.MovesOn Set.univ ∧ P4 d Set.univ ∧
    (∀ l : ℝ, C d 4 3 l = 0) ∧ (∃ l : ℝ, C d 4 2 l ≠ 0) ∧ (∃ l : ℝ, Q d 4 l ≠ 0) ∧
    IsAlgebraic (d.pairClockField 0) (taylorAt d.k 0) ∧
    IsAlgebraic (d.clockField 0) (taylorAt d.k 0) ∧
    0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 ∧ 0 < d.profiles.pp ∧
    d.modes.AbsentOn Set.univ 2 2 ∧ d.modes.AbsentOn Set.univ 3 3 ∧
    ∀ l : ℝ, d.modes.ActiveAt l 1 1 ∧ d.modes.ActiveAt l 3 1) ∧
  (∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    d.AnalyticOn Set.univ ∧ d.MovesOn Set.univ ∧ P4 d Set.univ ∧
    (∀ l : ℝ, C d 4 3 l = 0) ∧
    IsAlgebraic (d.pairClockField 0) (taylorAt d.k 0) ∧
    IsAlgebraic (d.clockField 0) (taylorAt d.k 0) ∧
    0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 / 2 ∧
    d.profiles.pp = 0 ∧ d.profiles.pp2 ≠ 0 ∧
    ∀ l : ℝ, d.Gc l = 0 ∧ d.modes.ActiveAt l 2 2 ∧
      d.modes.a 4 2 l ^ 2 + d.modes.b 4 2 l ^ 2 = 1 ∧
      d.modes.a 4 4 l ^ 2 + d.modes.b 4 4 l ^ 2 = 1)

end QS
