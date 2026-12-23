module

public import QS.Defs.IndependentClock
import QS.Proofs.ClockQuadraticExampleChecks
import QS.Proofs.ClockQuadraticExampleInputs
import QS.Proofs.ClockQuadraticExampleClocks

/-! The matched quadratic conic supplies the second example of `IndependentClockExclusion` and the
moving example of `PressureP5Rigidity`. -/

public section

namespace QS.ClockQuadraticExample

open Pressure

/-- The same data work at every center, including the turn at zero. -/
theorem moving :
    ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
      d.AnalyticOn Set.univ ∧ d.MovesOn Set.univ ∧ P5 d Set.univ ∧
      0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 / 2 ∧
      d.profiles.pp = 0 ∧ d.profiles.pp2 < 0 ∧ deriv d.k 0 = 0 ∧
      ∀ s : ℝ, IsAlgebraic (d.pairClockField s) (taylorAt d.k s) ∧
        IsAlgebraic (d.clockField s) (taylorAt d.k s) ∧
        d.Gc s = 0 ∧ d.modes.ActiveAt s 2 2 ∧
        d.modes.a 4 2 s ^ 2 + d.modes.b 4 2 s ^ 2 = 1 ∧
        d.modes.a 4 4 s ^ 2 + d.modes.b 4 4 s ^ 2 = 1 := by
  obtain ⟨t, p⟩ := parameters
  exact ⟨exampleData t, QuarticExample.activate_regular p.forced_regular, p.compatible,
    p.analytic, p.moving, p.p5 inverse rows, p.pos, p.speed, rfl, p.pressure, p.turn,
    fun s => ⟨(p.clocks s).1, (p.clocks s).2, p.zero_norm s, p.active s,
      QuarticExample.activate_unit (forced t) s⟩⟩

/-- The second existential of `IndependentClockExclusion_witness`. -/
theorem independent :
    ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
      d.AnalyticOn Set.univ ∧ d.MovesOn Set.univ ∧ P4 d Set.univ ∧
      (∀ l : ℝ, C d 4 3 l = 0) ∧
      IsAlgebraic (d.pairClockField 0) (taylorAt d.k 0) ∧
      IsAlgebraic (d.clockField 0) (taylorAt d.k 0) ∧
      0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 / 2 ∧
      d.profiles.pp = 0 ∧ d.profiles.pp2 ≠ 0 ∧
      ∀ l : ℝ, d.Gc l = 0 ∧ d.modes.ActiveAt l 2 2 ∧
        d.modes.a 4 2 l ^ 2 + d.modes.b 4 2 l ^ 2 = 1 ∧
        d.modes.a 4 4 l ^ 2 + d.modes.b 4 4 l ^ 2 = 1 := by
  obtain ⟨d, hr, hc, ha, hm, h5, hn, hw, hp, hp2, _, h⟩ := moving
  exact ⟨d, hr, hc, ha, hm, h5.1, fun l => (h5.2 l (Set.mem_univ _)).2.1,
    (h 0).1, (h 0).2.1, hn, hw, hp, hp2.ne, fun l => (h l).2.2⟩

end QS.ClockQuadraticExample
