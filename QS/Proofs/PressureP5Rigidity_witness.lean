module

public import QS.Statements.PressureP5Rigidity_witness
import QS.Proofs.ClockQuadraticExampleChecks
import QS.Proofs.ClockQuadraticExampleInputs
import QS.Proofs.ConicFifthSlots
import QS.Proofs.FullSpeedTest
import QS.Proofs.PressureP6Pi
import QS.Proofs.QuarticExampleHelix

namespace QS

open ClockQuadraticExample

/-- The quadratic pair is iV times the conic clock. Adding the two
quartic pairs leaves this wave and the other lower modes unchanged. -/
private theorem lower_wave (t : ℝ) :
    (exampleData t).HasLowerWaveOn Set.univ 1 (A t) t 0 (V t) := by
  have zeroPair : ∀ j m : ℕ, j = 1 ∨ j = 3 → (exampleData t).modes.AbsentOn Set.univ j m := by
    rintro j m (rfl | rfl) l hl <;> exact ⟨rfl, rfl⟩
  refine ⟨zeroPair 1 1 (.inl rfl), .inl ⟨rfl, ?_, zeroPair 3 1 (.inr rfl),
    zeroPair 3 3 (.inr rfl)⟩⟩
  intro l _
  simp only [zero_mul, zero_sub, add_zero]
  exact ⟨neg_mul (V t) (Quartic.η (base t) t l), rfl⟩

public theorem PressureP5Rigidity_witness.proof : PressureP5Rigidity_witness := by
  obtain ⟨e, he, hc, hp, h6, data⟩ := QuarticExample.helical
  refine ⟨⟨e, he, hc, h6, ⟨h6.1, h6.pi⟩, hp, data⟩, ?_⟩
  obtain ⟨t, p⟩ := parameters
  let d := exampleData t
  have reg := QuarticExample.activate_regular p.forced_regular
  have h5 := p.p5 inverse rows
  have conic : d.HasConicOn Set.univ 1 (A t) t 0 := p.form
  have wave := lower_wave t
  obtain ⟨s, _⟩ := ConicFifthSlots.proof d Set.univ Set.univ_nonempty isPreconnected_univ
    reg p.compatible h5 1 (A t) t 0 0 (V t) conic wave
  refine ⟨d, reg, p.compatible, h5, ?_, p.moving, ?_, p.pos, p.speed, rfl, p.pressure.ne,
    fun l => ⟨p.active l, QuarticExample.activate_unit (forced t) l⟩,
    A t, t, 0, 0, V t, conic, wave, ⟨s⟩⟩
  · intro tests
    have hz := (tests Set.univ Set.Subset.rfl Set.univ_nonempty isPreconnected_univ
      reg 1 (A t) t 0 0 (V t) conic wave s).1 rfl
    have hn := FullSpeedTest.proof d Set.univ Set.univ_nonempty isPreconnected_univ
      reg p.compatible h5 (A t) t 0 0 (V t) conic wave s
    exact hn.elim (fun h => h hz.1) (fun h => h hz.2)
  · rintro ⟨_, _, _, h⟩
    obtain ⟨u, hu, v, hv, hne⟩ := p.moving
    exact hne ((h u hu).1.trans (h v hv).1.symm)

end QS
