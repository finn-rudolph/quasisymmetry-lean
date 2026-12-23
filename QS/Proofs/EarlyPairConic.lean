module

public import QS.Statements.EarlyPairConic
import QS.Lib.PressureSubarc
import QS.Proofs.ClockCurveExclusionLocalP5
import QS.Proofs.ActiveClockField
import QS.Proofs.PressureRows

/-! Initial activity leaves only the unit-speed conic. Both shifted
variables therefore vanish as series at the original center. -/

namespace QS

open ClockCurve

private theorem early_pair {d : PressureData} {s : ℝ} (ha : d.ActiveThroughAt s 2)
    (h₁ : ¬d.modes.ActiveAt s 1 1) : d.modes.ActiveAt s 2 2 := by
  obtain ⟨j, m, hj, hm, hp⟩ := ha
  unfold TransportPairs.slot at hm
  rcases (show j = 1 ∧ m = 1 ∨ j = 2 ∧ m = 2 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (h₁ hp).elim
  · exact hp

public theorem EarlyPairConic.proof : EarlyPairConic := by
  intro d J hr hc s hs h ha hk
  obtain ⟨u, rfl, rfl, rfl, _⟩ := reduce_at ActiveClockField.proof (by decide)
    (by decide) hr hc hs h (ha.mono (by decide)) hk
  rcases u.conics5 (PressureRows.proof.2 u.d u.J hr) with ⟨h, _⟩ | ⟨h, c⟩ | ⟨h, _⟩
  · exact (h.2.2.1 (early_pair ha h.2.1)).elim
  · refine ⟨h.2.1, h.2.2, ?_, ?_⟩
    · simpa only [Curve.p, map_zero, zero_mul] using c.speed
    · have he := c.tilt
      rw [map_zero, neg_zero, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left u.cn
  · exact (h.2.2 (early_pair ha h.2.1)).elim

end QS
