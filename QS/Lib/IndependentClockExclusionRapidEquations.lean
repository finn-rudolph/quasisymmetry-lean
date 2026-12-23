module

public import QS.Lib.IndependentClockExclusionRapidSlots

/-! Finite interface to the four scaled input rows. Includes the
weight-five term of M, with all the initially unrestricted profiles. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField Edge PressurePlace.Face RowLift

noncomputable section

namespace Series

structure Equations {K : Type*} [Field K] (y : ℕ → K) : Prop where
  q : ∀ j, Packed.Gives y (Q j) 0
  c : ∀ j, Packed.Gives y (CRow j) 0
  m : ∀ j, Packed.Gives y (M j) 0
  n : ∀ j, Packed.Gives y (N j) 0

theorem sizeQ : Triple.small_codes jet_Q2_0 = true := by decide +kernel
theorem sizeC : Triple.small_codes jet_C_0 = true := by decide +kernel
theorem sizeM : Triple.small_codes jet_M_0 = true := by decide +kernel
theorem sizeN : Triple.small_codes jet_N_0 = true := by decide +kernel
theorem boundM : good point.w point.w 5 5 jet_M_0 = true := by decide +kernel

end Series

open Series

theorem Rapid.rows {u : Site} (w : Rapid u) : Equations w.env := by
  have hq := unit_q
  have hc := unit_c
  simp only [Edge.test,Bool.and_eq_true] at hq hc
  have he := u.data.four_rows
  exact ⟨w.slots.vanish hq.1 sizeQ he.1.q,w.slots.vanish hc.1 sizeC he.1.c,
    w.slots.vanish boundM sizeM he.1.m,w.slots.vanish (at_point bound_n) sizeN he.2⟩

end
end QS.ClockExclusion
