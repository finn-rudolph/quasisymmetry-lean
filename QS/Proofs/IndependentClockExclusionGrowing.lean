module

public import QS.Lib.IndependentClockExclusionSteepEnd
public import QS.Lib.IndependentClockExclusionJointEnd
public import QS.Lib.IndependentClockExclusionMixedResult
public import QS.Proofs.IndependentClockExclusionFast
public import QS.Lib.IndependentClockExclusionSecond
public import QS.Lib.IndependentClockExclusionLinearFinal
public import QS.Lib.IndependentClockExclusionMiddle
public import QS.Lib.IndependentClockExclusionLine

/-! Ordinary poles. The first two rows suffice at bounded tilt
up to the last slope. Keep the tests from M,N separate from the
finite linear jet recursions. -/

public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField Edge

variable {u : Site} {a : ℚ} {j : ℂ}

/-- Fast case at the growing end. Q,C,M,N through N₅-8(M₆+AM₅)/5.
The first tilt coefficient is a scalar by the second N equation. -/
theorem fast_jet (h : u.BoundedLine) :
    ∃ A, u.FastResult A u.offset u.correction := by
  obtain ⟨w⟩ := h.rapid
  exact w.result

/-- Linear tilt at the growing end, through order two. -/
theorem linear_jet {i : Bool} (h : u.Line (.bounded i)) (ha : u.present 1 1)
    (hi : (LinearSpin.bounded i).stable) : False := by
  obtain ⟨w⟩ := Expansion.of_line h hi
  exact w.impossible ha

/-- For the second pair only Riccati,Q,C and then [z²] of nz⁴M are
needed for this test, including at the mixed slope. -/
theorem second_jet {i : LinearSpin} (h : u.Line i) (ha : ¬u.present 1 1)
    (hi : i.stable) : ∃ z, Higher u.o (u.test z 0 0 0 4) 0 := by
  obtain ⟨t⟩ := h.frame
  exact t.second h ha hi

theorem Line.impossible {i : LinearSpin} (h : u.Line i) : False := by
  by_cases ha : u.present 1 1
  · cases i with
    | bounded j => exact linear_jet h ha (LinearSpin.nonresonant _)
    | large =>
      obtain ⟨S,hs,he⟩ := h.large rfl
      obtain ⟨z,hz⟩ := mixed_jet h he
      exact u.no_mixed (Line.mixed_ne hs) hz ha
  obtain ⟨z,hz⟩ := second_jet h ha i.nonresonant
  exact u.no_second hz (u.data.pairs.resolve_left ha)

theorem Growing.impossible (h : u.Growing a) : False := by
  rcases lt_trichotomy a 1 with ha|rfl|ha
  · obtain ⟨hh,hh'⟩ := shallow_scalar h.speed.positive
    exact (shallow_NM h ha).elim hh hh'
  · obtain ⟨i,hi⟩ := linear_list h
    exact hi.impossible
  obtain ⟨j,hj,he⟩ := h.speed.component ha h.tilt
  have hb : Boundary u a j true := ⟨h.speed,ha,h.tilt,hj,he⟩
  exact steep_scalar ha (u.separate (steep_N hb hb.profile hb.zone_limit)).1

theorem Ordinary.impossible (h : u.Ordinary a) : False := by
  rcases h.tilt with hx | hx
  · rcases lt_trichotomy a 1 with ha|rfl|ha
    · exact h.no_shallow hx ha
    · have hb : u.BoundedLine := ⟨h,hx,h.cold_spin hx,(h.fast_slope hx).2⟩
      obtain ⟨A,he⟩ := fast_jet hb
      exact u.no_fast he
    obtain ⟨j,hj,he⟩ := h.component ha (cold h hx)
    exact Boundary.no_cold ⟨h,ha,cold h hx,hj,he⟩
  exact Growing.impossible (u := u) ⟨h,.mk (.of_eq hx.2.1) hx.2.2⟩

end QS.ClockExclusion.Site
