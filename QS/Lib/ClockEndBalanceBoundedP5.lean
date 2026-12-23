module

public import QS.Lib.ClockEndBalanceBoundedCore
public import QS.Lib.ClockCurveExclusionCasesP5
import Mathlib.Tactic.Linarith

/-! Stop the stationary calculation before testing the quartic modes.
At ratio 3/4 the first two pairs are absent by the calm-end bounds. -/

public section

namespace QS.ClockCurve.Curve

open Envelope Rates Rates.Stationary

variable {u : Curve} {w : EndPlace u}

theorem Rates.Stationary.classify5 {a b l m t : ℂ} (f : Stationary w 1 t a b l m)
    (hN : testN = true) (hR : Reverse.test = true) (hF : Full.testN = true) :
    (u.Half5 ∧ w.index u.k = 1/2) ∨ (u.Matched5 ∧ w.index u.k = 1) ∨
    (u.Calm5 ∧ w.index u.k = 3/4) := by
  obtain ⟨_, ha, hr⟩ := f.speeds hN hR
  rcases hr with hr | hr | ⟨hr, _⟩
  · exact .inl ⟨⟨f.half_profile hr ha, f.half_absent hr ha⟩, hr⟩
  · have hp := f.full_profile hr ha
    have hh := Full.of_stationary f hr hp
    exact .inr (.inl ⟨⟨hp, hh.first_missing, hh.third_missing hF⟩, hr⟩)
  · have hc := Calm.data f ha (by linarith)
    exact .inr (.inr ⟨⟨f.three_quarters_profile hr ha, hc.first_missing hr,
      hc.second_gone (by linarith)⟩, hr⟩)

theorem EndPlace.stationary_parameters5 (v : EndPlace u)
    (hD : Envelope.stable 23 Level.d tailD = true) (hN : testN = true)
    (hR : Reverse.test = true) (hF : Full.testN = true)
    (hk : v.o u.k < 0) (ht : u.T ∈ v.reg) :
    v.small (u.x-c (-Complex.I*u.n)) ∧
    ((u.Half5 ∧ v.index u.k = 1/2) ∨ (u.Matched5 ∧ v.index u.k = 1) ∨
      (u.Calm5 ∧ v.index u.k = 3/4)) := by
  obtain ⟨s, h⟩ := v.sign_exists hk
  obtain ⟨t, a, b, l, m, f⟩ := stationary h (v.Y_mem hk ht) hD
  obtain ⟨rfl, _⟩ := f.speeds hN hR
  exact ⟨h.growing, f.classify5 hN hR hF⟩

end QS.ClockCurve.Curve
