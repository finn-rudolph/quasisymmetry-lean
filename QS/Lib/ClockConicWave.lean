module

public import QS.Lib.ConicOrbit
public import QS.Lib.PressureSubarc
import QS.Proofs.QuarticRigidityPhases
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.Ring

/-! A first cubic is active at every center. The real conic coordinates
and their square give the two rotating frames for its surviving mode. -/

public section

namespace QS.ClockCurve

open PressureRowModel

variable {d : PressureData} {J : Set ℝ} {s A w l₀ : ℝ} {m : ℕ}

theorem cubic_active (hj : IsPreconnected J) (hr : d.RegularOn J)
    (hp : d.ParticularThrough J 2) (ha : ¬d.ParticularThrough J 3) (hs : s ∈ J) :
    d.modes.ActiveAt s 3 1 ∨ d.modes.ActiveAt s 3 3 := by
  by_contra hn
  apply ha
  intro j m h3 hm
  by_cases h : j ≤ 2
  · exact hp j m h hm
  obtain rfl : j = 3 := by omega
  apply PressureData.absentOn_of_inactive hr hj hs (by decide) hm
  intro he
  apply hn
  rcases (show m = 1 ∨ m = 3 by unfold TransportPairs.slot at hm; omega) with rfl | rfl
  · exact .inl he
  · exact .inr he

theorem active_not_absent (hs : s ∈ J) (ha : d.modes.ActiveAt s 3 m)
    (hz : d.modes.AbsentOn J 3 m) : False := by
  obtain ⟨h, g⟩ := hz s hs
  simp [TransportPairs.ActiveAt, h, g] at ha

private theorem spin_cubic (hr : d.RegularOn J) (hm : TransportPairs.slot 3 m) :
    Quartic.Spin J (m * d.profiles.n) (d.modes.a 3 m) (d.modes.b 3 m) := by
  intro l hl
  obtain ⟨ha, hb, h⟩ := hr.modes 3 m (by decide) hm
  have da := ((ha.contDiffAt (hr.isOpen.mem_nhds hl)).differentiableAt (by simp)).hasDerivAt
  have db := ((hb.contDiffAt (hr.isOpen.mem_nhds hl)).differentiableAt (by simp)).hasDerivAt
  rw [(h l hl).1, neg_mul, neg_mul] at da
  rw [(h l hl).2] at db
  exact ⟨da, db⟩

private theorem amplitude {x y : ℝ → ℝ} {U V : ℝ} (hs : s ∈ J) (ha : d.modes.ActiveAt s 3 m)
    (hw : Quartic.Phases J x y (d.modes.a 3 m) (d.modes.b 3 m) U V) :
    0 < U^2 + V^2 := by
  by_contra! h
  obtain ⟨rfl, rfl⟩ := sq_add_sq_eq_zero.mp
    (le_antisymm h (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  simp [TransportPairs.ActiveAt, (hw s hs).1, (hw s hs).2] at ha

theorem wave_two (hj : IsPreconnected J) (hr : d.RegularOn J) (hp : d.ParticularThrough J 2)
    (hs : s ∈ J) (ha : d.modes.ActiveAt s 3 1) (hz : d.modes.AbsentOn J 3 3)
    (hc : d.HasConicTypeOn J 2 A w l₀) :
    ∃ U V, d.HasLowerWaveOn J 2 A w U V ∧ 0 < U^2 + V^2 := by
  have ho := QS.Conic.orbit hr hc
  have frame : Quartic.Spin J (2*w) (QS.Conic.ξ d A) (QS.Conic.η d w) := ho.spin
  have hm := spin_cubic hr slot_three_one
  rw [hc.2.2.2.1, Nat.cast_one, one_mul] at hm
  obtain ⟨U, V, hw⟩ := frame.phases hm ⟨s, hs⟩ hr.isOpen hj ho.nonzero
  exact ⟨U, V, ⟨hp 1 1 (by decide) slot_one_one,
    .inr (.inl ⟨rfl, hp 2 2 le_rfl slot_two_two, hw, hz⟩)⟩, amplitude hs ha hw⟩

theorem wave_third (hj : IsPreconnected J) (hr : d.RegularOn J) (hp : d.ParticularThrough J 2)
    (hs : s ∈ J) (ha : d.modes.ActiveAt s 3 3) (hz : d.modes.AbsentOn J 3 1)
    (hc : d.HasConicTypeOn J (4/3) A w l₀) :
    ∃ U V, d.HasLowerWaveOn J (4/3) A w U V ∧ 0 < U^2 + V^2 := by
  have ho := QS.Conic.orbit hr hc
  have frame : Quartic.Spin J (2*w) (QS.Conic.ξ d A) (QS.Conic.η d w) := ho.spin
  have hm := spin_cubic hr slot_three_three
  rw [hc.2.2.2.1, show (↑(3:ℕ) : ℝ) * (4/3*w) = 2*(2*w) by push_cast; ring] at hm
  obtain ⟨U, V, hw⟩ := frame.double.phases hm ⟨s, hs⟩ hr.isOpen hj
    (Quartic.double_nonzero ho.nonzero)
  exact ⟨U, V, ⟨hp 1 1 (by decide) slot_one_one,
    .inr (.inr ⟨rfl, hp 2 2 le_rfl slot_two_two, hz, hw⟩)⟩, amplitude hs ha hw⟩

end QS.ClockCurve
