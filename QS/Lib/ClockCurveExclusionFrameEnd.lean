module

public import QS.Lib.ClockCurveExclusionFrameDelta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The final null-frame comparison uses the increment combinations of
ActiveClockFieldTerminal, now with the regularity of the trial shapes. -/

public section

namespace QS.ClockCurve.Curve.ZeroFrame

open Pressure ActiveClock

variable {u : Curve} {w : EndPlace u} {j : ℂ} {n : ℕ}

private theorem extend (b : ThroughModes u.d w.ring u.s n)
    (h : ∀ m, TransportPairs.slot (n+1) m →
      u.d.modes.a (n+1) m ∈ germs w.ring u.s ∧ u.d.modes.b (n+1) m ∈ germs w.ring u.s) :
    ThroughModes u.d w.ring u.s (n+1) := by
  intro l i hl h4 hi
  rcases hl.eq_or_lt with rfl | ht
  · exact h i hi
  · exact b _ _ (by omega) h4 hi

variable (a : ZeroFrame w j) (hi : HasIncrementsOn u.d u.J)
include a hi

theorem two (ha : ¬ u.present 1 1) : ThroughModes u.d w.ring u.s 2 := by
  have h : ThroughModes u.d w.ring u.s 1 := by
    apply inactive_modes u.hr u.hs
    rintro ⟨l,i,hl,ht,hh⟩
    unfold TransportPairs.slot at ht
    obtain ⟨rfl,rfl⟩ : l = 1 ∧ i = 1 := by omega
    exact ha hh
  apply extend h
  intro m hm
  obtain rfl : m = 2 := by unfold TransportPairs.slot at hm; omega
  apply pair_of_sine w.stable u.hr u.hs (by decide) hm
  have h₂ := a.delta_mem h u.two_le 2 le_rfl (by decide)
  refine mem_congr (mul_mem (constant_mem (-2)) h₂) ?_
  filter_upwards [u.hr.isOpen.mem_nhds u.hs] with l hl
  rw [Pi.mul_apply, (hi.quadratic l hl).2]
  ring

theorem three (h : ThroughModes u.d w.ring u.s 2) : ThroughModes u.d w.ring u.s 3 := by
  have h₂ := a.delta_mem h u.three_le 2 le_rfl (by decide)
  have h₃ := a.delta_mem h u.three_le 3 (by decide) (by decide)
  have h₃₃ : u.d.modes.a 3 3 ∈ germs w.ring u.s := by
    refine mem_congr (div_const_mem (add_mem (div_const_mem (deriv_mem w.stable h₂)
      u.d.profiles.n) h₃) (-24 / 5)) ?_
    filter_upwards [u.hr.isOpen.mem_nhds u.hs] with l hl
    rw [Pi.add_apply, cubic_column_deriv u.hr hi hl, (hi.cubic l hl).2.2]
    have hn := u.hr.transverse
    field_simp
    ring
  apply extend h
  intro m hm
  apply pair_of_cosine w.stable u.hr u.hs (by decide) hm
  have he : m = 1 ∨ m = 3 := by unfold TransportPairs.slot at hm; omega
  rcases he with rfl | rfl
  · refine mem_congr (sub_mem (mul_mem (constant_mem 3) h₃₃)
      (mul_mem (constant_mem 5) h₃)) ?_
    filter_upwards [u.hr.isOpen.mem_nhds u.hs] with l hl
    simp only [Pi.sub_apply, Pi.mul_apply, (hi.cubic l hl).2.2]
    ring
  · exact h₃₃

theorem four (h6 : u.lvl = 4) (h : ThroughModes u.d w.ring u.s 3) : ThroughModes u.d w.ring u.s 4 := by
  have h₂ := a.delta_mem h h6.ge 2 le_rfl (by decide)
  have h₄ := a.delta_mem h h6.ge 4 (by decide) (by decide)
  have h₄₄ : u.d.modes.b 4 4 ∈ germs w.ring u.s := by
    refine mem_congr (div_const_mem h₂ (-4)) ?_
    filter_upwards [u.hr.isOpen.mem_nhds u.hs] with l hl
    rw [(hi.quartic l hl).2.1]
    ring
  apply extend h
  intro m hm
  apply pair_of_sine w.stable u.hr u.hs (by decide) hm
  have he : m = 2 ∨ m = 4 := by unfold TransportPairs.slot at hm; omega
  rcases he with rfl | rfl
  · refine mem_congr (sub_mem (mul_mem (constant_mem 2) h₄₄)
      (mul_mem (constant_mem 3) h₄)) ?_
    filter_upwards [u.hr.isOpen.mem_nhds u.hs] with l hl
    simp only [Pi.sub_apply, Pi.mul_apply, (hi.quartic l hl).2.2.2]
    ring
  · exact h₄₄

theorem regular_modes (ha : ¬ u.present 1 1) : ThroughModes u.d w.ring u.s u.lvl := by
  have h := a.three hi (a.two hi ha)
  rcases u.lvl_cases with hl | hl
  · rwa [hl]
  · rw [hl]
    exact a.four hi hl h

end QS.ClockCurve.Curve.ZeroFrame
