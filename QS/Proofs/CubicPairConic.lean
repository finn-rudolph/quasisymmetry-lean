module

public import QS.Statements.CubicPairConic
import QS.Lib.ClockConicArc
import QS.Lib.ClockConicWave
import QS.Lib.PressureRowModelVars
import QS.Proofs.ClockCurveExclusionLocalP5
import QS.Proofs.CubicFirstExclusionTaylor
import QS.Proofs.ActiveClockField
import QS.Proofs.PressureRows
import QS.Proofs.ConicCubicFrequency
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Apply the clock reduction at every center of the algebraic arc.
The profile difference fixes the speed globally, so the two scalar
identities at each center suffice for the interval equations. -/

namespace QS.ClockCurve

open Pressure PressureRowModel

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

private theorem center (hj : IsPreconnected J) (hr : d.RegularOn J)
    (hc : d.CompatibleOn J) (hp : d.ParticularThrough J 2) (h5 : P5 d J)
    (hn : ¬d.ParticularThrough J 3) (hs : s ∈ J) (halg : d.LowerAlgebraicAt s) :
    Relations d s ∧ ((slope d = 1/2 ∧ ¬ d.modes.ActiveAt s 3 3) ∨
      slope d = 0 ∨ slope d = 1/4) := by
  have act : d.ActiveThroughAt s 3 := by
    rcases cubic_active hj hr hp hn hs with h | h
    · exact ⟨3, 1, le_rfl, slot_three_one, h⟩
    · exact ⟨3, 3, le_rfl, slot_three_three, h⟩
  have hi := PressureRows.proof.2 d J hr
  have ht := h5.taylorRowsThrough hr hs
  have hk := halg.curvature_algebraic hr hc hs hi ht act (by decide) (by decide)
  obtain ⟨u, rfl, rfl, rfl, _⟩ := reduce_at ActiveClockField.proof (by decide)
    (by decide) hr hc hs ht act hk
  have he := u.slope_eq
  rcases u.conics5 hi with ⟨h, hf⟩ | ⟨h, hf⟩ | ⟨h, hf⟩
  · rw [h.1.2.2.1, zero_add] at he
    refine ⟨u.relations (by rw [he]; exact hf), .inl ⟨?_, h.2.2.2⟩⟩
    exact Complex.ofReal_injective (by push_cast; exact he)
  · rw [h.1.2.2.1, show (-1:ℂ)/2 + 1/2 = 0 by norm_num] at he
    refine ⟨u.relations (by rw [he]; exact hf), .inr (.inl ?_)⟩
    exact Complex.ofReal_injective (by push_cast; exact he)
  · rw [h.1.2.2.1, show (-1:ℂ)/4 + 1/2 = 1/4 by norm_num] at he
    refine ⟨u.relations (by rw [he]; exact hf), .inr (.inr ?_)⟩
    exact Complex.ofReal_injective (by push_cast; exact he)

public theorem _root_.QS.CubicPairConic.proof : QS.CubicPairConic := by
  intro d J hne hj hr hc _ hd _ halg hp h5 hn
  have hh := fun s hs => center hj hr hc hp h5 hn hs (halg s hs)
  have hrel := fun s hs => (hh s hs).1
  have hfreq := fun a A w l₀ (h : d.HasConicTypeOn J a A w l₀) =>
    ConicCubicFrequency.proof d J hne hj hr a A w l₀ h
      (hp 1 1 (by decide) slot_one_one) (fun _ => hp 2 2 le_rfl slot_two_two)
      (fun l hl => (h5.2 l hl).2.1)
  obtain ⟨s, hs⟩ := hne
  have ha := cubic_active hj hr hp hn hs
  have hg := fun a w => geometry ⟨s,hs⟩ hj hr hd h5 hrel (a := a) (w := w)
  have hN := hr.transverse
  rcases (hh s hs).2 with ⟨hb, hz⟩ | hb | hb
  · obtain ⟨A, l₀, h⟩ := hg (a := 2) (w := d.profiles.n/2) (.inr (.inl rfl))
      (div_ne_zero hN two_ne_zero) (by ring) (by rw [hb]; ring)
    have h₃ := PressureData.absentOn_of_inactive hr hj hs (by decide) slot_three_three hz
    obtain ⟨U, V, hw, hv⟩ := wave_two hj hr hp hs (ha.resolve_right hz) h₃ h
    exact ⟨2, A, _, l₀, U, V, .inl rfl, h, hw, hv⟩
  · obtain ⟨A, l₀, h⟩ := hg (a := 1) (w := d.profiles.n) (.inl rfl)
      hN (one_mul _).symm (by rw [hb]; ring)
    obtain ⟨h₁, h₃⟩ := hfreq _ _ _ _ h
    exact (ha.elim (fun h => active_not_absent hs h (h₁ (by norm_num)))
      (fun h => active_not_absent hs h (h₃ rfl))).elim
  · obtain ⟨A, l₀, h⟩ := hg (a := 4/3) (w := 3/4*d.profiles.n) (.inr (.inr rfl))
      (mul_ne_zero (by norm_num) hN) (by ring) (by rw [hb]; ring)
    have h₁ := (hfreq _ _ _ _ h).1 (by norm_num)
    have h₃ := ha.resolve_left (fun h => active_not_absent hs h h₁)
    obtain ⟨U, V, hw, hv⟩ := wave_third hj hr hp hs h₃ h₁ h
    exact ⟨4/3, A, _, l₀, U, V, .inr rfl, h, hw, hv⟩

end QS.ClockCurve
