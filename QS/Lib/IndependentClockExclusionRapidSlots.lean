module

public import QS.Lib.IndependentClockExclusionSeriesModel
import QS.Lib.ActiveClockFieldBounds
import QS.Lib.ActiveClockFieldQuadratic
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring

/-! Table of series for every slot appearing in a forced row. -/

public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site Parameter Edge Series PowerSeries

variable {u : Site} (w : Rapid u)

theorem input_zero : w.input 0 = u.scalar w.κ := by
  apply Subtype.ext
  change u.k*w.z^point.w 0 = c w.κ
  rw [show point.w 0 = 1 by decide,zpow_one,w.k]

theorem input_one : w.input 1 = u.scalar w.κ⁻¹ := by
  apply Subtype.ext
  change u.jets 1*w.z^point.w 1 = c w.κ⁻¹
  rw [show point.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,← mul_inv,w.k,← map_inv₀]

theorem input_other {i : ℕ} (hi : i = 2 ∨ i = 3 ∨ 19 ≤ i) :
    (w.input i : Ser) = u.jets i := by
  have he : point.w i = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
    split_ifs <;> omega
  change u.jets i*w.z^point.w i = _
  rw [he,zpow_zero,mul_one]

theorem input_fixed {i : ℕ} (hi : i < 4 ∨ 25 ≤ i) : ∃ b : ℂ, w.input i = u.scalar b := by
  by_cases h₀ : i = 0
  · subst i; exact ⟨_,w.input_zero⟩
  by_cases h₁ : i = 1
  · subst i; exact ⟨_,w.input_one⟩
  have hv : u.jets i ∈ (⊥ : IntermediateField ℂ Ser) := jet_const _ _ _ _ (by omega)
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hv
  rw [ActiveClock.algebraMap_C] at hr
  refine ⟨r,Subtype.ext ?_⟩
  rw [w.input_other (by omega)]
  exact hr.symm

theorem input_x : w.input 4 = w.X₀ := by
  apply Subtype.ext
  change u.x*w.z^point.w 4 = u.x*w.z
  rw [show point.w 4 = 1 by decide,zpow_one]

theorem input_p : w.input 5 = w.X₀+w.V₀ := by
  apply Subtype.ext
  change u.p*w.z^point.w 5 = u.x*w.z+u.P*w.z
  rw [show point.w 5 = 1 by decide,zpow_one,Site.P]
  ring

theorem input_u : w.input 12 = w.U₀ := by
  apply Subtype.ext
  change u.Y*w.z^point.w 12 = u.Y*w.z
  rw [show point.w 12 = 1 by decide,zpow_one]

theorem slots : Series.Slots w w.env Series.model := by
  intro k hk
  unfold Series.model
  split
  next hx =>
    subst k
    rw [w.input_x]
    exact w.tilt_val
  split
  next hp =>
    have h : Represents w.env (Series.add Series.tilt Series.speed) (w.series (w.input 5)) := by
      rw [w.input_p,map_add]
      exact w.tilt_val.add w.speed_val
    have hh := w.jets_val (.inl rfl) h (n := k-5) (by omega)
    rwa [Nat.add_sub_of_le hp.1] at hh
  split
  next ht =>
    have h : Represents w.env Series.spin (w.series (w.input 12)) := by
      rw [w.input_u]
      exact w.spin_val
    have hh := w.jets_val (.inr rfl) h (n := k-12) (by omega)
    rwa [Nat.add_sub_of_le ht.1] at hh
  split
  next hm =>
    have he : w.source (k-16) = w.input k := by
      unfold source
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        Nat.add_sub_of_le (by omega)]
    have hh := w.unknown_val (i := k-16) (p := Packed.v k) (by omega)
      (by rw [he,← w.env_low hk]; exact Packed.var _ _)
    rwa [he] at hh
  obtain ⟨b,hb⟩ := w.input_fixed (i := k) (by omega)
  rw [hb,w.const]
  apply fixed_val
  rw [← u.const_val,← hb,← w.env_low hk]
  exact Packed.var _ _

end QS.ClockExclusion.Rapid
