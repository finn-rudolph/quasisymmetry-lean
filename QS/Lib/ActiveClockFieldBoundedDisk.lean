module

public import QS.Lib.ActiveClockFieldInfinity
import QS.Lib.MomentFieldPowerCore
import Mathlib.Tactic.Linarith

/-! Boundedness of all tested modes would contradict the pole of one signed phase. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r j m : ℕ} {o : ℂ⸨X⸩ → ℚ}

namespace ClockPlace

variable (p : ClockPlace d s o)

/-- The subalgebra of the relative algebraic closure regular at the clock place. -/
noncomputable def regular (p : ClockPlace d s o) : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {y | y ∈ stateClosure d s ∧ OrdGe o y 0}
  one_mem' := ⟨one_mem _, OrdGe.of_eq p.order.one⟩
  zero_mem' := ⟨zero_mem _, OrdGe.zero _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, p.order.ge_add ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by simpa using p.order.ge_mul ha.2 hb.2⟩
  algebraMap_mem' c := ⟨(stateClosure d s).algebraMap_mem c,
    p.base_ge ((d.curvatureField s).algebraMap_mem c)⟩

theorem regular_base {z : ℂ⸨X⸩} (hz : z ∈ d.curvatureField s) : z ∈ p.regular :=
  ⟨base_le_state d s hz, p.base_ge hz⟩

theorem stable : ∀ z ∈ p.regular, derivative ℂ z ∈ p.regular :=
  fun _ hz => ⟨state_closed d s _ hz.1, p.D_ge hz.1 hz.2⟩

theorem no_active (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) (ha : d.modes.ActiveAt s j m)
    (hma : taylorAt (d.modes.a j m) s ∈ p.regular)
    (hmb : taylorAt (d.modes.b j m) s ∈ p.regular) : False := by
  obtain ⟨z, a, hz, hne, he, he'⟩ := active_signed hr hc hs hj hm ha
  have hbound {i : ℤ} {b : ℂ} (hb : HahnSeries.C b ≠ (0 : ℂ⸨X⸩))
      (h : HahnSeries.C b * d.clockAt s ^ i ∈ p.regular) : i ≤ 0 := by
    have hi := (p.ge_cancel (C_mem _ _) hb h.2).resolve_left (zpow_ne_zero i (clock_ne_zero d s))
    rw [p.order.zpow (clock_ne_zero d s), p.pole, mul_neg_one, le_neg] at hi
    simpa using hi
  have h := p.regular.mul_mem (scalar_mem p.regular Complex.I) hmb
  have hp := hbound hne (he ▸ p.regular.add_mem hma h :
    HahnSeries.C a * d.clockAt s ^ z ∈ p.regular)
  have ha0 : a ≠ 0 := fun h => hne (by rw [h, map_zero])
  have hb := HahnSeries.C_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr ha0) (Γ := ℤ)
  have hn := hbound hb (he' ▸ p.regular.sub_mem hma h :
    HahnSeries.C (starRingEnd ℂ a) * d.clockAt s ^ (-z) ∈ p.regular)
  omega

theorem sigma_regular (hr : d.RegularOn J) (hx : taylorAt d.x s ∈ p.regular) :
    taylorAt d.σ s ∈ p.regular := by
  have hn := neg_ne_zero.mpr (HahnSeries.C_ne_zero (Γ := ℤ) (Complex.ofReal_ne_zero.mpr hr.transverse))
  have hm := div_scalar_mem (E := p.regular) hx (-(d.profiles.n : ℂ))
  rw [x_eq, map_neg, mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem tau_regular (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hu : taylorAt d.σ s ∈ p.regular) : taylorAt d.τ s ∈ p.regular := by
  have he := riccati hr hs h
  rw [← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq] at he
  let B := p.regular
  have hk := pow_mem (k_mem d s) 2
  have hk₂ := p.regular_base hk
  have hmt : 2 * taylorAt d.τ s ∈ B := by
    rw [he]
    exact B.sub_mem (B.sub_mem (B.mul_mem (ofNat_mem B 2) (scalar_mem B _))
      (B.mul_mem (scalar_mem B _) (B.add_mem (p.regular_base ((d.curvatureField s).inv_mem hk))
        (B.mul_mem hk₂ (B.add_mem B.one_mem (pow_mem hu 2)))))) (B.mul_mem hk₂ (p.stable _ hu))
  have h' := div_scalar_mem hmt 2
  rwa [map_ofNat, mul_div_cancel_left₀ _ two_ne] at h'

theorem disk_two (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s)) :
    DiskData d p.regular s 2 := by
  obtain ⟨hx, ha, hb⟩ := p.early_bounded hr hc hs h he hu
  have hσ := p.sigma_regular hr ⟨(shifted_state hr hs h hu).1, hx⟩
  have hn := hr.isOpen.mem_nhds hs
  refine ⟨p.stable, ⟨hr.curvature.contDiffAt hn, p.regular_base (k_mem d s)⟩,
    p.regular_base ((d.curvatureField s).inv_mem (k_mem d s)), ⟨hr.tilt.contDiffAt hn, hσ⟩,
    ⟨hr.torsion.contDiffAt hn, p.tau_regular hr hs h hσ⟩, (hr.positive _ hs).ne', hr.transverse, ?_⟩
  intro j m hj hj4 hm
  obtain ⟨hma, hmb⟩ := smooth_pair hr hs hj4 hm
  obtain ⟨ma, mb⟩ := modes_mem hr hc hs hj4 hm
  rcases (show (j = 1 ∧ m = 1) ∨ (j = 2 ∧ m = 2) by
    unfold TransportPairs.slot at hm; omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pair_of_cosine p.stable hr hs hj4 hm ⟨hma, clock_le_state d s ma, ha⟩
  · exact pair_of_sine p.stable hr hs hj4 hm ⟨hmb, clock_le_state d s mb, hb⟩

end ClockPlace

/-- A pole of the clock contradicts activity of any tested pair. -/
theorem clock_projection (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hi : HasIncrementsOn d J) (hr2 : 2 ≤ r) (hr4 : r ≤ 4)
    (h : TaylorRowsThrough d s r) (ha : d.ActiveThroughAt s r) (he : PilotEquations d s)
    (ht : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s)) :
    IsAlgebraic (d.curvatureField s) (d.clockAt s) := by
  by_contra hu
  obtain ⟨o, p⟩ := exists_clock_place hu
  obtain ⟨j, m, hj, hm, ha⟩ := ha
  have hd := recover_late hr hs hi h hr2 hr4 (p.disk_two hr hc hs h he ht)
  obtain ⟨hma, hmb⟩ := hd.modes j m hj (hj.trans hr4) hm
  exact p.no_active hr hc hs (hj.trans hr4) hm ha hma.2 hmb.2

end QS.ActiveClock
