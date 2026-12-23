module

public import QS.Lib.ActiveClockFieldRows
public import QS.Lib.ActiveClockFieldActivity

/-! Suppressing the first active degree in the formal equations. -/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries Filter Topology
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {n j m r : ℕ}
  {E : Subalgebra ℂ ℂ⸨X⸩}

theorem mem_congr {f g : ℝ → ℝ} (h : f ∈ germs E s) (hg : g =ᶠ[𝓝 s] f) :
    g ∈ germs E s :=
  ⟨ContDiffAt.congr_of_eventuallyEq h.1 hg, by rw [taylor_congr hg]; exact h.2⟩

theorem smooth_pair (hr : d.RegularOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) :
    ContDiffAt ℝ ∞ (d.modes.a j m) s ∧ ContDiffAt ℝ ∞ (d.modes.b j m) s :=
  ⟨(hr.modes _ _ hj hm).1.contDiffAt (hr.isOpen.mem_nhds hs),
    (hr.modes _ _ hj hm).2.1.contDiffAt (hr.isOpen.mem_nhds hs)⟩

theorem inactive_modes (hr : d.RegularOn J) (hs : s ∈ J) (h : ¬d.ActiveThroughAt s n) :
    ThroughModes d E s n := by
  intro j m hj hj4 hm
  obtain ⟨ha, hb⟩ := inactive_zero hr hs hj4 hm (fun h' => h ⟨j, m, hj, hm, h'⟩)
  obtain ⟨hca, hcb⟩ := smooth_pair hr hs hj4 hm
  exact ⟨⟨hca, ha.symm ▸ E.zero_mem⟩, ⟨hcb, hb.symm ▸ E.zero_mem⟩⟩

theorem disk_top (hr : d.RegularOn J) (hs : s ∈ J) (n : ℕ) :
    DiskData d ⊤ s n := by
  have hn := hr.isOpen.mem_nhds hs
  refine ⟨fun _ _ => .intro, ⟨hr.curvature.contDiffAt hn, .intro⟩, .intro,
    ⟨hr.tilt.contDiffAt hn, .intro⟩, ⟨hr.torsion.contDiffAt hn, .intro⟩,
    (hr.positive _ hs).ne', hr.transverse, ?_⟩
  intro j m _ hj hm
  obtain ⟨ha, hb⟩ := smooth_pair hr hs hj hm
  exact ⟨⟨ha, .intro⟩, ⟨hb, .intro⟩⟩

theorem DiskData.without_next (a : DiskData d E s n) :
    DiskData (d.without (n + 1)) E s (n + 1) := by
  refine ⟨a.stable, a.k, a.ki, a.σ, a.τ, a.hk, a.hn, ?_⟩
  intro j m hj hj4 hm
  by_cases he : j = n + 1
  · simp [PressureData.without, TransportPairs.without, he]
  · simpa only [PressureData.without, TransportPairs.without, ite_eq_right he] using
      a.modes j m (by omega) hj4 hm

/-- In degree n+1, the newest contribution to any C column with i≥2
belongs to E if all inputs through degree n do. The higher modes are untouched. -/
theorem DiskData.delta_mem (a : DiskData d E s n) (hr : d.RegularOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (hn : n + 1 ≤ r) (i : ℕ) (hi : 2 ≤ i) (hi' : i < n + 2) :
    deltaC d (n + 2) i ∈ germs E s := by
  have h0 := (h.2 (n + 2) (by omega) (by omega)).2 i hi hi'
  have hc : Pressure.C d (n + 2) i ∈ germs E s :=
    ⟨((disk_top hr hs (n + 1)).C_mem le_rfl i).1, by rw [h0]; exact E.zero_mem⟩
  exact sub_mem hc (a.without_next.C_mem le_rfl i)

/-- A single sine coefficient and its formal derivative recover the cosine. -/
theorem pair_of_sine (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hr : d.RegularOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) (hb : d.modes.b j m ∈ germs E s) :
    d.modes.a j m ∈ germs E s ∧ d.modes.b j m ∈ germs E s := by
  have h := hd _ hb.2
  rw [(oscillator_D hr hs hj hm).2] at h
  have ha := div_scalar_mem (E := E) h (m * (d.profiles.n : ℂ))
  rw [mul_div_cancel_left₀ _ (frequency_ne hr hm)] at ha
  exact ⟨⟨(smooth_pair hr hs hj hm).1, ha⟩, hb⟩

/-- The analogous observation with the other initial phase. -/
theorem pair_of_cosine (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hr : d.RegularOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) (ha : d.modes.a j m ∈ germs E s) :
    d.modes.a j m ∈ germs E s ∧ d.modes.b j m ∈ germs E s := by
  have h := hd _ ha.2
  rw [(oscillator_D hr hs hj hm).1] at h
  have hb := div_scalar_mem (E := E) h (-(m * (d.profiles.n : ℂ)))
  rw [map_neg, mul_div_cancel_left₀ _ (neg_ne_zero.mpr (frequency_ne hr hm))] at hb
  exact ⟨ha, ⟨(smooth_pair hr hs hj hm).2, hb⟩⟩

end QS.ActiveClock
