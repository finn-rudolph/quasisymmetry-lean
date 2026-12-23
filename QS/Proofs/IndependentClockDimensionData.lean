module

public import QS.Proofs.IndependentClockDimensionReduction
public import QS.Proofs.IndependentClockDimensionModes
public import QS.Lib.ActiveClockFieldSupports
import QS.Lib.ActiveClockFieldPilot
import QS.Proofs.ActiveClockFieldProjection

/-! Data for the nonzero-norm comparisons. All the rates are obtained
from the Taylor rows, including their differential consequences. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar IntermediateField LaurentSeries

structure Chart (d : PressureData) (J : Set ℝ) (s : ℝ) : Prop where
  regular : d.RegularOn J
  compatible : d.CompatibleOn J
  center : s ∈ J
  rows : TaylorRowsThrough d s 2
  active : d.ActiveThroughAt s 2
  independent : Transcendental (d.pairClockField s) (taylorAt d.k s)
  norm_ne : taylorAt d.Gc s ≠ 0
  orbit : Orbit (polarPoint d s) laurentD.intDeriv
  rates : RatesOver d s (pointField d s)

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem chart (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s 2) (ha : d.ActiveThroughAt s 2)
    (hk : Transcendental (d.pairClockField s) (taylorAt d.k s)) : Chart d J s := by
  have hg : taylorAt d.Gc s ≠ 0 := fun h0 => hk (zero_dependent hr hs h h0)
  have he := pilot_equations hr hs (pilot_of_active hc hs (by decide) ha) le_rfl h
  exact ⟨hr, hc, hs, h, ha, hk, hg, polar_orbit hr hs h he hg, point_rates hr hc hs h ha⟩

theorem clock_le_base (d : PressureData) (s : ℝ) : d.pairClockField s ≤ base d s :=
  adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (clock_mem_base d s))

namespace Chart

variable (h : Chart d J s)
include h

theorem early (j m : ℕ) (hj : j ≤ 2) (hm : TransportPairs.slot j m) :
    taylorAt (d.modes.a j m) s ∈ base d s ∧ taylorAt (d.modes.b j m) s ∈ base d s := by
  obtain ⟨ha, hb⟩ := pair_phases_mem h.regular h.center (hj.trans (by decide)) hm
  exact ⟨clock_le_base d s ha, clock_le_base d s hb⟩

theorem fixed (i : ℕ) (hi : i ∈ fixedState) (hp : i ≠ 5) (hy : i ≠ 12) (hz : i ≠ 43) :
    polarPoint d s i ∈ tilt d s := by
  have h1 := h.early 1 1 (by decide) (by unfold TransportPairs.slot; decide)
  have h2 := h.early 2 2 le_rfl (by unfold TransportPairs.slot; decide)
  have le := base_le_tilt d s
  simp only [fixedState, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le (k_mem_base d s)
  · change jetVars d s 1 ∈ tilt d s
    rw [jet_k_inv h.regular h.center]
    exact inv_mem (le (k_mem_base d s))
  · exact jet_const _ d s 2 (by decide)
  · exact jet_const _ d s 3 (by decide)
  · exact x_mem_tilt d s
  · exact (hp rfl).elim
  · exact (hy rfl).elim
  · exact le h1.1
  · exact le h1.2
  · exact le h2.1
  · exact le h2.2
  · exact jet_const _ d s 25 (by decide)
  · exact jet_const _ d s 26 (by decide)
  · exact jet_const _ d s 27 (by decide)
  · exact jet_const _ d s 28 (by decide)
  · exact jet_const _ d s 29 (by decide)
  · exact jet_const _ d s 30 (by decide)
  · exact jet_const _ d s 35 (by decide)
  · exact jet_const _ d s 36 (by decide)
  · exact jet_const _ d s 37 (by decide)
  · exact (hz rfl).elim

theorem tilt_deriv (hx : IsAlgebraic (base d s) (taylorAt d.x s)) :
    ∀ z ∈ tilt d s, AffineOver (tilt d s) (taylorAt d.pD s) (derivative ℂ z) := by
  intro z hz
  exact AffineOver.algebraic_deriv laurentD (base_le_tilt d s) (base_affine h.regular h.center)
    hz (tilt_algebraic hx _ hz)

end Chart

end QS.IndependentClock
