module

public import QS.Proofs.ActiveClockFieldTorsion
public import QS.Lib.ActiveClockFieldPilot
public import QS.Lib.ActiveClockFieldRates
public import QS.Lib.ActiveClockFieldAngular
public import QS.Lib.ActiveClockFieldRadialEnd
public import QS.Lib.ActiveClockFieldBoundedDisk

/-! Projection steps in `ActiveClockField`. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField PressureRowModel

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

/-- Both phases of the two lowest transported pairs. -/
def EarlyIn (d : PressureData) (s : ℝ) (A : IntermediateField ℂ ℂ⸨X⸩) : Prop :=
  ∀ j m : ℕ, j ≤ 2 → TransportPairs.slot j m →
    taylorAt (d.modes.a j m) s ∈ A ∧ taylorAt (d.modes.b j m) s ∈ A

theorem early_clock (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    {S : Set ℂ⸨X⸩} (hu : d.clockAt s ∈ S) : EarlyIn d s (adjoin ℂ S) := by
  have hle : d.clockField s ≤ adjoin ℂ S :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin ℂ _ hu))
  intro j m hj hm
  obtain ⟨h₁, h₂⟩ := modes_mem hr hc hs (hj.trans (by decide)) hm
  exact ⟨hle h₁, hle h₂⟩

theorem early_zero (hr : d.RegularOn J) (hs : s ∈ J) (ha : ¬d.ActiveThroughAt s 2)
    (A : IntermediateField ℂ ℂ⸨X⸩) : EarlyIn d s A := by
  intro j m hj hm
  obtain ⟨h₁, h₂⟩ := inactive_zero hr hs (hj.trans (by decide)) hm
    (fun h => ha ⟨j, m, hj, hm, h⟩)
  rw [h₁, h₂]
  exact ⟨A.zero_mem, A.zero_mem⟩

open Polar

theorem fixed_mem (hr : d.RegularOn J) (hs : s ∈ J)
    {E : IntermediateField ℂ ℂ⸨X⸩} (ha : coordinates d s ⊆ E) (hm : EarlyIn d s E) :
    ∀ i ∈ fixedState, polarPoint d s i ∈ E := by
  have hk : taylorAt d.k s ∈ E := ha (by simp [coordinates])
  have hx : taylorAt d.x s ∈ E := ha (by simp [coordinates])
  have hp : taylorAt d.pD s ∈ E := ha (by simp [coordinates])
  have hy : taylorAt d.Yc s ∈ E := ha (by simp [coordinates])
  have h1 := hm 1 1 (by decide) (by unfold TransportPairs.slot; decide)
  have h2 := hm 2 2 le_rfl (by unfold TransportPairs.slot; decide)
  intro i hi
  simp only [fixedState, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hk
  · change jetVars d s 1 ∈ E
    rw [jet_k_inv hr hs]
    exact E.inv_mem hk
  · exact jet_const E d s 2 (by decide)
  · exact jet_const E d s 3 (by decide)
  · exact hx
  · exact hp
  · exact hy
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2
  · exact jet_const E d s 25 (by decide)
  · exact jet_const E d s 26 (by decide)
  · exact jet_const E d s 27 (by decide)
  · exact jet_const E d s 28 (by decide)
  · exact jet_const E d s 29 (by decide)
  · exact jet_const E d s 30 (by decide)
  · exact jet_const E d s 35 (by decide)
  · exact jet_const E d s 36 (by decide)
  · exact jet_const E d s 37 (by decide)
  · exact E.inv_mem (E.mul_mem (ofNat_mem E 24) (E.add_mem (pow_mem hp 2) (pow_mem hy 2)))

/-- Only the nonzero norm locus needs the rate projection. -/
theorem rate_projection (hr : d.RegularOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    {A : IntermediateField ℂ ℂ⸨X⸩} (ha : coordinates d s ⊆ A) (hm : EarlyIn d s A) :
    RatesOver d s A := by
  intro hg
  have ho := polar_orbit hr hs h he hg
  change IsAlgebraic A (polarPoint d s 40) ∧ IsAlgebraic A (polarPoint d s 41)
  by_contra! hf
  have ht : Transcendental A (polarPoint d s 40) ∨ Transcendental A (polarPoint d s 41) :=
    or_iff_not_imp_left.mpr fun hnot => hf (not_not.mp hnot)
  obtain ⟨o, e, p⟩ := rate_pole ho (fixed_mem hr hs ha hm) ht
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  rcases p.chart with h₁ | ⟨h₁, h₂⟩
  · have hi : (HahnSeries.C Complex.I : ℂ⸨X⸩) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    exact p.radial_impossible h₁ hi (TaylorField.derivative_C Complex.I)
  · exact p.angular_impossible h₁ h₂

end QS.ActiveClock
