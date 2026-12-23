module

public import QS.Defs.BinormalMoments
public import QS.Defs.RankOneRows
public import QS.Proofs.RankSliceForcing
import QS.Proofs.RankSliceEnergy
import QS.Proofs.RankSliceRows
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`, part one: periodic L data with `e = 0`, the tilt law and the rows
through degree three have drifting moments, and a single travelling wave if `k` varies.

The free identity `FreeIdentitiesOn` (second conjunct of `QS.RankOneDisk`) enters as a
hypothesis `free`, only through its recentered `R₂₁`. The moment laws come from
`RankSlice.moment_laws` (the exact row computation in `RankSliceRows`) and the travelling wave
from `IsDriftSystem.travelling_wave` (using `drift_arc_S_const`). -/

namespace QS.RankSlice

open scoped ContDiff

/-- The drifting moment system of the data, with the constants of `BinormalSliceRigidity`. -/
public theorem driftSystem (d : RankOne.Data) {E : ℝ} (hL : d.c.InL) (he : d.c.e = 0)
    (hd : d.c.d₃ = 0) (reg : d.RegularOn Set.univ) (ric : d.RiccatiOn Set.univ)
    (low : d.LowerRowsOn Set.univ) (hE : ∀ l, d.energy l = E) :
    IsDriftSystem E (2 * E ^ 2 - 2 * d.c.I ^ 2 * E) (2 * d.c.I) (2 * d.c.I - d.c.P)
      (3 * d.c.higher 3 1 / 4) (d.c.higher 2 2 / 2) (3 * d.c.higher 1 3 / 4) (3 * d.c.higher 0 4)
      d.K d.L₀ d.y (-d.s) where
  w_smooth := K_smooth reg
  x_smooth := L₀_smooth reg
  y_smooth := y_smooth reg
  m_smooth := m_smooth reg
  w_pos := K_pos reg
  energy_pos := hE 0 ▸ energy_pos reg 0
  w_deriv := deriv_K reg
  m_deriv := deriv_m hL ric
  energy := r_eq hE
  first := fun l hr => (moment_laws d E hL he hd reg ric low hE l hr).1
  second := fun l hr => (moment_laws d E hL he hd reg ric low hE l hr).2

/-- If `k` varies then `x = Dk/k` is nonzero somewhere. -/
public theorem exists_L₀_ne {d : RankOne.Data} (reg : d.RegularOn Set.univ)
    (hk : ∃ l t, d.k l ≠ d.k t) : ∃ l, d.L₀ l ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨l, t, hlt⟩ := hk
  have hdiff : Differentiable ℝ d.k := (k_smooth reg).differentiable (by simp)
  have hd : ∀ u, deriv d.k u = 0 := by
    intro u
    have := h u
    unfold RankOne.Data.L₀ at this
    rcases div_eq_zero_iff.mp this with h0 | h0
    · exact h0
    · exact absurd h0 (k_pos reg u).ne'
  exact hlt (is_const_of_deriv_eq_zero hdiff hd l t)

/-- `BinormalSliceRigidity`, part one, with the free identities of `RankOneDisk` as a hypothesis. -/
public theorem part_one
    (free : ∀ (d : RankOne.Data) (J : Set ℝ), d.RegularOn J → d.RiccatiOn J → d.FreeIdentitiesOn J)
    (d : RankOne.Data) (L : ℝ) (hL : d.c.InL) (he : d.c.e = 0) (reg : d.RegularOn Set.univ)
    (per : d.HasPeriod L) (ric : d.RiccatiOn Set.univ) (low : d.LowerRowsOn Set.univ) :
    (∃ E : ℝ, d.HasDriftingMoments E) ∧ ((∃ l t, d.k l ≠ d.k t) → d.TravellingWave) := by
  have fr := free d Set.univ reg ric
  have hd := d₃_eq_zero hL he reg per fr low
  have hE : ∀ l, d.energy l = d.energy 0 := energy_const hL he reg per fr low
  have hsys := driftSystem d hL he hd reg ric low hE
  refine ⟨⟨d.energy 0, ?_⟩, fun hk => ?_⟩
  · unfold RankOne.Data.HasDriftingMoments
    exact ⟨energy_pos reg 0, hd, fun l => ⟨hE l, deriv_K reg l, deriv_m hL ric l,
      fun hr => moment_laws d _ hL he hd reg ric low hE l hr⟩⟩
  · obtain ⟨c, v, hw⟩ := hsys.travelling_wave per.positive (L₀_periodic per) (y_periodic per)
      (exists_L₀_ne reg hk)
    refine ⟨v, c, fun l => ⟨?_, ?_, (hw l).2.2⟩⟩
    · rw [(hw l).1]
      ring
    · rw [(hw l).2.1]
      ring

end QS.RankSlice
