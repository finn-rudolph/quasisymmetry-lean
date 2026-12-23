module

public import QS.Statements.BinormalSliceRigidity_witness
import QS.Proofs.RankOneDisk_witness
import QS.Proofs.OneCircleBranch
import QS.Proofs.RankSliceEnergy
import QS.Proofs.RankSliceRows
import QS.Lib.RankDiskFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The physical radial example of `RankOneDisk` with the drifting moments of
`BinormalSliceRigidity`. Here the constant tilt cancels the drift and the first moment
equation determines the mixed quartic coefficient from the vertical quartic. -/

namespace QS.BinormalSliceRigidityWitness

open RankOne RankSlice FillingExample

/-- Both moment laws hold on the physical radial control for every pressure offset.
In particular the first recovers `H₂₂ = -6` from `H₀₄ = 1`. -/
public theorem radial (p₀ : ℝ) :
    ∃ d, RadialControl p₀ d ∧ d.data.LowerRowsOn Set.univ ∧
      d.data.HasDriftingMoments (1 / 2) ∧ d.data.c.higher 2 2 = -6 ∧
      ∀ l : ℝ, 2 * d.data.y l / d.data.K l = -1 ∧ Moments.r d.data.L₀ d.data.y l = 1 / 4 := by
  obtain ⟨d, h⟩ := RankOneDiskWitness.radial p₀
  refine ⟨d, h, ?_⟩
  obtain ⟨unit, hL, he, h04⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rows, hI, _, frame⟩ := unit
  have low := OneCircle.lowerRowsOn rows
  have hk : d.data.k = fun _ => 1 := funext fun l => (frame l).1
  have hs : d.data.s = fun _ => 0 := funext fun l => (frame l).2.2
  have hw : ∀ l, d.data.K l = 1 := by simp [Data.K, hk]
  have hx : d.data.L₀ = fun _ => 0 := by ext; simp [Data.L₀, hk]
  have hy : d.data.y = fun _ => -1 / 2 := by
    ext l
    rw [Data.y, (frame l).2.1, hI]
    norm_num
  have hr : ∀ l, Moments.r d.data.L₀ d.data.y l = 1 / 4 := by
    intro l
    norm_num [Moments.r, hx, hy]
  have hE : ∀ l, d.data.energy l = 1 / 2 := by
    intro l
    rw [energy_eq_r, hr, hw]
    norm_num
  have hd := d₃_eq_zero hL he rows.regular rows.periodic
    (RankDisk.freeIdentitiesOn _ _ rows.regular rows.riccati) low
  have hm : d.data.HasDriftingMoments (1 / 2) :=
    ⟨by norm_num, hd, fun l => ⟨hE l, deriv_K rows.regular l, deriv_m hL rows.riccati l,
      moment_laws _ _ hL he hd rows.regular rows.riccati low hE l⟩⟩
  refine ⟨low, hm, ?_, fun l => ⟨?_, hr l⟩⟩
  · have first := ((hm.2.2 0).2.2.2 (by rw [hr]; norm_num)).1
    unfold Moments.S at first
    norm_num [Moments.r, hx, hy, hs, hw, h04] at first
    linarith
  · have drift := (hm.2.2 l).2.2.1
    rw [hs] at drift
    norm_num at drift
    linarith

end QS.BinormalSliceRigidityWitness
