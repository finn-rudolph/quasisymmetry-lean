module

public import QS.Lib.ClockDiskInputBase
public import QS.Lib.ClockDiskInputScale
public import QS.Lib.ClockDiskInputWeightFour
public import QS.Proofs.ClockDiskInput
public import QS.Proofs.ClockDiskInputCurve
import Mathlib.Tactic.Ring

/-! Common inputs for the clock conics of `EarlyPairConic` and `CubicPairConic`.
With H = 1/k the bounded chart uses h = H². Extracting the common h
from the h⁴ row leaves exactly the H⁶ factor of the divergent chart.
Only the cubic increments have been moved to the other side. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open PressurePlace.Quartic PressurePlace.DiskWeight Cert

noncomputable section

variable (u : Curve)

/-- The two polynomial expressions have different normalized inputs.
At these inputs each must equal the same series v. -/
def bothCharts (p : CPoly) (v : Ser) : Prop :=
  let H := u.k⁻¹
  let x := omit3 u.diskVars
  series (H ^ 2) (gap 4) (scaled bounded H x) p = v ∧
  series H (gapD 4) (scaled divergent H x) p = v

theorem both_of_weight {p : CPoly} (hc : PressurePlace.DiskWeight.check 4 p = true)
    {v : Ser} (he : eval (omit3 u.diskVars) p = v) :
    u.bothCharts p (u.k⁻¹ ^ 6 * v) := by
  have hn := inv_ne_zero u.nk
  rw [← he]
  constructor
  · have hb := scale_bounded (by decide) hc hn (omit3 u.diskVars)
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [← hb]
    ring
  · exact (scale_divergent hc hn (omit3 u.diskVars)).symm

theorem c42_charts :
    u.bothCharts row42 (u.k⁻¹ ^ 6 * (24 * (9 * u.sinMode 3 3 - u.sinMode 3 1))) := by
  apply u.both_of_weight PressurePlace.DiskWeight.check42
  rw [u.base_c42 c42_identity, ← u.base_four_columns.1]
  ring

theorem c43_charts :
    u.bothCharts row (u.k⁻¹ ^ 6 * (72 * (u.cosMode 3 1 - 3 * u.cosMode 3 3))) := by
  apply u.both_of_weight check43
  rw [u.base_c43, ← u.base_four_columns.2]
  ring

end

end QS.ClockCurve.Curve
