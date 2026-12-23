module

public import QS.Lib.PressureQuarticChain
public import QS.Lib.PressureQuarticTrunc
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! **The two entries of `C₄₃` from the triple modulo `u³`.**

`five_C43` reads `[v⁴] Pu d F` and `[u v³] Pv d F` (`F = beforeFree d 4 (shape d 3)`). The
first needs `Pu` modulo `u`, the second `Pv` modulo `u²` (`PressureQuarticTrunc`): `W` modulo
`u` (resp. `u²`) from `Xl` of `F` modulo `u` (resp. `u²`) and `R` of `F` modulo `u²` (resp.
`u³`), and `∂u F`, `∂v F` from `F` modulo `u²`. The components of the two dot products are
checked separately in `PressureQuarticSplit`. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureRowModel QS.PressureInput QS.PressureInput.Data

noncomputable section

section Sound

variable {d : PressureData} {J : Set ℝ}

/-- **`C₄₃` from represented entries**. -/
theorem c43_of_reps (h : d.RegularOn J) {pu pv : OTab}
    (hPu : Rep (vars4 d) J B (Pressure.axial (Pressure.coeff
      (Pressure.Pu d (Pressure.beforeFree d 4 (Pressure.shape d 3))) 0 4)) pu)
    (hPv : Rep (vars4 d) J B (Pressure.axial (Pressure.coeff
      (Pressure.Pv d (Pressure.beforeFree d 4 (Pressure.shape d 3))) 1 3)) pv)
    (hfin : finalCheck 64 64 QS.RowLift.jet_C43_0 72 0 0 0 (c43O pu pv) = true) :
    ∀ l ∈ J, inputValue d QS.RowLift.jet_C43_0 l = 360 * Pressure.C d 4 3 l := by
  intro l hl
  have h4 : Rep (vars4 d) J B (Pressure.axial (fun _ => (4 : ℝ))) (cstO 1 [(4, 0)]) :=
    rep_axial fun l _ => by simp [val, mono_zero]
  have hc := finalCheck_sound (rep_sub hPv (rep_mul h4 hPu)) hfin (by norm_num) hl (guards4 h hl).1
    (guards4 h hl).2
  rw [mono_zero, coeff_axial_sub, val_vars4 l jetSmall] at hc
  have hv' : val (vars d) l QS.RowLift.jet_C43_0 = inputValue d QS.RowLift.jet_C43_0 l := rfl
  rw [← hv', hc, mul_one]
  have h5 := five_C43 d l
  push_cast
  linear_combination (-72) * h5

end Sound

end

end QS.PressureQuartic
