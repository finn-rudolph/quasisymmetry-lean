module

public import QS.Lib.PressureInputPilot
public import QS.Data.RowLiftJetQ2
import QS.Lib.CertUnit

/-! **The input row `Q₂`.** Under `PilotRegime`, on every open set where the data are regular and the
rates hold, the jet `jet_Q2_0` is `3 Q₂` of the pressure recurrence:

`inputValue d QS.RowLift.jet_Q2_0 l = 3 * Pressure.Q d 2 l`.

The proof: `pilotIns_ok` and `rep_row` give the coefficient table of
`terminal d (shape d 2) 2` through degree 2 (`termTab2`); the kernel checks that the jet
equals `3 nu` times its entry `u¹ v⁰` after the guard substitution `ki = 1/k`, `ni = 1/nu`
(`q2_check`, `decide +kernel`), and `finalCheck_sound` turns this into the identity.
`Q d 2 = (2 - 1) n C d 2 0` and `C d 2 0 = coeff (terminal d (shape d 2) 2) 1 0`. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel

noncomputable section

/-- The coefficient table of `terminal d (shape d 2) 2` through degree 2, in the 39 variables of
`PressureRowModel`. -/
def termTab2 : OTab := terminalO 2 (pilotIns 2) (shapeO 2 (pilotIns 2) 2) 2

/-- The kernel check: `jet_Q2_0 = 3 · nu · (u v⁰ entry)` modulo the guards. -/
theorem q2_check : finalCheck 64 64 QS.RowLift.jet_Q2_0 3 (256 ^ 2) 1 0 termTab2 = true := by
  decide +kernel

section Sound

variable {d : PressureData} {J : Set ℝ}

theorem rep_termTab2 (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    Rep (vars d) J 2 (Pressure.terminal d (Pressure.shape d 2) 2) termTab2 :=
  rep_row (pilotIns_ok h hR hP (n := 2) (by norm_num) (by norm_num)) (by unfold B; norm_num) le_rfl
    (by norm_num)

/-- **`Q₂` is identified** on `J` under `PilotRegime`. -/
theorem q2_input (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    ∀ l ∈ J, inputValue d QS.RowLift.jet_Q2_0 l = 3 * Pressure.Q d 2 l := by
  intro l hl
  have hg := pilot_guards h hl
  have hc := finalCheck_sound (rep_termTab2 h hR hP) q2_check (by norm_num) hl hg.1 hg.2
  rw [mono_unit] at hc
  have hv : val (vars d) l QS.RowLift.jet_Q2_0 = inputValue d QS.RowLift.jet_Q2_0 l := rfl
  rw [← hv, hc]
  unfold Pressure.Q Pressure.C Pressure.column Pressure.coeff
  have hn : vars d 2 l = d.profiles.n := rfl
  have hk : key 1 0 = Finsupp.single 0 (2 - 1 - 0) + Finsupp.single 1 0 := rfl
  rw [hn, hk]
  push_cast
  ring

end Sound

end

end QS.PressureInput
