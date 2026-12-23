module

public import QS.Lib.PressureInputRow3TV
public import QS.Data.RowLiftJetC32
public import QS.Data.RowLiftJetQ3
import QS.Lib.CertUnit
import QS.Lib.CertSum

/-! **The input rows `C₃₂` and `Q₃`.** Under `PilotRegime`, on every open set where the data are
regular and the rates hold, the two jets are the following multiples of the pressure rows.

`inputValue d jet_C32_0 l = 24 * Pressure.C d 3 2 l`,
`inputValue d jet_Q3_0 l = 12 * Pressure.Q d 3 l`.

Both read the terminal polynomial of row 3, `terminal d (shape d 3) 3` (homogeneous of degree 2):
`C d 3 2 = coeff (terminal …) 0 2` and `Q d 3 = (3 - 1) n coeff (terminal …) 2 0`.

Its coefficient table comes from the table instance at table degree 3 (`pilotIns_ok`). The
kernel calculation is split at the literal tables in `QS/Data/PressureInputRow3Data.lean` to
limit memory use. Each stage is recomputed from the previous literal and compared by `eqvT` /
`eqvO` (`PressureInputRow3X2`: `shape d 2`; `…EU`, `…LO`, `…BF`: the three corrections of
`beforeFree d 3`; `…PU`, `…X3`: `Pu`, `Pv` of `beforeFree d 3`, giving `shape d 3`; `…PUX`,
`…T`, `…TV`: `W`, `Pu`, `Pv` of `shape d 3`, giving the terminal polynomial; one heavy check
per module), and `rep_eqv` with the split lemmas `rep_bf_split`, `rep_adv_split`,
`rep_terminal_splitW` carries the representation along. The kernel then compares the entries
`u⁰ v²` with `jet_C32_0 / 24` and `u² v⁰` with `jet_Q3_0 / (24 nu)` after the guard
substitution (`c32_check`, `q3_check`). -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

/-- `jet_C32_0 = 24 · (u⁰ v² entry)` modulo the guards. -/
theorem c32_check : finalCheck 64 64 QS.RowLift.jet_C32_0 24 0 0 2 term3T = true := by
  decide +kernel

/-- `jet_Q3_0 = 24 · nu · (u² v⁰ entry)` modulo the guards. -/
theorem q3_check : finalCheck 64 64 QS.RowLift.jet_Q3_0 24 (256 ^ 2) 2 0 term3T = true := by
  decide +kernel

section Sound

variable {d : PressureData} {J : Set ℝ}

theorem rep_term3 (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    Rep (vars d) J 3 (Pressure.terminal d (Pressure.shape d 3) 3) term3T := by
  have hI := pilotIns_ok h hR hP (n := 3) (by norm_num) (by norm_num)
  have hG := hI.env.guards
  have hn : 3 + 2 ≤ B := by unfold B; norm_num
  have hX2 : RepT (vars d) J B (Pressure.shape d 2) x2L :=
    repT_eqv hG (rep_shape hI hn 2 (by norm_num)) x2_check
  have hBF : RepT (vars d) J B (Pressure.beforeFree d 3 (Pressure.shape d 2)) bf3T :=
    rep_bf_split hI hX2 le_rfl (by norm_num) hn tt_check a_check b_check
  have hX3 : RepT (vars d) J B (Pressure.shape d 3) x3T :=
    rep_adv_split hI hBF le_rfl (by norm_num) hn pu3_check pv3_check
  exact rep_terminal_splitW hI (hX3.mono (by unfold B; norm_num)) le_rfl (by norm_num) wx_check pux_check
    pvx_check

/-- **`C₃₂` is identified** on `J` under `PilotRegime`. -/
theorem c32_input (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    ∀ l ∈ J, inputValue d QS.RowLift.jet_C32_0 l = 24 * Pressure.C d 3 2 l := by
  intro l hl
  have hg := pilot_guards h hl
  have hc := finalCheck_sound (rep_term3 h hR hP) c32_check (by norm_num) hl hg.1 hg.2
  rw [mono_zero] at hc
  have hv : val (vars d) l QS.RowLift.jet_C32_0 = inputValue d QS.RowLift.jet_C32_0 l := rfl
  rw [← hv, hc]
  unfold Pressure.C Pressure.column Pressure.coeff
  have hk : key 0 2 = Finsupp.single 0 (3 - 1 - 2) + Finsupp.single 1 2 := rfl
  rw [hk]
  push_cast
  ring

/-- **`Q₃` is identified** on `J` under `PilotRegime`. -/
theorem q3_input (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    ∀ l ∈ J, inputValue d QS.RowLift.jet_Q3_0 l = 12 * Pressure.Q d 3 l := by
  intro l hl
  have hg := pilot_guards h hl
  have hc := finalCheck_sound (rep_term3 h hR hP) q3_check (by norm_num) hl hg.1 hg.2
  rw [mono_unit] at hc
  have hv : val (vars d) l QS.RowLift.jet_Q3_0 = inputValue d QS.RowLift.jet_Q3_0 l := rfl
  rw [← hv, hc]
  unfold Pressure.Q Pressure.C Pressure.column Pressure.coeff
  have hn : vars d 2 l = d.profiles.n := rfl
  have hk : key 2 0 = Finsupp.single 0 (3 - 1 - 0) + Finsupp.single 1 0 := rfl
  rw [hn, hk]
  push_cast
  ring

end Sound

end

end QS.PressureInput
