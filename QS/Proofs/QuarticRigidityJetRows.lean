module

public import QS.Data.QuarticRigidityJetC32
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! The two undivided equations at constant curvature, read from the defining recurrence. -/

public section

namespace QS.Quartic.Tables

open QS.Cert PressureInput PressureQuartic

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

theorem jq2_val (h : FixedK d J k) (l : ℝ) (hl : l ∈ J) :
    val (coords d (jets d)) l jq2 = 3 * Pressure.Q d 2 l := by
  have hi := jet_ins_ok h (n := 2) (by decide) (by decide)
  have hg := hi.env.guards l hl
  have hc := finalCheck_sound
    (rep_row hi (by unfold B; norm_num) le_rfl (by norm_num)) jq2_check (by norm_num) hl hg.1 hg.2
  rw [hc, mono_unit]
  unfold Pressure.Q Pressure.C Pressure.column Pressure.coeff
  have hn : coords d (jets d) 2 l = d.profiles.n := rfl
  have hk : key 1 0 = Finsupp.single 0 (2 - 1 - 0) + Finsupp.single 1 0 := rfl
  rw [hn, hk]
  push_cast
  ring

theorem jc32_val (h : FixedK d J k) (l : ℝ) (hl : l ∈ J) :
    val (coords d (jets d)) l jc32 = 24 * Pressure.C d 3 2 l := by
  have hi := jet_ins_ok h (n := 3) (by decide) (by decide)
  have hg := hi.env.guards l hl
  have hc := finalCheck_sound (rep_row hi (by decide) le_rfl (by decide))
    jc32_check (by decide) hl hg.1 hg.2
  rw [hc, mono_zero]
  change ((24 : ℤ) : ℝ) * 1 * Pressure.C d 3 2 l = _
  push_cast
  ring

end QS.Quartic.Tables
