module

public import QS.Lib.ClockDiskInputWide
public import QS.Data.ClockDiskInputRowQ4
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! The free solve and the post-solve column of index zero.
The unrestricted Q₄ jet from gen/clock_disk_q4.py is evaluated with
the two additional slots of ClockDiskInputWide. -/

@[expose] public section

namespace QS.PressurePlace.Quartic

open PressureInput Cert

noncomputable section

def supportF : Bool := withinTable 48 F.N && withinTable 48 F.L && withinTable 48 F.T

def solved4 : TTab := advT 4 wideInputs 4 F

/-- 60 Q₄ = 180 n [u³] terminal at the solved shape. -/
def checkQ4 : Bool :=
  finalCheck 64 64 rowQ4 180 (256 ^ 2) 3 0 (terminalO 4 wideInputs solved4 4)

variable {d : PressureData} {J : Set ℝ}

/-- The last pivot uses the column of index one of the original
unsolved triple. Its variation in column zero is retained. -/
theorem solved_of_checks (ha : checkLong = true) (hb : checkJac = true) (hs : supportF = true)
    (h : d.RegularOn J) (hr : d.RatesOn J) :
    RepT (wide d) J B (Pressure.shape d 4) solved4 := by
  have hf := before_of_checks ha hb h hr
  simp only [supportF, Bool.and_eq_true] at hs
  have hF : RepT (wide d) J B (Pressure.beforeFree d 4 (Pressure.shape d 3)) F :=
    ⟨extend_rep (wide_agrees d) hf.1 hs.1.1, extend_rep (wide_agrees d) hf.2.1 hs.1.2,
      extend_rep (wide_agrees d) hf.2.2 hs.2⟩
  exact rep_advT (wide_inputs_ok h hr) hF le_rfl (by decide) (by decide)

theorem q4_of_checks (ha : checkLong = true) (hb : checkJac = true) (hs : supportF = true)
    (hq : checkQ4 = true) (h : d.RegularOn J) (hr : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    val (wide d) l rowQ4 = 60 * Pressure.Q d 4 l := by
  have hi := wide_inputs_ok h hr
  have hX := solved_of_checks ha hb hs h hr
  have ht := rep_terminal hi (hX.mono (by decide)) le_rfl (by decide)
  have hg := hi.env.guards l hl
  unfold checkQ4 at hq
  have hc := finalCheck_sound ht hq (by decide) hl hg.1 hg.2
  rw [hc, mono_unit]
  change (↑(180 : ℤ) : ℝ) * d.profiles.n * Pressure.C d 4 0 l = _
  rw [Pressure.Q]
  push_cast
  ring

end

end QS.PressurePlace.Quartic
