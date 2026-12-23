module

public import QS.Lib.ClockDiskInput
public import QS.Lib.ClockCurveExclusionCurve
public import QS.Lib.ActiveClockFieldPilot
import QS.Lib.ClockCurveExclusionShiftEval
import QS.Lib.ParticularPlaceEval
import Mathlib.Tactic.IntervalCases

/-! Specialization to the clock curve at its one Taylor center.

The corrected torsion satisfies the rate equations on the open set.
It has the original Taylor series at the center, including after any
number of derivatives. The ten disk equations are used only there. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock PressureRowModel PressurePlace.Quartic
open Cert Filter Topology LaurentSeries
open scoped ContDiff

noncomputable section

variable (u : Curve)

/-- The clock-curve substitution into the unrestricted quartic tables.
The zeros imposed in the lower rows displace four strength coefficients to slots 44–47.
In particular no mode has been set to zero. -/
def diskVars : ℕ → Ser
  | 31 | 32 | 33 | 34 => 0
  | 39 => c (u.d.profiles.b 4 0)
  | 40 => u.sinMode 3 1
  | 41 => u.sinMode 3 3
  | 42 => (derivative ℂ)^[7] u.p
  | 43 => (derivative ℂ)^[7] u.Y
  | 44 => jetVars u.d u.s 31
  | 45 => jetVars u.d u.s 32
  | 46 => jetVars u.d u.s 33
  | 47 => jetVars u.d u.s 34
  | i => jetVars u.d u.s i

private theorem fixed_Y :
    SameJet u.s u.d.Yc (replaceTau u.d (corrected u.d)).Yc := by
  have hk := u.hr.curvature.contDiffAt (u.hr.isOpen.mem_nhds u.hs)
  have hn : ContDiffAt ℝ ∞ (fun l => u.d.profiles.n / u.d.kSq l) u.s :=
    contDiffAt_const.div (hk.pow 2) (pow_ne_zero _ (u.hr.positive _ u.hs).ne')
  exact ((corrected_same u.hr u.hs u.rows).same.sub (SameJet.const _)).add (SameJet.of_smooth hn)

theorem diskVars_corrected :
    u.diskVars = fun i => taylorAt (expanded (replaceTau u.d (corrected u.d)) i) u.s := by
  have hp := pilot_of_active u.hc u.hs u.le_four u.active
  have hv := corrected_vars u.hr u.hs u.rows
  funext i
  by_cases hi : i ≤ 47
  · interval_cases i <;> try first | rfl | exact congrFun hv _
    · change 0 = taylorAt (fun _ => u.d.profiles.b 0 3) u.s
      rw [taylor_const, hp.2.2, Complex.ofReal_zero, map_zero]
    · change 0 = taylorAt (fun _ => u.d.profiles.j₂) u.s
      rw [taylor_const, hp.1, Complex.ofReal_zero, map_zero]
    · change 0 = taylorAt (fun _ => u.d.profiles.j₄) u.s
      rw [taylor_const, hp.2.1, Complex.ofReal_zero, map_zero]
    · change 0 = taylorAt (fun _ => u.d.profiles.j₂ / u.d.profiles.n ^ 2) u.s
      rw [taylor_const, hp.1, zero_div, Complex.ofReal_zero, map_zero]
    · exact (taylor_const _ _).symm
    · exact Tilt.taylor_iter _ _ _
    · exact (Tilt.taylor_iter _ _ _).trans (u.fixed_Y.iterate 7).eq
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 48 ≤ i by omega)
    rw [Nat.add_comm]
    rfl

/-- Transfer a polynomial identity for any corrected row. Its Taylor
vanishing is sufficient, independently of its values off the center. -/
theorem disk_transfer {p : CPoly} {a : ℝ} {f g : ℝ → ℝ}
    (he : ∀ l ∈ u.J, PressureInput.val (expanded (replaceTau u.d (corrected u.d))) l p = a * g l)
    (hf : SameJet u.s f g) (h0 : taylorAt f u.s = 0) : eval u.diskVars p = 0 := by
  have hn := u.hr.isOpen.mem_nhds u.hs
  have hs := fun i => (smooth (corrected_regular u.hr) i).contDiffAt hn
  have hev : (fun l => eval (fun i => expanded (replaceTau u.d (corrected u.d)) i l) p)
      =ᶠ[𝓝 u.s] (fun l => a * g l) := eventually_of_mem hn he
  rw [u.diskVars_corrected, ← (PressurePlace.Rows.transfer_eval hs p).2, taylor_congr hev,
    taylor_const_mul, ← hf.eq, h0, mul_zero]

theorem c42_input_of_checks (ha : checkLong = true) (hb : checkJac = true) (hc : check42 = true) :
    eval u.diskVars row42 = 0 := by
  have h := corrected_regular u.hr
  have hr := ratesOn_of_riccatiOn h (corrected_riccati u.d u.J)
  exact u.disk_transfer (fun _ hl => c42_of_checks ha hb hc h hr hl)
    ((corrected_same u.hr u.hs u.rows).C_eq 4 2)
    ((u.rows.2 4 (by decide) u.four_le).2 2 le_rfl (by decide))

end

end QS.ClockCurve.Curve
