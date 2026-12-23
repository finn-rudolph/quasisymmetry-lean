module

public import QS.Lib.ClockCurveExclusionCurve
public import QS.Lib.ActiveClockFieldReduced
public import QS.Lib.RowLiftRowN
import QS.Lib.PressureInputIdentification

/-! The fourth reduced equation, from C₄₃. As in ActiveClockFieldPilot,
make the rates exact on the open interval by a flat change of torsion
before using the input identifications. The resulting equation applies
with every permitted oscillator present. -/

public section

namespace QS.ClockCurve.Curve

open Pressure TaylorField LaurentSeries PressureRowModel Cert RowLift ActiveClock Filter Topology

variable (u : Curve)

theorem fourth_input : eval (jetVars u.d u.s) jet_C43_0 = 0 := by
  have h' := corrected_regular u.hr
  have hR := ratesOn_of_riccatiOn h' (corrected_riccati u.d u.J)
  have hp := pilot_of_active u.hc u.hs u.le_four u.active
  have he := PressureInput.c43_input _ _ h' hR hp
  have hev : inputValue (replaceTau u.d (corrected u.d)) jet_C43_0 =ᶠ[𝓝 u.s]
      (fun l => 360 * Pressure.C (replaceTau u.d (corrected u.d)) 4 3 l) :=
    eventually_of_mem (u.hr.isOpen.mem_nhds u.hs) he
  have h₄ := u.rows.2 4 (by decide) u.four_le
  rw [corrected_vars u.hr u.hs u.rows, eval_jetVars h' u.hs, taylor_congr hev,
    taylor_const_mul, ← ((corrected_same u.hr u.hs u.rows).C_eq 4 3).eq,
    h₄.2 3 (by decide) (by decide), mul_zero]

theorem four_rows : Reduced (jetVars u.d u.s) ∧ eval (jetVars u.d u.s) jet_N_0 = 0 := by
  have hr := reduced u.hr u.hs u.rows (pilot_equations u.hr u.hs
    (pilot_of_active u.hc u.hs u.le_four u.active) u.two_le u.rows)
  refine ⟨hr,?_⟩
  have hh := row_N_model _ _ (jet_model u.hr u.hs u.rows)
  have ha : eval (jetVars u.d u.s) mult_N_28 = -1 := by simp [mult_N_28, mono_zero]
  simp only [u.fourth_input,hr.q,hr.c,hr.m,map_zero,mul_zero,zero_add,ha] at hh
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr one_ne_zero)

end QS.ClockCurve.Curve
