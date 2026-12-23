module

public import QS.Lib.ClockDiskInputCurve
public import QS.Lib.ClockDiskInputQ4
import QS.Lib.ParticularPlaceEval

/-! The second quartic jet used by the bounded-spin tests. The
additional slots are derivatives of the two seventh jets already
identified for C₄₂. No extra hypothesis on the curve is needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock PressureRowModel PressurePlace.Quartic
open Cert Filter Topology LaurentSeries

noncomputable section

variable (u : Curve)

def diskVars8 : ℕ → Ser
  | 48 => (derivative ℂ)^[8] u.p
  | 49 => (derivative ℂ)^[8] u.Y
  | i => u.diskVars i

theorem diskVars8_corrected :
    u.diskVars8 = fun i => taylorAt (wide (replaceTau u.d (corrected u.d)) i) u.s := by
  funext i
  have he (j : ℕ) := congrArg (derivative ℂ) (congrFun u.diskVars_corrected j)
  by_cases hp : i = 48
  · subst i
    rw [diskVars8, wide, Function.iterate_succ_apply', Function.iterate_succ_apply' deriv, taylor_deriv]
    exact he 42
  by_cases hy : i = 49
  · subst i
    rw [diskVars8, wide, Function.iterate_succ_apply', Function.iterate_succ_apply' deriv, taylor_deriv]
    exact he 43
  unfold diskVars8 wide
  split <;> try contradiction
  split <;> first | contradiction | exact congrFun u.diskVars_corrected i

theorem q4_input_of_checks (ha : checkLong = true) (hb : checkJac = true) (hs : supportF = true)
    (hq : checkQ4 = true) : eval u.diskVars8 rowQ4 = 0 := by
  let d := replaceTau u.d (corrected u.d)
  have h := corrected_regular u.hr
  have hr := ratesOn_of_riccatiOn h (corrected_riccati u.d u.J)
  have hn := u.hr.isOpen.mem_nhds u.hs
  have hs' := fun i => (smooth_wide h i).contDiffAt hn
  have hev : (fun l => eval (fun i => wide d i l) rowQ4) =ᶠ[𝓝 u.s] (fun l => 60 * Q d 4 l) :=
    eventually_of_mem hn (fun _ hl => q4_of_checks ha hb hs hq h hr hl)
  rw [u.diskVars8_corrected, ← (PressurePlace.Rows.transfer_eval hs' rowQ4).2, taylor_congr hev,
    taylor_const_mul, ← ((corrected_same u.hr u.hs u.rows).Q_eq 4).eq,
    (u.rows.2 4 (by decide) u.four_le).1, mul_zero]

end

end QS.ClockCurve.Curve
