module

public import QS.Lib.ClockPhaseChecks
public import QS.Lib.ClockPhaseShift
public import QS.Lib.ClockCurveExclusionShiftEval
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The signed change of slots is exact before taking limits. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open Pressure Cert RowLift PressurePlace PressurePlace.Face PressurePlace.Face.ClockPhase

def data (u : Curve) (j : ℂ) (i : ℕ) :=
  if i < 12 then jetVars u.d u.s i
  else if i < 19 then (derivative ℂ)^[i-12] (q u j)
  else if i = 19 then c j
  else if i < 25 then 0
  else if i < 39 then jetVars u.d u.s i
  else if i < 45 then jetVars u.d u.s (i-20)
  else jetVars u.d u.s (i-6)

theorem q_jet (u : Curve) (j : ℂ) (m : ℕ) :
    (derivative ℂ)^[m] (q u j) =
      (derivative ℂ)^[m] u.p-c j*(derivative ℂ)^[m] u.Y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply',ih,map_sub,derivative_mul,
      show derivative ℂ (c j) = 0 from derivative_C j,zero_mul,zero_add]

theorem signed_val (u : Curve) (hj : j^2 = -1) (i : ℕ) :
    (signed i).val (data u j) = jetVars u.d u.s i := by
  by_cases hi : i < 12
  · simp [signed,signedVar,hi,show ¬19 ≤ i by omega,
      show i < 39 by omega,Formula.val,data]
  by_cases hl : i < 19
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    simp only [signed,signedVar,ite_eq_left hl,ite_eq_right hi,Formula.val,data,
      show ¬19 ≤ 12+m by omega, false_and,ite_eq_left (show 12+m < 39 by omega),
      show ¬ 19 < 12 by decide,show ¬ 19 < 19 by decide,ite_true,ite_false,
      Nat.add_sub_cancel_left,show 12+m-7 = 5+m by omega,ite_eq_left (show 5+m < 12 by omega)]
    rw [q_jet,jet_p _ _ m (by omega),jet_Y _ _ m (by omega),
      ← Tilt.taylor_iter,← Tilt.taylor_iter]
    have hs : c j ^ 2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
    change c j * (_ + _ * (derivative ℂ)^[m] u.p) = (derivative ℂ)^[m] u.Y
    push_cast
    linear_combination -((derivative ℂ)^[m] u.Y)*hs
  by_cases hm : i < 25
  · simp [signed,hm,show 19 ≤ i by omega,Formula.val,data,
      show ¬i+20 < 12 by omega,show ¬i+20 < 19 by omega,show i+20 ≠ 19 by omega,
      show ¬i+20 < 25 by omega,show ¬i+20 < 39 by omega,show i+20 < 45 by omega]
  by_cases hn : i < 39
  · simp [signed,hm,hn,signedVar,hi,hl,Formula.val,data,show i ≠ 19 by omega]
  simp [signed,hm,hn,Formula.val,data,show ¬i+6 < 12 by omega,show ¬i+6 < 19 by omega,
    show i+6 ≠ 19 by omega,show ¬i+6 < 25 by omega,show ¬i+6 < 39 by omega,
    show ¬i+6 < 45 by omega]

theorem change_zero {p : CPoly} (hc : valid p = true) (hj : j^2 = -1)
    (hz : eval (jetVars u.d u.s) p = 0) : eval (data u j) (changed p) = 0 := by
  rw [valid,Bool.and_eq_true] at hc
  have hs : data u j 19 ^ 2 = -1 := by
    change c j ^ 2 = -1
    rw [← map_pow,hj,map_neg,map_one]
  rw [changed,lower_sum _ hs,Formula.eval_poly _ hc.2]
  unfold sub at hc ⊢
  rw [val_substitute _ _ hc.1,
    funext (signed_val u hj),hz]

theorem signed_rows (u : Curve) (hj : j^2 = -1) :
    eval (data u j) (changed jet_Q2_0) = 0 ∧ eval (data u j) (changed jet_C_0) = 0 ∧
    eval (data u j) (changed jet_C32_0) = 0 := by
  have hp := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  have he := reduced u.hr u.hs u.rows hp
  exact ⟨change_zero q_ok hj he.q,change_zero c_ok hj he.c,change_zero c32_ok hj hp.c32⟩

end
end QS.ClockCurve.Curve.PhaseTest
