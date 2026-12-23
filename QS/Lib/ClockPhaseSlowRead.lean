module

public import QS.Lib.ClockPhaseSlowBound
public import QS.Lib.ClockPhaseSlowLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The remainders are the negatives of the two leading polynomials
because the original three rows vanish. The factor of 64 comes from Tilt.full. -/

@[expose] public section

namespace QS.ClockCurve.PhaseSlow

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField MomentField
open Curve Curve.PhaseTest Curve.Ramification

noncomputable section

variable {u : Curve} {j : ℂ} {a : Ser} {p : Packed}

def onset (u : Curve) (j : ℂ) : Ser :=
  c (3*u.B+j*(u.d.profiles.I₂:ℂ)^2)-2*c u.n*(q u j/u.K)

def factor (u : Curve) (j : ℂ) : Ser :=
  12*u.shift j^2 + -72*(u.shift j*u.P) + -32*(u.P^2+derivative ℂ u.P)

theorem H_eval (u : Curve) (j : ℂ) : Gives (env u j) H (onset u j) := by
  let y := env u j
  have hb : Gives y (v 26) (c u.B) := by
    rw [← show y 26 = c u.B from taylor_const _ _]
    exact var _ _
  have hi : Gives y (v 35) (c (u.d.profiles.I₂:ℂ)) := by
    rw [← show y 35 = c (u.d.profiles.I₂:ℂ) from taylor_const _ _]
    exact var _ _
  have he : onset u j = ((↑(3:ℤ)*c u.B + c j*c (u.d.profiles.I₂:ℂ)^2) +
      ↑(-2:ℤ)*(c u.n*(q u j/u.K))) := by
    rw [onset,map_add,map_mul,map_mul,map_pow,map_ofNat,Int.cast_ofNat,Int.cast_neg,Int.cast_ofNat]
    ring
  rw [he]
  exact (((num _ 3).mul hb).add ((j_eval u j).mul hi.square)).add
    ((num _ (-2)).mul ((n_eval u j).mul (z_eval u j)))

theorem A_eval (u : Curve) (j : ℂ) : Gives (env u j) A (factor u j) := by
  let y := env u j
  have hh := (((num y 12).mul (var y 40).square).add
    ((num y (-72)).mul ((var y 40).mul (var y 46)))).add
      ((num y (-32)).mul ((var y 46).square.add (var y 47)))
  change Gives y A ((↑(12:ℤ)*u.shift j^2 + ↑(-72:ℤ)*(u.shift j*u.P)) +
    ↑(-32:ℤ)*(u.P^2+derivative ℂ u.P)) at hh
  simpa only [factor,Int.cast_ofNat,Int.cast_neg] using hh

theorem remainders (u : Curve) (hj : j^2 = -1) :
    Gives (env u j) remainderQ (-(256*(c u.n*(u.shift j*onset u j)))) ∧
    Gives (env u j) remainderR (-(64*(u.shift j*
      (-672*(c u.n*(u.shift j^2*(q u j/u.K)))+factor u j*onset u j)))) := by
  have hq := Q_ok
  have hr := R_ok
  simp only [check,Bool.and_eq_true] at hq hr
  obtain ⟨eq,er⟩ := base_eval u hj
  let y := env u j
  have hn : Gives y (v 2) (c u.n) := by
    rw [← show y 2 = c u.n from taylor_const _ _]
    exact var _ _
  have hs : Gives y Tilt.S (u.shift j) := var _ _
  have hz : Gives y Z (q u j/u.K) := var _ _
  have h₁ := (num y 256).mul (hn.mul (hs.mul (H_eval u j)))
  have h₂ := (num y 64).mul (hs.mul (((num y (-672)).mul
    (hn.mul (hs.square.mul hz))).add ((A_eval u j).mul (H_eval u j))))
  constructor
  · have hh := ((var y 0).square.mul (transfer eq hq.1.1.1)).add h₁.neg
    simp only [mul_zero,zero_add,Int.cast_ofNat] at hh
    exact reduce_eval hj hh
  have hh := (transfer er hr.1.1.1).add h₂.neg
  simp only [zero_add,Int.cast_ofNat,Int.cast_neg] at hh
  exact reduce_eval hj hh

end
end QS.ClockCurve.PhaseSlow
