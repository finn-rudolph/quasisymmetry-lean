module

public import QS.Lib.ClockCurveExclusionShiftRules
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Evaluating the two residual polynomials on the Taylor data. -/

@[expose] public section

namespace QS.ClockCurve.Tilt

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField

noncomputable section

variable (u : Curve) (j : ℂ)

def tail (a b s d p n : Ser) :=
  56*s^4*p - 228*s^3*d - 28*s*p*a + 22*n*s*b

def remainder :=
  12*u.sinMode 2 2 - c j * tail (u.cosMode 1 1) (u.sinMode 1 1) (u.shift j)
    (derivative ℂ (u.shift j)) u.P (c u.n)

theorem lift_zero {p : CPoly} (h : eval (jetVars u.d u.s) p = 0)
    (hs : suppOk (List.range 39) 39 (orAll p) = true) : Gives (env u j) (full p) 0 := by
  have he : Gives (env u j) (raw p) 0 := by
    intro _
    refine (eval_match ?_).trans h
    intro i hi
    rw [env,ite_eq_left (List.mem_range.mp (suppOk_spec hs i hi))]
  simpa only [mul_zero] using! (num (env u j) 64).mul he

theorem pilots :
    Gives (env u j) (full jet_Q2_0) 0 ∧ Gives (env u j) (full jet_Q2_1) 0 ∧
    Gives (env u j) (full jet_C32_0) 0 := by
  have h := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  have hm := jet_model u.hr u.hs u.rows
  have h₁ := eval_jet_Q2_1 _ _ hm.rates_ok hm.consts_ok
  rw [h.q2, map_zero] at h₁
  exact ⟨lift_zero u j h.q2 (by decide +kernel),lift_zero u j h₁ (by decide +kernel),
    lift_zero u j h.c32 (by decide +kernel)⟩

theorem Q_val : Gives (env u j) newQ
    (-64*(2*(c j*(c u.n/u.K*(u.cosMode 1 1 - 2*u.shift j^3))))) := by
  let y := env u j
  have he := (var y 19).add ((num y 2).mul ((var y 40).square.mul (var y 40))).neg
  have h := (pilots u j).1.add ((num y 64).mul
    ((num y 2).mul ((var y 39).mul ((W_val u j).mul he)))).neg
  change Gives y newQ (0 + -((64:ℤ)* ((2:ℤ)*(c j*(c u.n/u.K*
    (u.cosMode 1 1 + -((2:ℤ)*(u.shift j^2*u.shift j)))))))) at h
  convert h using 1
  push_cast
  ring

theorem top_val : Gives (env u j) Rlead (c j *
    tail (u.cosMode 1 1) (u.sinMode 1 1) (u.shift j) (derivative ℂ (u.shift j)) u.P (c u.n)) := by
  let y := env u j
  have h₂ := ((num y 56).mul ((var y 40).square.square.mul (var y 46))).add
    ((num y (-228)).mul ((var y 40).square.mul ((var y 40).mul (var y 41))))
  have h₃ := ((num y (-28)).mul ((var y 40).mul ((var y 46).mul (var y 19)))).add
    ((num y 22).mul ((var y 2).mul ((var y 40).mul (var y 20))))
  have h := (var y 39).mul (h₂.add h₃)
  change Gives y Rlead (c j*
    (((↑(56:ℤ))*( (u.shift j^2)^2*u.P)+(↑(-228:ℤ))*(u.shift j^2*
      (u.shift j*derivative ℂ (u.shift j))))+
    ((↑(-28:ℤ))*(u.shift j*(u.P*u.cosMode 1 1))+(↑(22:ℤ))*(y 2*(u.shift j*u.sinMode 1 1))))) at h
  rw [show y 2 = c u.n from taylor_const _ _] at h
  convert h using 1
  unfold tail
  push_cast
  ring

theorem R_val : Gives (env u j) newR (64 * remainder u j) := by
  let y := env u j
  obtain ⟨hQ,hD,hC⟩ := pilots u j
  have h₀ := hC.add (((show Gives y mult (val y mult) from fun _ => rfl).mul hQ).neg)
  have h₁ := (num y (-16)).mul ((var y 39).mul hD)
  have h := h₀.add (h₁.add ((num y 64).mul (((num y 12).mul (var y 22)).add (top_val u j).neg)))
  simp only [mul_zero, neg_zero, zero_add, Int.cast_ofNat] at h
  rw [remainder, sub_eq_add_neg]
  exact h

end

end QS.ClockCurve.Tilt
