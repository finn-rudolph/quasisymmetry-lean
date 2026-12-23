module

public import QS.Lib.ClockCurveExclusionRational
public import QS.Lib.ActiveClockFieldReduced
import Mathlib.Tactic.IntervalCases

/-! Exact evaluation of the packed reduced rows in ℂ(X).
Slots 0,1 hold K and its inverse. The square test is done
on all three original rows, including the phase contributions. -/

@[expose] public section

namespace QS.ClockCurve.Rational

open ActiveClock Cert RowLift

noncomputable section

structure Parameters where
  n : ℂ
  b20 : ℂ
  b11 : ℂ
  b02 : ℂ
  c30 : ℂ
  c21 : ℂ
  c12 : ℂ
  I₂ : ℂ
  I₄ : ℂ
  pp : ℂ

def params (u : Curve) : Parameters where
  n := u.n
  b20 := u.d.profiles.b 2 0
  b11 := u.d.profiles.b 1 1
  b02 := u.d.profiles.b 0 2
  c30 := u.d.profiles.b 3 0
  c21 := u.d.profiles.b 2 1
  c12 := u.d.profiles.b 1 2
  I₂ := u.d.profiles.I₂
  I₄ := u.d.profiles.I₄
  pp := u.d.profiles.pp

structure Jets where
  K : Rat
  x : Rat
  p : Rat
  Y : Rat
  a : Rat
  b : Rat
  c₂ : Rat
  d : Rat

def inputs (P : Parameters) (τ : ℂ) (J : Jets) (i : ℕ) : Rat :=
  if 5 ≤ i ∧ i < 12 then (flow τ)^[i-5] J.p
  else if 12 ≤ i ∧ i < 19 then (flow τ)^[i-12] J.Y
  else match i with
  | 0 => J.K
  | 1 => J.K⁻¹
  | 2 => C₀ P.n
  | 3 => (C₀ P.n)⁻¹
  | 4 => J.x
  | 19 => J.a
  | 20 => J.b
  | 21 => J.c₂
  | 22 => J.d
  | 25 => C₀ P.b20
  | 26 => C₀ P.b11
  | 27 => C₀ P.b02
  | 28 => C₀ P.c30
  | 29 => C₀ P.c21
  | 30 => C₀ P.c12
  | 35 => C₀ P.I₂
  | 36 => C₀ P.I₄
  | 37 => C₀ P.pp
  | _ => 0

def valid (m : ℕ) : Bool :=
  decide (m < 256^38 ∧ digit m 0 % 2 = 0 ∧ digit m 1 % 2 = 0 ∧
    digit m 23 = 0 ∧ digit m 24 = 0 ∧ digit m 31 = 0 ∧ digit m 32 = 0 ∧
    digit m 33 = 0 ∧ digit m 34 = 0)

def ex (m i : ℕ) := if i < 2 then digit m i/2 else digit m i

def allowed (p : CPoly) := p.all (fun a => valid a.2)

theorem check_QCM :
    allowed jet_Q2_0 = true ∧ allowed jet_C_0 = true ∧ allowed jet_M_0 = true := by
  decide +kernel

def term (x : ℕ → Rat) (m : ℕ) := ∏ i ∈ Finset.range 38, x i ^ ex m i

def row (x : ℕ → Rat) (p : CPoly) :=
  (p.map fun a => (a.1:Rat)*term x a.2).sum

structure Equations (P : Parameters) (τ : ℂ) (J : Jets) : Prop where
  q : row (inputs P τ J) jet_Q2_0 = 0
  c : row (inputs P τ J) jet_C_0 = 0
  m : row (inputs P τ J) jet_M_0 = 0

structure Represents (u : Curve) {τ : ℂ} {z : Ser} (h : Eigen τ z) (J : Jets) : Prop where
  K : atPhase h J.K = u.K
  x : atPhase h J.x = u.x
  p : atPhase h J.p = u.p
  Y : atPhase h J.Y = u.Y
  a : atPhase h J.a = u.cosMode 1 1
  b : atPhase h J.b = u.sinMode 1 1
  c₂ : atPhase h J.c₂ = u.cosMode 2 2
  d : atPhase h J.d = u.sinMode 2 2

end

end QS.ClockCurve.Rational
