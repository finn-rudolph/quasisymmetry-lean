module

public import QS.Lib.ClockEndBalanceTriple
public import QS.Lib.ClockCurveExclusionLiftCode

/-! The quadratic response at 6/5, in the fixed clock coordinate.
The first variations of P and Y/k are −6inH and 5tH, the second
ones −inV and tU. The rate δ of the first variation is −3in/5.
Every normalized growing mode gets two independent variations. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift.Fifth

open ActiveClock Form RowLift Triple

noncomputable section

def V := v 46
def U := v 47
def δ := v 52
def a := prod [num (-6),speed,L]
def b := prod [num 5,t,L]
def A := neg (times speed V)
def B := times t U
def δ₂ := times (num 2) δ

def y₁ : ℕ → Form
  | 0 => b
  | j+1 => Form.plus (times (Form.plus speed δ) (y₁ j)) (times a (times (raised speed j) t))

def y₂ : ℕ → Form
  | 0 => B
  | j+1 => sum [times (Form.plus speed δ₂) (y₂ j),
    times a (y₁ j),times A (times (raised speed j) t)]

def midAt (i : ℕ) :=
  if i < 5 then num 0 else
  if i < 12 then times (raised δ (i-5)) a else
  if i < 19 then y₁ (i-12) else (parts i).2

def lowAt (i : ℕ) :=
  if i < 5 then num 0 else
  if i < 12 then times (raised δ₂ (i-5)) A else
  if i < 19 then y₂ (i-12) else
  if i = 19 then v 48 else
  if i = 20 then times (neg J) (v 48) else
  if i = 21 then v 49 else
  if i = 22 then times (neg J) (v 49) else
  if i = 23 then v 50 else
  if i = 24 then v 51 else num 0

def src (i : ℕ) : Triple := ⟨packed (parts i).1,packed (midAt i),packed (lowAt i)⟩

def rt : Packed.Rule := ⟨1,[40,40],Packed.const (-1)⟩
def rd : Packed.Rule := ⟨5,[52],asPacked (times (num (-3)) speed)⟩
def rules := [rd,rd,rb,rb,rt,rt,rt,rt] ++ elementary

def test (d : ℤ) (l : Cert.CPoly) (goal : Form) :=
  verifiedT src d l &&
  Packed.check ((Packed.times (Packed.const 600) (reduceT src d l).low).rewriteAll rules)
    (side (asPacked goal) [])

def qEq := sum [times (num 375) (sq L),times (num (-2)) U,times (num 5) V]
def cEq := sum [times (num 28650) (sq L),times (num (-114)) U,times (num 335) V]
def mEq := sum [prod [num 45,D,qEq],times (num 923000) (sq L),
  times (num (-4284)) U,times (num 11610) V]

theorem q : test 2 jet_Q2_0 (prod [num (-54),sq n,qEq]) = true := by decide +kernel

theorem col : test 3 jet_C_0 (prod [num (-18),sq n,t,cEq]) = true := by decide +kernel

theorem m : test 2 jet_M_0 (prod [num 6,sq n,mEq]) = true := by decide +kernel

end

end QS.ClockCurve.Curve.Slice.Lift.Fifth
