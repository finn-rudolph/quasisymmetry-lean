module

public import QS.Lib.ClockUnitPlaceFaces
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! First variation in s=1/x. For the fractional test take the correction
at exponent m; in the integer comparison put m=1 and retain the next
weight as well. Multiplying M by k₀² and C by -j gives short projections. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

namespace Lift

open RowLift Form
open Grade (plain)

def K := Form.sq (v 0)
def J := v 39
def N := v 2
def U := v 5
def V := v 6
def m := v 7
def I := v 35
def B := v 26
def delta := Form.plus (v 27) (times (num (-1)) (v 25))

def speed (keep : Bool) := if keep then num 1 else m
def slope := prod [num 2,J,N,Form.sq (v 1)]

def tilt (keep : Bool) : ℕ → Form
  | 0 => prod [num (-1),speed keep,U]
  | i+1 =>
    let q := times (tilt keep i) (Form.plus (num (i+1:ℕ)) (times (num (-1)) (speed keep)))
    if keep then Form.plus q (prod [num (-1),slope,num (Nat.factorial (i+1))]) else q

def spin (keep : Bool) : ℕ → Form
  | 0 => V
  | i+1 => times (spin keep i)
      (if i = 1 then times (num (-1)) (speed keep) else
        Form.plus (num ((i:ℤ)-1)) (times (num (-1)) (speed keep)))

def param (keep : Bool) (i : ℕ) :=
  if i = 0 then times (v 0) U else if i = 1 then prod [num (-1),v 1,U]
  else if keep ∧ i = 19 then times N (v 20)
  else if keep ∧ 20 ≤ i ∧ i < 25 then v (i+30)
  else num 0

def base : Parts := ⟨num 1,fun i => num (Nat.factorial i),fun _ => num 0,Form.v⟩
def changeAt (keep : Bool) : Parts := ⟨num 0,tilt keep,spin keep,param keep⟩
def data (keep : Bool) := codes base (changeAt keep)

theorem slots (keep : Bool) : formed base (changeAt keep) = true := by
  cases keep <;> decide +kernel

/-- All input checks are repeated for the correction. In particular
the lower-weight terms are taken from the signed rows themselves. -/
def layer (keep : Bool) (d : ℤ) (l : Cert.CPoly) : Packed :=
  let L := (useRow true l).terms
  let R := readRow keep (data keep) Face.edge.R (plain d) L
  ⟨R.lo.terms,goodRow true l && L.all (test pureG Face.edge.R (plain d)) && R.ok⟩

def q (keep : Bool) := layer keep 2 jet_Q2_0
def cRow (keep : Bool) := Packed.times (Slice.Lift.asPacked (times (num (-1)) J))
  (layer keep 3 jet_C_0)
def mRow (keep : Bool) := Packed.times (Slice.Lift.asPacked K) (layer keep 4 jet_M_0)
def nRow := layer true 5 jet_N_0

def pp : Packed.Rule := ⟨1,[37],Slice.Lift.asPacked
  (sum [num (-1),times (num 2) (v 27),times (num (-4)) (v 25)])⟩
def cos : Packed.Rule := ⟨1,[19],Slice.Lift.asPacked (prod [num (-4),J,N])⟩
def kk : Packed.Rule := ⟨1,[0,0],Slice.Lift.asPacked (times (num 4) Face.profile)⟩
def rules := [pp,pp,cos,cos,Tilt.rk,Tilt.rk,Tilt.rk,Tilt.rk,Tilt.rn,Tilt.rn,
  kk,kk,kk,kk,Tilt.rj,Tilt.rj,Tilt.rj,Tilt.rj]

def eqn (p : Packed) (a : Form) :=
  Packed.check (p.rewriteAll rules) ((Slice.Lift.asPacked a).rewriteAll rules)

def qTest := prod [Form.plus m (num 2),Form.plus (times (num 2) m) (num (-1)),
  Form.plus (times K U) (times (num 4) V)]
def cTest := Form.plus (prod [num (-3),K,U,sum [times (num 2) (cube m),
    times (num 9) (Form.sq m),times (num (-12)) m,num 8]])
  (prod [num 12,V,sum [times (num 2) (cube m),times (num (-19)) (Form.sq m),
    times (num (-26)) m,num 76]])
def mTest := Form.plus (prod [num (-1),K,U,sum [times (num 24) (cube m),
    times (num 293) (Form.sq m),times (num (-78)) m,num 64]])
  (prod [num (-4),V,sum [times (num 12) (cube m),times (num 611) (Form.sq m),
    times (num 378) m,num (-1754)]])

/-- At m=1 the coefficients of k₀²U and V in Q,C are (3,12)
and (-21,396). Eliminate both unknowns before taking imaginary parts.
Multiply each identity by the unit K = k₀² first. This clears the
inverse square from Ds before substituting K = 4(I₂²−3jB). -/
def combM := Packed.times (Slice.Lift.asPacked (prod [K,num 12,N]))
  (Packed.plus (Packed.times (Packed.const 5) (mRow true))
    (Packed.plus (Packed.times (Packed.const 197) (q true))
      (Packed.times (Packed.const (-44)) (cRow true))))
def combN := Packed.times (Slice.Lift.asPacked (prod [K,num 3,N]))
  (Packed.plus nRow (Packed.plus (Packed.times (Packed.const 5023) (q true))
    (Packed.times (Packed.const 360) (cRow true))))

def detM := sum [prod [num (-12),J,B,sum [times (num (-37)) K,times (num (-32)) (Form.sq I),
    prod [num 540,delta,K],times (num (-504)) (Form.sq N)]],
  prod [num 432,I,N],times (num 9216) (Form.sq delta),times (num 864) (v 27),
  times (num (-1728)) (v 25),times (num 4608) (v 30),num (-1008),prod [num (-2160),J,v 29,K]]
def detN := sum [times (num (-7056)) (Form.sq B),prod [num (-48816),J,B,Form.sq N],
  prod [num (-34128),I,N],times (num 56448) (Form.sq delta),times (num 42336) (v 25),
  times (num (-21168)) (v 27),times (num 28224) (v 30),num 7056]

def projected (t : Form) := prod [K,num (-1),J,K,t]

structure Checks : Prop where
  q_ok : eqn (q false) qTest = true
  c_ok : eqn (cRow false) cTest = true
  m_ok : eqn (mRow false) mTest = true
  projectM : eqn combM (projected detM) = true
  projectN : eqn combN (projected detN) = true

end Lift

end

end QS.ClockCurve.Curve.UnitPlace
