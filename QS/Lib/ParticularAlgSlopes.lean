module

public import QS.Lib.ParticularAlgSlopeData
public import QS.Lib.ParticularAlgSymbols
public import QS.Lib.CertDeriv
public import QS.Lib.CertSum
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Slopes

open Cert Symbols Symbols.Form

noncomputable section

def q := v 0
def t := v 1
def y := v 2

def m : Form :=
  let f := mul (mul q (sub q y)) (add q y)
  let a := sub (add (sub (scale 2 q.sq) (mul q y)) (scale 5 q)) (add (add y.sq y) (num 6))
  add (sub (mul f (sub (sub y q) (num 6))) t.sq) (mul t a)

def dq : Form := add t (scale 2 (mul q (add y (num 1))))
def dt : Form := scale 2 (add (mul q (sub y.sq q.sq))
  (scale 2 (mul t (add (add q y) (num 1)))))
def dy : Form := scale 2 (mul y (add y (num 1)))

def comps := [(0,dq.poly),(1,dt.poly),(2,dy.poly)]
def r0 := m.poly
def r1 := derivD 0 0 comps r0
def r2 := derivD 0 0 comps r1
def r3 := derivD 0 0 comps r2
def r4 := derivD 0 0 comps r3
def r5 := derivD 0 0 comps r4

def witness := [(mult0,r0),(mult1,r1),(mult2,r2),(mult3,r3),(mult4,r4),(mult5,r5),
  ((num (-(factor:ℤ))).poly,(mul t y).poly)]

theorem check : checkSum witness = true := by decide +kernel

theorem c1 : checkDeriv 0 0 comps r0 r1 = true := by decide +kernel
theorem c2 : checkDeriv 0 0 comps r1 r2 = true := by decide +kernel
theorem c3 : checkDeriv 0 0 comps r2 r3 = true := by decide +kernel
theorem c4 : checkDeriv 0 0 comps r3 r4 = true := by decide +kernel
theorem c5 : checkDeriv 0 0 comps r4 r5 = true := by decide +kernel

end

end QS.ParticularAlg.Slopes
