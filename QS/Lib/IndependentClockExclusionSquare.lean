module

public import QS.Lib.IndependentClockExclusionStationTable
public import Mathlib.RingTheory.PowerSeries.Basic

/-! The quadratic zero-spin comparison. With X = 1 expand directly
in a test variable ε. U and its derivatives change at order two,
T and its jets at order one. The ambient ring for these identities
can be any extension of ℂ. -/

@[expose] public section

namespace QS.ClockExclusion.Square

open ActiveClock Cert RowLift PressurePlace PressurePlace.Face Formula Edge

noncomputable section

def p := x 0
def u := x 1
def e := x 2
def r := sum [x 4,prod [.c (-3),x 3]]
def w := x 10
def t := x 11
def a := x 12
def b := x 13
def z := x 16

def model : ℕ → Formula
  | 5 => Formula.add p (prod [u,power z 2])
  | 6 => prod [w,power z 2]
  | 7 => prod [x 14,power z 2]
  | 12 => prod [t,z]
  | 13 => prod [a,z]
  | 14 => prod [b,z]
  | 15 => prod [x 15,z]
  | i => Station.model i

def qForm := sum [prod [.c (-6),u],prod [.c 2,w],
  prod [sum [prod [.c (-4),p],.c (-2)],power t 2],
  prod [sum [prod [.c (-16),p],.c (-4)],t,a],
  prod [.c 8,t,b],prod [.c 8,power a 2]]

def cForm := sum [prod [sum [prod [.c 108,e],prod [.c 48,power p 2],
  prod [.c (-132),p],.c 54],t],prod [sum [prod [.c 12,p],.c (-6)],a],
  prod [.c (-6),b]]

def mForm := sum [prod [sum [prod [.c (-18),r],prod [.c 72,p],.c 12],u],
  prod [sum [prod [.c 1260,e],prod [.c (-18),r],prod [.c 432,power p 2],
    prod [.c (-1236),p],.c 594],power t 2],
  prod [sum [prod [.c (-72),r],prod [.c 216,p],.c 60],t,a],prod [.c (-36),t,b]]

def qRow := Station.change (Site.Fibre.face 2 jet_Q2_0)
def cRow := Station.change (Site.Fibre.face 3 jet_C_0)
def mRow := Station.change (Site.Fibre.face 2 jet_M_0)

def slice (k : ℕ) (f : Formula) := f.poly.filter (fun v => decide (digit v.2 16 = k))

def agrees (k : ℕ) (q : CPoly) (f : Formula) :=
  let g := substitute model 39 q
  let h := Formula.mul (power z k) f
  q.all (fun v => decide (v.2 < 256^39)) && g.safe && h.safe &&
    decide (slice k g = h.poly)

theorem q_check : agrees 2 qRow qForm = true := by decide +kernel
theorem c_check : agrees 1 cRow cForm = true := by decide +kernel
theorem m_check : agrees 2 mRow mForm = true := by decide +kernel

end
end QS.ClockExclusion.Square
