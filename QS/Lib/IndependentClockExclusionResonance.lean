module

public import QS.Lib.IndependentClockExclusionSquareRead
public import QS.Lib.IndependentClockExclusionLogTwo

/-! Rate two with g = −1, d₀−3B = 26/3. Divide the spin jets by
the limiting spin T and divide C by T, using T² = −1 on each
monomial. Scale slots 27, 28 and 37 by six and each whole row by
6³, to keep every coefficient integral. The test variable has index
16. X, Y, V are tilt, speed and T times the absolute spin variation.
L is a third of the next log derivative of V. For the top two levels
the next speed derivative is 2L, by the kernel condition. -/

@[expose] public section

namespace QS.ClockExclusion.Resonance

open ActiveClock Cert RowLift PressurePlace PressurePlace.Face Formula Edge

noncomputable section

def spins (m : ℕ) := digit m 12 + digit m 13 + digit m 14 + digit m 15
def scaled (m : ℕ) := digit m 27 + digit m 28 + digit m 37

def adjust (p : CPoly) : CPoly :=
  p.map fun e => (e.1*(-1)^(spins e.2/2)*6^(3-scaled e.2),e.2)

def shape (p : CPoly) (odd : ℕ) :=
  p.all fun e => decide (scaled e.2 ≤ 3 ∧ spins e.2 % 2 = odd)

def X := x 0
def Y := x 1
def V := x 2
def B := x 3
def L := x 4
def z := x 16

def vary (v : Formula) := prod [z,v]
def minus (v : Formula) := prod [.c (-1),v]
def oddJet (a : ℤ) :=
  sum [.c (-1),vary (sum [Y,minus X,minus V,prod [.c a,L]])]

def model : ℕ → Formula
  | 4 => sum [.c 1,vary X]
  | 5 => vary Y
  | 6 => vary (sum [prod [.c 2,Y],prod [.c 2,L]])
  | 7 => vary (sum [prod [.c 4,Y],prod [.c 8,L]])
  | 12 => sum [.c 1,vary (minus V)]
  | 13 => oddJet (-3)
  | 14 => sum [.c 1,vary (sum [minus V,prod [.c (-4),L]])]
  | 15 => oddJet (-7)
  | 27 => sum [.c 15,prod [.c 6,x 7],prod [.c 6,B]]
  | 28 => sum [.c 51,prod [.c 6,x 8],prod [.c (-6),x 9]]
  | 37 => sum [.c (-10),prod [.c (-12),x 7],prod [.c (-6),B]]
  | i => Station.model i

def linear (xx yy vv ll : ℤ) :=
  sum [prod [.c xx,X],prod [.c yy,Y],prod [.c vv,V],prod [.c ll,L]]

def qForm := linear (-1440) 1296 (-864) (-5184)
def cForm := linear (-33696) 42768 (-28512) (-143856)
def mForm := linear 383616 (-466560) 311040 1702944
def nForm := sum [linear 1815552 (-1845504) 1230336 6728832,prod [.c (-192),B,qForm]]

def nRow := Station.change (Site.Fibre.face 4 jet_N_0)

def agrees (o : ℕ) (p : CPoly) (f : Formula) :=
  let q := adjust p
  let g := substitute model 39 q
  let h := Formula.mul z f
  shape p o && q.all (fun v => decide (v.2 < 256^39)) && g.safe && h.safe &&
    decide (Square.slice 1 g = h.poly)

theorem q_check : agrees 0 Square.qRow qForm = true := by decide +kernel
theorem c_check : agrees 1 Square.cRow cForm = true := by decide +kernel
theorem m_check : agrees 0 Square.mRow mForm = true := by decide +kernel
theorem n_check : agrees 0 nRow nForm = true := by decide +kernel

end
end QS.ClockExclusion.Resonance
