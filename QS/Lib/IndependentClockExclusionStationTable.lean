module

public import QS.Lib.IndependentClockExclusionStation

/-! A table of four identities at the second specialization.
The environment has entries R, T, e = E−j b₁₁, B = j b₁₁, d = d₀,
q = c₃₀−c₁₂+j c₂₁, W, b₂₀, c₁₂, F = j c₂₁, in that order.
The common correction is the Q equation. -/

@[expose] public section

namespace QS.ClockExclusion.Station

open ActiveClock PressurePlace PressurePlace.Face Formula Edge RowLift Cert

noncomputable section

def R := x 0
def T := x 1
def e := x 2
def B := x 3
def d := x 4
def q₀ := x 5
def W := x 6
def g := power T 2

def model : ℕ → Formula
  | 2 => .c (-1)
  | 5 => add (.c 1) (mul (.c (-1)) R)
  | 6 | 7 => zeroF
  | 12 => T
  | 13 => prod [.c (-1),R,T]
  | 14 => prod [power R 2,T]
  | 15 => prod [.c (-1),power R 3,T]
  | 25 => x 7
  | 26 => mul (.c (-1)) B
  | 27 => sum [x 7,B,e]
  | 28 => sum [x 8,q₀,mul (.c (-1)) (x 9)]
  | 29 => mul (.c (-1)) (x 9)
  | 30 => x 8
  | 35 => W
  | 37 => sum [.c 2,mul (.c (-2)) (x 7),mul (.c 2) B,mul (.c 2) e,mul (.c (-1)) d]
  | _ => .c 1

def chi := sum [mul (.c 2) e,.c (-1),mul (.c 2) R,mul (.c (-2)) g,prod [.c 8,R,g]]
def dm := add R (.c (-1))
def qForm := mul (.c 3) chi
def cForm := prod [.c 6,T,add (mul (.c 9) chi)
  (mul dm (sum [mul (.c 9) R,mul (.c 2) g,.c (-4)]))]

def mCorr := prod [.c (-9),sum [mul (.c 3) B,mul (.c (-6)) e,prod [.c 24,R,g],
  mul (.c 6) R,mul (.c (-1)) d,mul (.c (-76)) g,.c (-3)]]

def mRem := sum [mul (.c (-12)) q₀,
  prod [power R 2,sum [mul (.c 192) (power g 2),mul (.c 123) g,.c 12]],
  prod [R,sum [mul (.c (-90)) (power g 2),mul (.c (-151)) g,.c (-16)]],
  mul (.c 14) (power g 2),mul (.c 44) g,.c 6]

def mForm := add (mul mCorr chi) (mul (.c 12) mRem)

def nCorr := prod [.c 12,sum [
  prod [.c 36,B,R],mul (.c 12) B,prod [.c 36,e,R],mul (.c (-42)) e,
  prod [.c 12,R,d],prod [.c 424,R,g],prod [.c (-52),R,W],mul (.c 56) R,
  mul (.c (-18)) d,mul (.c (-508)) g,mul (.c 60) W,.c 5]]

def nRem := prod [dm,sum [
  prod [power R 2,add (mul (.c 95) g) (.c (-4))],
  prod [R,sum [mul (.c 14) (power g 2),mul (.c (-109)) g,.c 6]],
  mul (.c (-6)) (power g 2),mul (.c 34) g,.c (-2)]]

def nForm := sum [mul nCorr chi,mul (.c (-144)) mRem,mul (.c 48) nRem]

def ok (w : ℤ) (p : CPoly) (z : Formula) :=
  p.all (fun a => valid w a.2) && check model 39 (change p) z

theorem q_check : ok 2 (Site.Fibre.face 2 jet_Q2_0) qForm = true := by decide +kernel
theorem c_check : ok 2 (Site.Fibre.face 3 jet_C_0) cForm = true := by decide +kernel
theorem m_check : ok 2 (Site.Fibre.face 2 jet_M_0) mForm = true := by decide +kernel
theorem n_check : ok 3 (Site.Fibre.face 4 jet_N_0) nForm = true := by decide +kernel

end
end QS.ClockExclusion.Station
