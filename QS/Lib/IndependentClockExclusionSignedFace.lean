module

public import QS.Lib.IndependentClockExclusionSigned
public import QS.Lib.IndependentClockExclusionTriangle
public import QS.Lib.IndependentClockExclusionBoundedFace

/-! On the signed chart, check the leading square, the intermediate
component test and the Q equation at the boundary. All factors use
the 3Q normalization. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert

noncomputable section

def down : Vertex := ⟨0,1,-1⟩
def limitB := add (.c 2) (mul (.c (-1)) alpha)
def plusOne := add alpha (.c 1)

def steepHotQ := prod [.c (-20),alpha,p2,add y2 (mul (power plusOne 2) p2)]
theorem steep_hot : test point steep 4 4 alpha alpha true jet_Q2_0 steepHotQ = true := by
  decide +kernel

def signedQ := changeSign jet_Q2_0
def signedC := changeSign jet_C_0

theorem Q_ok : changeOk jet_Q2_0 = true := by decide +kernel
theorem C_ok : changeOk jet_C_0 = true := by decide +kernel

def betweenTest (hot : Bool) (f : Formula) :=
  allThree point down steep 4 2 4 signedQ &&
  check (model alpha beta hot) 44 (faceThree point down steep 4 2 4 signedQ) f

def middleHot :=
  prod [.c 4,plusOne,add (mul (.c 3) alpha) (mul (.c 2) beta),
    sum [beta,mul (.c (-1)) alpha,.c (-2)],power (x 5) 3,x 12]

def middleCold :=
  prod [.c 8,add alpha beta,sum [mul (.c 2) alpha,beta,.c (-2)],power (x 5) 3,x 12]

theorem between_cold : betweenTest false middleCold = true := by decide +kernel
theorem between_hot : betweenTest true middleHot = true := by decide +kernel

def limitColdQ := prod [.c 2,alpha,p2,add (prod [.c 8,x 5,x 12]) k2]

/-- The sign inserted at 19 shifts 25,27,37 to 26,28,38. -/
def signedD := sum [.c 2,mul (.c (-4)) (x 26),mul (.c 2) (x 28),mul (.c (-1)) (x 38)]
def signedG := prod [.c 2,plusOne,x 5,x 12]

def limitHotQ :=
  prod [alpha,p2,sum [prod [alpha,k2,add signedD (.c (-4))],mul (.c (-4)) k2,
    prod [.c (-4),add alpha (.c 4),signedG]]]

theorem edge_cold_q : test point down 4 2 alpha limitB false signedQ limitColdQ = true := by
  decide +kernel

theorem edge_hot_q : test point down 4 2 alpha limitB true signedQ limitHotQ = true := by
  decide +kernel

end
end QS.ClockExclusion.Edge
