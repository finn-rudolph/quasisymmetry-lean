module

public import QS.Lib.IndependentClockExclusionSignedFace
public import QS.Lib.IndependentClockExclusionTrim

/-! The signed N face. Before changing variables discard only the
terms strictly below the vertex 7 and no higher than 5 at infinity.
After substitution it is affine in P q/k² with q=p-jY and has a
single oscillator contribution. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert

noncomputable section

def keepN (m : ℕ) := decide (7 ≤ deg point.w m ∨ 6 ≤ deg steep.w m)
def frontN := splitBy keepN jet_N_0
def tailN := rest keepN jet_N_0

theorem tail_n : good point.w steep.w 6 5 tailN = true := by decide +kernel
theorem sign_n : changeOk frontN = true := by decide +kernel

def topZ := sum [mul (.c (-142912)) (power alpha 6),mul (.c (-249712)) (power alpha 5),
  mul (.c (-152816)) (power alpha 4),mul (.c (-169024)) (power alpha 3),
  mul (.c (-145024)) (power alpha 2),mul (.c 14848) alpha,.c 36864]
def topD := sum [mul (.c (-2680)) (power alpha 5),mul (.c (-4466)) (power alpha 4),
  mul (.c 576) (power alpha 3),mul (.c 2032) (power alpha 2)]
def topB := sum [mul (.c 9760) (power alpha 5),mul (.c 26040) (power alpha 4),
  mul (.c 14264) (power alpha 3),mul (.c (-2464)) (power alpha 2),mul (.c 4160) alpha,.c 4608]
def topWave := prod [.c (-72),x 19,power alpha 2,add alpha (.c (-2)),plusOne,
  add alpha (.c 2),x 3,x 20]
def topN := mul (power (x 5) 5) (add (prod [topZ,x 5,x 12])
  (mul k2 (sum [mul topD signedD,topB,topWave])))

theorem front_n : test point down 7 5 alpha limitB true (changeSign frontN) topN = true := by
  decide +kernel

end
end QS.ClockExclusion.Edge
