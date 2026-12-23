module

public import QS.Lib.ClockEndBalanceCone
public import QS.Lib.ClockEndBalanceBoundaryCode
public import QS.Lib.ClockEndBalanceEnvelope

/-!
# The leading system strictly between k and k²

The singular part of M is linear in the modes. Up to terms containing
the second mode, it factors as 6 (b − xa/n) times
n²Y − 2xpY − xY' − 4pY' + 2Y''. At the exceptional root the second
factor is little-o of Y.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Middle

open ActiveClock Form Slice.Lift Cap.Boundary RowLift Cert

noncomputable section

def weights : Cone.Weights := ⟨Envelope.high.wt,Envelope.mid.wt⟩

def P := Cap.Boundary.T
def src (i : ℕ) : Form :=
  if i < 12 then Cap.Boundary.src i else
  if i < 19 then raised (times speed Middle.P) (i-12) else
  if i = 19 then times Slice.Lift.J (arc 1 Cap.Boundary.A) else
  if i = 20 then arc 1 Cap.Boundary.A else
  if i = 21 then times Slice.Lift.J (arc 2 Cap.Boundary.B) else
  if i = 22 then arc 2 Cap.Boundary.B else if i < 25 then nilSlot else v i

def q := sum [times Cap.Boundary.A R,neg (times Cap.Boundary.A Cap.Boundary.S),neg Cap.Boundary.A,times (num 8) (sq Middle.P),
  prod [num (-8),Middle.P,R],prod [num 10,Middle.P,Cap.Boundary.S],prod [num 2,R,Cap.Boundary.S],
  times (num (-2)) (sq Cap.Boundary.S),num (-1)]

def col := sum [prod [num 3,Cap.Boundary.A,Middle.P],prod [num (-4),Cap.Boundary.A,R],prod [num 4,Cap.Boundary.A,Cap.Boundary.S],
  times (num 5) Cap.Boundary.A,times (num (-2)) Cap.Boundary.B,times (num (-32)) (sq Middle.P),
  prod [num 32,Middle.P,R],prod [num (-66),Middle.P,Cap.Boundary.S],prod [num (-8),R,Cap.Boundary.S],
  times (num 18) (sq Cap.Boundary.S),num 2]

def m := sum [sq Cap.Boundary.A,prod [num (-34),Cap.Boundary.A,Middle.P],prod [num 42,Cap.Boundary.A,R],
  prod [num (-48),Cap.Boundary.A,Cap.Boundary.S],times (num (-47)) Cap.Boundary.A,times (num 16) Cap.Boundary.B,
  times (num 624) (sq Middle.P),prod [num (-592),Middle.P,R],prod [num 768,Middle.P,Cap.Boundary.S],
  times (num 64) (sq R),prod [num 36,R,Cap.Boundary.S],times (num (-142)) (sq Cap.Boundary.S),num (-58)]

def rest := sum [prod [num (-2),v 4,v 5,v 12],neg (times (v 4) (v 13)),
  prod [num (-4),v 5,v 13],times (num 2) (v 14)]

def singular := sum [
  prod [num 6,sq (v 2),v 12,v 20],prod [num (-6),v 2,v 4,v 12,v 19],
  prod [num 6,rest,Form.plus (v 20) (neg (prod [v 3,v 4,v 19]))],
  prod [num 24,Form.plus (v 5) (neg (v 4)),v 21],
  prod [num 24,Form.plus (v 2) (prod [v 3,v 4,v 5]),v 22]]

def tail := addP jet_M_0 (negP singular.code)
def residual (z : ℤ) (f : Form) := prod [num z,sq (v 2),f]

theorem Q : Cone.check src weights 4 2 jet_Q2_0 1 elementary (residual (-2) q) = true := by
  decide +kernel

theorem C : Cone.check src weights 6 3 jet_C_0 1 elementary (residual 6 col) = true := by
  decide +kernel

theorem M : Cone.check src weights 6 2 tail 1 elementary (residual (-6) m) = true := by
  decide +kernel

end

end QS.ClockCurve.Curve.Middle
