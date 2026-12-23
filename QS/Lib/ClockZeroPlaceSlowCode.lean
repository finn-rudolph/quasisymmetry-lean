module

public import QS.Lib.ClockZeroPlaceCombination
public import QS.Lib.ClockPhaseSlowEval

/-!
# Checked slow equations at ordinary places

Replace the raw jets using S = x - jn/K and Z = (p-jY)/K. Each jet
is computed by the same arclength derivative, using the exact shift
equation. The third comparison uses one explicit combination of Q₃,
Q₂ and its first two derivatives. This removes the order-four terms
in 1/k after the real obstruction has vanished.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Slow

open PressurePlace PressurePlace.Face Cert RowLift ActiveClock

noncomputable section

namespace Input

open Packed

def coords := [(0,times (v 0) Tilt.P),(1,Packed.neg (times (v 1) Tilt.P)),
  (40,PhaseSlow.rate),(46,v 47),(47,v 48),(48,v 49),(49,v 50),(50,v 51),
  (52,v 53),(53,v 54),(54,v 55),(55,v 56),(56,v 57)]

def step (p : Packed) := p.diff coords [2,3,39]
def spin := times Tilt.J (Packed.plus (times (Packed.sq (v 0)) PhaseSlow.Z) (Packed.neg Tilt.p₀))

def subs := [(4,Tilt.x₀)] ++ ((List.range 6).map fun i => (5+i,step^[i] Tilt.p₀)) ++
  ((List.range 6).map fun i => (12+i,step^[i] spin))

def Q₂ := Packed.raw jet_Q2_0
def R := Packed.plus (Packed.plus (Packed.raw jet_C32_0) (Packed.neg (times Tilt.mult Q₂)))
  (Packed.prod [const (-16),Tilt.J,Packed.raw jet_Q2_1])

def coef := Packed.plus (times (const 40) (Packed.sq (v 2))) (Packed.plus (Packed.prod [const 48,v 2,PhaseSlow.Z,Tilt.J])
  (times (const 12) (Packed.sq Tilt.S)))

def E := Packed.plus (Packed.raw jet_Q3_0) (times (Packed.sq (v 1)) (Packed.plus (times (const 20) (Packed.raw jet_Q2_2))
  (Packed.plus (Packed.prod [const (-56),Tilt.S,Packed.raw jet_Q2_1]) (Packed.neg (times coef Q₂)))))

def positions := [0,1,2,3,39,40] ++ (List.range 20).map (19+·) ++ (List.range 12).map (46+·)

def encode (i : ℕ) := Formula.x (
  if i < 19 then i else if i < 25 then i+20 else if i < 39 then i else
  if i = 39 then 19 else if i = 40 then 4 else if i < 52 then i-41 else i-40)

def shifted (p : Packed) := p.substs subs
def move (p : Packed) := substitute encode 58 (shifted p).terms
def row (p : Packed) := PressurePlace.Face.reduce (move p).poly

def valid (p : Packed) :=
  (shifted p).ok && suppOk positions 58 (orAll (shifted p).terms) &&
  (shifted p).terms.all (fun e => decide (e.2 < 256^58)) && (move p).safe

end Input

open Formula

def first := Input.row Input.Q₂
def second := Input.row Input.R
def third := Input.row Input.E

def rangeS : List Vec := [(1,0,0),(1,2,0),(0,0,1)]
def pole : List Vec := [(1,0,0),(1,2,0),(1,2,4)]
def small : List Vec := [(1,0,0),(1,2,0),(1,2,-2)]
def cap := weights dt dt (0,2,0) dt
def reg := weights dt dt 0 dt
def endW := weights dt dt (0,-1,0) dt

def start : Model := ⟨X,P,num 1,μ,μ,B⟩
def openQ := prod [num (-8),sq n,add X (mul (num (-3)) B)]
def edge : Model := ⟨X,P,Q,μ,μ,mul (num 2) μ⟩
def edgeQ := prod [num (-8),sq n,Q,add X (mul (num (-6)) μ)]

def lowR : Model := ⟨num 3,P,num 1,num 3,num 3,num 1⟩
def highR : Model := ⟨num 6,P,prod [num 15,J,ni],num 1,num 1,num 2⟩

def normal (b : Formula) : Model := ⟨num 1,neg P,Q,num 1,num 1,b⟩
def obstruction := sum [mul (num 3) (Formula.x 26),mul J (sq (Formula.x 35)),prod [num (-2),n,Q]]
def q0 := prod [num 4,n,obstruction]
def r0 := mul (num 4) (add (mul (poly P [3,26,-8]) obstruction) (prod [num (-168),n,Q]))

def L := sum [osc,mul (num 2) D,mul (num 16) Q,num 3]
def q1 := prod [num (-2),sq n,L]
def r1 := prod [num 2,n,sum [mul (poly P [0,-22,8]) L,
  mul (num 12) D,mul (num (-144)) Q,num (-3)]]
def e1 := prod [num 4,J,n,sum [mul (poly P [0,-33,-56,68]) L,
  mul (num 21) osc,mul (num 48) D,mul (num 168) Q,num 60]]

structure Checks : Prop where
  q : Input.valid Input.Q₂ = true
  r : Input.valid Input.R = true
  e : Input.valid Input.E = true
  qa : test middle pole (2,1,1) first start openQ = true
  qb : test cap rangeS (2,3,0) first edge edgeQ = true
  ra : test middle pole (0,3,1) second lowR (mul (num (-19872)) n) = true
  rb : test cap rangeS (0,5,0) second highR (mul (num (-375840)) J) = true
  qc : test reg rangeS (2,1,0) first (normal (num 0)) q0 = true
  rc : test reg rangeS (0,3,0) second (normal (num 0)) r0 = true
  qd : test middle small (2,1,1) (cut first) start openQ = true
  qe : test endW rangeS (2,0,0) (cut first) (normal (num (-1))) q1 = true
  re : test endW rangeS (0,2,0) (cut second) (normal (num (-1))) r1 = true
  ee : test endW rangeS (2,3,0) (cut third) (normal (num (-1))) e1 = true

end

end QS.ClockCurve.Curve.ZeroPlace.Code.Slow
