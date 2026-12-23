module

public import QS.Lib.ClockZeroPlaceLoss

/-!
# Signed tests for 0 < m = ord k / ord t < 1/2

P in the formulas is the parameter m, B is the pole exponent of q,
and Q the scaled value of q. We test on the open interval down to t,
and after removing the weight-four obstruction down to Kt. In the
small-tilt chart the second test keeps the regular shift as X.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code

open PressurePlace PressurePlace.Face ClockPhase Formula Cert RowLift

noncomputable section

def poly (t : Formula) : List ℤ → Formula
  | [] => zeroF
  | a :: l => add (num a) (mul t (poly t l))

def H := add (sq (Formula.x 35)) (prod [num (-3),J,Formula.x 26])
def D := sum [mul (num (-4)) (Formula.x 25),mul (num 2) (Formula.x 27),neg (Formula.x 37)]
def osc := neg (prod [J,Formula.x 39,ni])

def translate (e : ℤ) (i : ℕ) :=
  if i = 4 then add X (prod [num e,J,n,sq (Formula.x 1)]) else Formula.x i
def moved (e : ℤ) (p : CPoly) := PressurePlace.Face.reduce (substitute (translate e) 45 p).poly
def moveOk (e : ℤ) (p : CPoly) := guards p && (substitute (translate e) 45 p).safe

def test (W : ℕ → Vec) (rs : List Vec) (a : Vec) (p : CPoly) (m : Model) (f : Formula) :=
  bound W rs a p && reads m (face W a p) f

def signedC := changed jet_C_0
def signedM := changed jet_M_0
def signedN := changed jet_N_0

namespace Fast

def band (d : ℤ) : List Vec := [(1,2,2),(0,1,1),(1,2,-2-d),(0,1,-1)]
def capQ := weights dt dt (0,-1,0) dt
def last (e : Vec) := weights e dt (-2,-1,0) dt
def low := weights 0 dt rt dt

def input (x b : Formula) : Model :=
  ⟨x,add x (neg P),Q,num 1,num 1,b⟩
def drop (x b : Formula) : Model := ⟨x,neg P,Q,num 1,num 1,b⟩
def top := input (num 1) B
def sub := drop (num 0) B
def bottom := drop X B

def q0 := prod [num (-8),P,Q,add B (num 1),sum [mul (num 2) P,B,num 2]]
def c0 := prod [num 24,J,P,Q,sum [mul (sq P) (poly B [-8,-8]),
  mul P (poly B [-2,-16,-6]),poly B [-6,1,4,1]]]
def q1 := prod [num (-4),Q,add P (num (-1)),poly B [3,2],sum [mul (num 2) P,B,num (-1)]]
def c1 := prod [num 12,J,Q,add P (num (-1)),sum [mul (sq P) (poly B [-24,-16]),
  mul P (poly B [78,10,-12]),poly B [-81,18,25,2]]]

def q2 := prod [num (-4),add P (num (-1)),add H (mul Q (poly P [-2,2]))]
def c2 := prod [num (-48),J,add P (num (-1)),
  add (mul H (add P (num 1))) (mul Q (poly P [19,-14,2]))]

def q3 := prod [num 2,P,add (prod [num 8,P,Q]) (num (-1))]
def c3 := prod [num (-12),J,P,add (poly P [1,5,-4]) (mul Q (poly P [8,-32,-24,32]))]

def q4 := sum [D,poly P [-2,4],mul Q (poly P [-8,40,-32])]
def c4 := prod [num (-6),J,add P (num (-1)),sum [mul (num (-3)) D,poly P [1,4,-8],
  mul Q (poly P [152,-216,0,64])]]
def m4 := prod [num 2,add P (num (-1)),sum [mul osc (poly P [-9,18]),
  mul D (poly P [80,-90]),poly P [-100,170,120,-192],mul Q (poly P [-3508,9728,-7456,-192,1536])]]
def n4 := prod [num 2,sum [mul osc (poly P [36,-36,-144,144]),
  mul D (poly P [-1340,2233,288,-1016]),poly P [2200,-8554,7708,-800,2080,-2304],
  mul Q (poly P [-71456,124856,-76408,84512,-72512,-7424,18432])]]

def lastB := poly P [-1,-2]
def last0 := drop X lastB
def last1 := input (num 1) lastB

structure Checks : Prop where
  m : valid jet_M_0 = true
  n : valid jet_N_0 = true
  mq : moveOk 1 q = true
  mc : moveOk 1 signedC = true
  qa : test middle (band 0) (0,3,1) q sub q0 = true
  qb : test middle (band 0) (0,3,1) q top q1 = true
  cb : test middle (band 0) (0,4,1) signedC top c1 = true
  qc : test capQ steep (0,2,0) q (input (num 1) (num (-1))) q2 = true
  cc : test capQ steep (0,3,0) signedC (input (num 1) (num (-1))) c2 = true
  qd : test low (band 2) (0,3,1) (moved 1 q) bottom q0 = true
  cd : test low (band 2) (0,4,1) (moved 1 signedC) bottom c0 = true
  qe : test middle (band 2) (0,3,1) (cut q) top q1 = true
  ce : test middle (band 2) (0,4,1) (cut signedC) top c1 = true
  qf : test (last 0) steep (-2,2,0) (moved 1 q) last0 q3 = true
  cf : test (last 0) steep (-2,3,0) (moved 1 signedC) last0 c3 = true
  qg : test (last dt) steep (-2,2,0) (cut q) last1 q4 = true
  cg : test (last dt) steep (-2,3,0) (cut signedC) last1 c4 = true
  mg : test (last dt) steep (0,4,0) (cut signedM) last1 m4 = true
  ng : test (last dt) steep (-2,5,0) (cut signedN) last1 n4 = true

end Fast
end

end QS.ClockCurve.Curve.ZeroPlace.Code
