module

public import QS.Lib.ClockPhaseChecks
public import QS.Lib.ParticularPlaceCZeroValue
public import QS.Lib.ClockCurveExclusionFourth

/-! Integer tests on the input rows. The kernel checks the identities separately from the order and
evaluation lemmas. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open PressurePlace PressurePlace.Face Cert RowLift

noncomputable section

abbrev Vec := ℤ × ℤ × ℤ

def dot (a b : Vec) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def total (W : ℕ → Vec) (m : ℕ) : Vec :=
  (deg (fun i => (W i).1) m,deg (fun i => (W i).2.1) m,deg (fun i => (W i).2.2) m)

def bound (W : ℕ → Vec) (rs : List Vec) (a : Vec) (p : CPoly) : Bool :=
  p.all fun e => rs.all fun r => decide (0 ≤ dot (a-total W e.2) r)

def face (W : ℕ → Vec) (a : Vec) (p : CPoly) : CPoly :=
  p.filter fun e => decide (total W e.2 = a)

def weights (X P Q D : Vec) (i : ℕ) : Vec :=
  if i = 0 then (-1,0,0) else if i = 1 then (1,0,0) else
  if i = 4 then X else if i < 5 then 0 else
  if i < 12 then P + (i-5) • D else if i < 19 then Q + (i-12) • D else 0

namespace Code

open Formula

def num := Formula.c
def sum (xs : List Formula) := xs.foldr Formula.add zeroF
def prod (xs : List Formula) := xs.foldr Formula.mul (num 1)
def neg (a : Formula) := mul (num (-1)) a
def sq (a : Formula) := power a 2
def cube (a : Formula) := power a 3

def n := Formula.x 2
def ni := Formula.x 3
def X := Formula.x 4
def P := Formula.x 5
def Q := Formula.x 6
def μ := Formula.x 7
def A := Formula.x 8
def B := Formula.x 9
def J := Formula.x 19

structure Model where
  x : Formula
  p : Formula
  q : Formula
  mu : Formula
  a : Formula
  b : Formula

def src (m : Model) (i : ℕ) :=
  if i < 2 then num 1 else if i = 4 then m.x else if i < 5 then Formula.x i else
  if i < 12 then jetF m.mu m.a m.p (i-5) else
  if i < 19 then jetF m.mu m.b m.q (i-12) else Formula.x i

def model : Model := ⟨X,P,Q,μ,A,B⟩

def Plug (m : Model) (p : CPoly) := substitute (src m) 45 p

def guards (p : CPoly) : Bool := p.all fun e => decide (e.2 < 256^45)

/-- The j=0 factor of the rising jet produces literal zero coefficients.
Merge drops cancelling pairs but can keep an isolated zero. -/
def compact (p : CPoly) := (PressurePlace.Face.reduce p).filter fun e => decide (e.1 ≠ 0)

def reads (m : Model) (p : CPoly) (f : Formula) : Bool :=
  guards p && (Plug m p).safe && f.safe &&
    decide (compact (Plug m p).poly = compact f.poly)

def raw (p : CPoly) (f : Formula) : Bool :=
  p.all (fun e => decide (e.2 < 256^19)) && reads model p f

def axis : List Vec := [(1,0,0),(0,1,0),(0,0,1)]
def steep : List Vec := [(1,2,0),(0,1,0),(0,0,1)]
def between : List Vec := [(1,2,2),(0,1,1),(0,1,2)]
def kt : Vec := (2,0,0)
def dt : Vec := (0,1,0)
def rt : Vec := (0,0,1)

def high := weights dt dt (-2,2,0) dt
def middle := weights dt dt rt dt
def tied := weights dt dt dt dt
def weak := weights kt kt kt kt

def spinQ (q : Formula) :=
  prod [num (-4),sq Q,sum [prod [num (-2),μ,B],prod [num 3,n,q],mul P X,
    prod [num 4,P,B],mul X B,mul (num (-4)) (sq B)]]

def spinC :=
  prod [num (-12),cube Q,sum [prod [num (-8),μ,B],prod [num 22,n,Q],prod [num 4,P,X],
    prod [num 16,P,B],mul (num 5) (sq X),prod [num 17,X,B],mul (num (-16)) (sq B)]]

def normQ (r q : Formula) :=
  let R (a : Formula) := prod [a,sum [mul (num (-4)) a,mul (num (-2)) μ,
    mul (num 4) P,X]]
  prod [num (-4),sum [mul (sq P) (R A),mul (sq Q) (R B),
    prod [r,P,Q,add B (neg A)],mul (add (sq P) (sq Q))
      (sum [mul (num (-2)) (sq r),prod [num 3,r,q],mul P X])]]

def direct (W : ℕ → Vec) (rs : List Vec) (a : Vec) (p : CPoly) (f : Formula) :=
  bound W rs a p && raw (face W a p) f

structure Initial : Prop where
  highQ : direct high steep (-4,6,0) jet_Q2_0 (spinQ Q) = true
  highC : direct high steep (-6,8,0) jet_C_0 spinC = true
  midQ : direct middle between (0,2,2) jet_Q2_0 (spinQ zeroF) = true
  tiedQ : direct tied steep (0,4,0) jet_Q2_0 (normQ zeroF zeroF) = true
  weakQ : direct weak axis (8,0,0) jet_Q2_0 (normQ n Q) = true
  weakC : bound weak axis (10,0,0) jet_C_0 = true
  weakM : bound weak axis (14,0,0) jet_M_0 = true
  cLen : (face weak (10,0,0) jet_C_0).all (fun e => decide (e.2 < 256^19)) = true
  mLen : (face weak (14,0,0) jet_M_0).all (fun e => decide (e.2 < 256^19)) = true
  cTop : face weak (10,0,0) jet_C_0 = top (weight (-1) 2 2) flat 10 0 rowC
  mTop : face weak (14,0,0) jet_M_0 = top (weight (-1) 2 2) flat 14 0 Rows.rowM

end Code

end

end QS.ClockCurve.Curve.ZeroPlace
