module

public import QS.Lib.ClockCurveExclusionShiftEquation

/-! Regular Z=(p-jY)/K on the slow branch. Use Tilt's exact change
of variables and differentiate Ds=s²+n²+2jnZ. KQ and the combination
of C32,Q,DQ have weights one and three. Subtract their displayed
leading parts and check strict bounds on the remainders. -/

@[expose] public section

namespace QS.ClockCurve.PhaseSlow

open ActiveClock Packed Cert RowLift

noncomputable section

def baseQ := (Tilt.full jet_Q2_0).rewriteAll Tilt.rules
def baseR := (plus (plus (Tilt.full jet_C32_0) (neg (times Tilt.mult (Tilt.full jet_Q2_0))))
  (prod [const (-16),Tilt.J,Tilt.full jet_Q2_1])).rewriteAll Tilt.rules

def Z := v 52
def rate := plus (plus (sq Tilt.S) (sq (v 2))) (prod [const 2,Tilt.J,v 2,Z])
def coords := [(40,rate),(52,v 53),(53,v 54),(54,v 55),(55,v 56),(56,v 57)]
def step (p : Packed) := p.diff coords [2,39]
def replace := (List.range 5).map fun i => (41+i,step^[i] rate)

def H := plus (plus (times (const 3) (v 26)) (times Tilt.J (sq (v 35))))
  (prod [const (-2),v 2,Z])

def A := plus (plus (times (const 12) (sq Tilt.S))
  (prod [const (-72),Tilt.S,Tilt.P])) (times (const (-32)) (plus (sq Tilt.P) (v 47)))

def leadQ := prod [const 256,v 2,Tilt.S,H]
def leadR := times (const 64) (times Tilt.S (plus (prod [const (-672),v 2,sq Tilt.S,Z])
  (times A H)))

def reduce (p : Packed) := (p.substs replace).rewriteAll Tilt.clean

def remainderQ := reduce (plus (times (sq (v 0)) baseQ) (neg leadQ))
def remainderR := reduce (plus baseR (neg leadR))

def allowed := [0,2,3] ++ (List.range 22).map (19+·) ++ (List.range 12).map (46+·)
def wt (i : ℕ) : ℤ :=
  if i = 0 then -1 else if i = 40 then 1 else if 46 ≤ i ∧ i < 52 then (i:ℤ)-45 else 0
def degree (m : ℕ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i s => s + (digit m i : ℤ)*wt i)

def check (b : ℤ) (p q : Packed) :=
  suppOk (List.range 52) 52 (orAll p.terms) && q.ok &&
  suppOk allowed 58 (orAll q.terms) &&
  q.terms.all (fun e => decide (degree e.2 52 < b))

theorem Q_ok : check 1 baseQ remainderQ = true := by decide +kernel
theorem R_ok : check 3 baseR remainderR = true := by decide +kernel

end
end QS.ClockCurve.PhaseSlow
