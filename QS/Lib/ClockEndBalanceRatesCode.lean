module

public import QS.Lib.ClockEndBalanceCone
public import QS.Lib.ClockEndBalanceBoundaryCode
public import QS.Lib.ClockEndBalanceEnvelope

/-!
# Normalizations at and below the k scale

R is the positive clock index, S is the tilt sign. The spin scales
are 1, k and Y respectively. On the third chart P is the index of Y
and both k/Y and Y tend to infinity. The cosine residues A and B are measured in units of `i n`
and `i n²`, respectively. The third harmonics are only retained on the
bounded chart.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

open ActiveClock Form Slice.Lift Cap.Boundary RowLift Cert

noncomputable section

inductive Chart where
  | bounded
  | fast
  | inner

def L := v 45
def U := v 46
def V := v 47

def Chart.spin (d : Chart) (j : ℕ) : Form :=
  match d with
  | .bounded => if j = 0 then Cap.Boundary.T else nilSlot
  | .fast => times (raised freq j) Cap.Boundary.T
  | .inner => raised (times speed Rates.L) j

def Chart.src (d : Chart) (i : ℕ) : Form :=
  if i < 12 then Cap.Boundary.src i else
  if i < 19 then d.spin (i-12) else
  if i = 19 then times Slice.Lift.J (arc 1 Cap.Boundary.A) else
  if i = 20 then arc 1 Cap.Boundary.A else
  if i = 21 then times Slice.Lift.J (arc 2 Cap.Boundary.B) else
  if i = 22 then arc 2 Cap.Boundary.B else
  if i = 23 then times Slice.Lift.J (arc 3 Rates.U) else
  if i = 24 then times Slice.Lift.J (arc 3 Rates.V) else v i

def u₀ := sum [prod [num 6,v 27],prod [num 6,R,Cap.Boundary.S],prod [num 6,Slice.Lift.J,Cap.Boundary.S,v 26],
  num (-3),prod [num 2,Cap.Boundary.A,sum [R,neg Cap.Boundary.S,num (-1)]]]

def u₁ := Form.plus u₀ (prod [num 6,sq Cap.Boundary.T,Form.plus (prod [num 4,R,Cap.Boundary.S]) (num (-1))])

def head (f : Form) := times (sq Slice.Lift.n) (Form.plus (times (num 6) (v 25)) (neg f))

def sign : Packed.Rule := ⟨1,[41,41],Packed.const 1⟩
def prof (f : Form) : Packed.Rule := ⟨6,[25],asPacked f⟩
def standard := [sign,sign,sign,sign] ++ elementary
def reduce (f : Form) := [prof f,prof f] ++ standard

def c₀ := sum [prod [num 3,Cap.Boundary.A,Rates.L],prod [num 2,Cap.Boundary.A,R],prod [num (-2),Cap.Boundary.A,Cap.Boundary.S],neg Cap.Boundary.A,
  times (num (-2)) Cap.Boundary.B,sq Rates.L,prod [num (-2),Rates.L,R],times Rates.L Cap.Boundary.S,
  times (num (-8)) (sq R),prod [num 12,R,Cap.Boundary.S],num (-4)]

def c₁ := sum [prod [num 5,Cap.Boundary.A,R,Cap.Boundary.T],prod [num (-2),Cap.Boundary.A,Cap.Boundary.S,Cap.Boundary.T],
  neg (times Cap.Boundary.A Cap.Boundary.T),times (num (-2)) Cap.Boundary.B,
  prod [num (-9),sq R,Cap.Boundary.T],prod [num (-2),R,Cap.Boundary.S,cube Cap.Boundary.T],
  prod [num 13,R,Cap.Boundary.S,Cap.Boundary.T],times (num 2) (cube Cap.Boundary.T),
  times (num (-4)) Cap.Boundary.T]

def m₀ (p t : Form) :=
  times (Form.plus Cap.Boundary.S (num (-1))) (Form.plus (prod [Cap.Boundary.A,t,sum [times (num 2) (sq p),
    prod [num (-4),p,R],times (num (-5)) p,times (num (-2)) R,num (-3)]])
    (prod [num 4,Cap.Boundary.B,R]))

def c_eq (f : Form) := prod [num 36,sq Slice.Lift.n,f]
def m_eq (f : Form) := prod [num 6,cube Slice.Lift.n,f]

def weights : Cone.Weights := ⟨Envelope.low.wt,Envelope.mid.wt⟩

open Envelope in
theorem Q₀ : Cap.check Chart.bounded.src low.wt 2 jet_Q2_0 1 standard (head u₀) = true := by
  decide +kernel

open Envelope in
theorem Q₁ : Cap.check Chart.fast.src mid.wt 2 jet_Q2_0 1 standard (head u₁) = true := by
  decide +kernel

theorem Q₂ : Cone.check Chart.inner.src weights 2 2 jet_Q2_0 1 standard (head u₀) = true := by
  decide +kernel

open Envelope in
theorem C₁ : Cap.check Chart.fast.src mid.wt 3 jet_C_0 6 (reduce u₁) (c_eq c₁) = true := by
  decide +kernel

theorem C₂ : Cone.check Chart.inner.src weights 2 3 jet_C_0 6 (reduce u₀) (c_eq c₀) = true := by
  decide +kernel

end

end QS.ClockCurve.Curve.Rates
