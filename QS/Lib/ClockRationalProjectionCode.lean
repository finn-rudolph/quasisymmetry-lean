module

public import QS.Lib.ClockRationalProjectionScale

/-! Common two-ended numerator calculation. At y = 1/z the variables
1–6 stand for j, g, t, S, H, n^4. Slots 7–10 carry the actual sine
amplitudes, 11–19 the remaining profiles. Use the other end by
swapping g and t and negating j. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Cert RowLift

noncomputable section

def U := collect [v 2, prod [const 2,Packed.plus (v 2) (v 4),v 0],
  times (collect [prod [const 2,v 4,Packed.plus (v 5) (const 1)],v 2,v 3]) (sq (v 0)),
  prod [const 2,Packed.plus (v 3) (v 4),v 5,sq (v 0),v 0],
  prod [v 3,sq (v 5),sq (sq (v 0))]]

def V := collect [neg (v 2),prod [const (-2),v 4,v 0],
  times (Packed.plus (v 2) (neg (v 3))) (sq (v 0)),prod [const 2,v 4,v 5,sq (v 0),v 0],
  prod [v 3,sq (v 5),sq (sq (v 0))]]

def P₀ := collect [v 2,neg (v 4),times (Packed.plus (v 2) (neg (v 3))) (v 0),
    prod [Packed.plus (v 4) (neg (v 3)),v 5,sq (v 0)]]

def Z := Packed.plus (times (neg (collect [times (Packed.plus (v 2) (v 3)) (v 0),
    v 4,prod [v 4,v 5,sq (v 0)]])) U) (times V P₀)

def delta (p : Packed) := p.diff [(0,neg (v 0))] (List.range 20 |>.drop 1)

def advance (l : Piece) : Piece :=
  ⟨l.a,l.b-1,l.c+1,times (v 1) (Packed.plus
    (times U (Packed.plus (delta l.p) (times (const (-l.a)) l.p)))
    (prod [const l.b,delta U,l.p]))⟩

def colP : Piece := ⟨1,-1,1,times (v 1) P₀⟩
def colY : Piece := ⟨-1,-1,-1,Z⟩

def second := prod [v 10,sq (v 5),sq (sq (v 0))]
def first := prod [v 8,v 5,sq (v 0)]

def data (i : ℕ) : Piece :=
  if 5 ≤ i ∧ i < 12 then advance^[i-5] colP
  else if 12 ≤ i ∧ i < 19 then advance^[i-12] colY
  else match i with
  | 0 => ⟨-2,1,-2,const 1⟩
  | 1 => ⟨2,-1,2,const 1⟩
  | 2 => ⟨0,0,1,const 1⟩
  | 3 => ⟨0,0,-1,const 1⟩
  | 4 => ⟨0,-1,1,times (v 1) V⟩
  | 19 => ⟨-1,0,-1,times (v 1) (Packed.plus (v 7) (neg first))⟩
  | 20 => ⟨-1,0,-1,Packed.plus (v 7) first⟩
  | 21 => ⟨-2,0,-1,times (v 1) (Packed.plus (v 9) (neg second))⟩
  | 22 => ⟨-2,0,-1,Packed.plus (v 9) second⟩
  | 25 => ⟨0,0,0,v 11⟩
  | 26 => ⟨0,0,0,v 12⟩
  | 27 => ⟨0,0,0,v 13⟩
  | 28 => ⟨0,0,0,v 14⟩
  | 29 => ⟨0,0,0,v 15⟩
  | 30 => ⟨0,0,0,v 16⟩
  | 35 => ⟨0,0,-1,v 17⟩
  | 36 => ⟨0,0,-1,v 18⟩
  | 37 => ⟨0,0,0,v 19⟩
  | _ => Piece.num 0

def qBias : Piece := ⟨2,4,0,const 1⟩
def cBias : Piece := ⟨3,5,1,const 1⟩
def mBias : Piece := ⟨2,7,0,const 1⟩

def Q (k : ℕ) := pull k U (v 6) data qBias jet_Q2_0
def C := pull 4 U (v 6) data cBias jet_C_0
def M := pull 5 U (v 6) data mBias jet_M_0

end
end QS.ClockCurve.Rational.Projection
