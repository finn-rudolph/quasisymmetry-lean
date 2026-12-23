module

public import QS.Lib.ClockDivergentRow
public import QS.Lib.ClockDivergentEliminate
public import QS.Lib.ClockDiskInputWeightFour
public import QS.Lib.ActiveClockFieldPilot

/-!
# The common test for the three divergent integer jets

Use H = 1/k and project the actual slots of the two raw quartic rows
after removing the cubic harmonics. In the lower rows we keep the
P4 numbering, including the strengths at 31–34. In the scaled coordinates the final test is the
index-three coefficient of `U − iV − (1−r²)n(M−nC)` (see `last`). Each disk row carries its own
factor H^(2m−2).

Polynomial coordinates 0–5 are i, r, n, 1/n, t, b. Slots 6–17 are
the three positive-order coefficients of x, P, HY and H³ cos₂₂.
The order-three sine is free. Slots 25–39 hold the profiles.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Packed Cert RowLift PressurePlace IntegerJet Coeffs Eliminate

noncomputable section

def seed (a : Packed) (start : ℕ) : Coeffs
  | 0 => a
  | j+1 => v (start+j)

def tilt := seed (Packed.neg (times (v 0) (v 2))) 6
def speed := seed (times (times (v 0) (v 2)) (v 1)) 9
def spin := seed (v 4) 12
def cosine := seed (times (v 0) (times (sq (v 2)) (v 5))) 15
def sine : Coeffs := fun j => if j < 3 then times (Packed.neg (v 0)) (cosine j) else v 18

/-- Both series use the actual velocity P. For HY, commute D past the H. -/
def axial (isY : Bool) : ℕ → Coeffs
  | 0 => if isY then spin else Coeffs.add speed tilt
  | j+1 =>
    let q := axial isY j
    let a := Coeffs.deriv 1 speed q
    if isY then Coeffs.add a (Coeffs.mul speed q) else a

def slots (i : ℕ) : Coeffs :=
  if i < 2 then scalar (const 1) else
  if i < 4 then scalar (v i) else
  if i = 4 then tilt else
  if i < 12 then axial false (i-5) else
  if i < 19 then axial true (i-12) else
  if i = 21 then cosine else
  if i = 22 then sine else
  if i < 25 then Coeffs.zero else scalar (v i)

/-- The zeros at slots 31–34 displace four strengths to the last four slots. -/
def quartic (i : ℕ) : Coeffs :=
  if i < 31 then slots i else
  if i < 35 then Coeffs.zero else
  if i < 40 then slots i else
  if i < 42 then Coeffs.zero else
  if i = 42 then axial false 7 else
  if i = 43 then axial true 7 else slots (i-13)

def Q := Coeffs.row slots (DiskWeight.gapD 2) 39 jet_Q2_0
def C := Coeffs.row slots (DiskWeight.gapD 3) 39 jet_C32_0
def M := Coeffs.row slots (DiskWeight.gapD 3) 39 jet_Q3_0
def U := Coeffs.row quartic (DiskWeight.gapD 4) 48 Quartic.row42
def V := Coeffs.row quartic (DiskWeight.gapD 4) 48 Quartic.row

def sub (p q : Packed) := Packed.plus p (Packed.neg q)

/-- Riccati in degrees 1 through 3. The saturation term enters at 4. -/
def ric (j : ℕ) :=
  sub (sub (Coeffs.deriv 1 speed tilt (j+1)) (Coeffs.mul tilt tilt (j+1)))
    (times (times (const 2) (v 2)) (spin j))

def wave (j : ℕ) :=
  Packed.plus (Packed.plus (Coeffs.deriv 1 speed cosine j)
    (times (const 3) (Coeffs.mul speed cosine j)))
    (times (times (const 2) (v 2)) (sine j))

def leading := sub (U 3) (times (v 0) (V 3))

/-- The factor 2 in Q₃ − 2nC₃₂ is absorbed by the row scales 12 and 24. -/
def last := sub leading (times (times (sub (const 1) (sq (v 1))) (v 2))
    (sub (M 3) (times (v 2) (C 3))))

def iOverN := times (v 0) (v 3)

/-- Eliminate the speed and spin only at order one. At the third
Riccati order we solve for the second spin correction in *all* cases.
Thus both x₃ and P₂ remain free even when 3r = 2. -/
def steps : List Step :=
  [⟨25,4,sq (v 3),Q 0⟩,
   ⟨6,3,iOverN,ric 0⟩,
   ⟨15,2,iOverN,wave 1⟩,
   ⟨16,1,iOverN,wave 2⟩,
   ⟨9,3,iOverN,Q 1⟩,
   ⟨7,1,iOverN,ric 1⟩,
   ⟨12,3,sq (v 3),C 2⟩,
   ⟨28,3,sq (v 3),M 2⟩,
   ⟨13,1,v 3,ric 2⟩]

structure Case where
  r : ℤ
  rd : ℤ
  t2 : ℤ
  td : ℤ
  matched : Bool
  num : ℤ
  den : ℤ

def third : Case := ⟨3,4,-11,8,false,93,320⟩
def second : Case := ⟨2,3,-1,6,true,31,162⟩
def seven : Case := ⟨7,16,1,32,false,10395,16384⟩

namespace Case

variable (z : Case)

def before : List Pass :=
  [⟨⟨z.rd,[1],const z.r⟩,10⟩,
   ⟨if z.matched then ⟨18,[5],times (const 5) (v 4)⟩ else ⟨1,[5],zeroP⟩,3⟩]

def after : List Pass :=
  [⟨⟨z.td,[4,4],const z.t2⟩,6⟩, ⟨⟨1,[0,0],const (-1)⟩,12⟩, ⟨⟨1,[2,3],const 1⟩,10⟩]

def rules := derive z.after z.before steps ++ z.after

def goal := sub (times (const z.den) last)
    (times (times (const (120*z.num)) (v 4)) (sq (v 2)))

def test := Packed.check (Eliminate.reduce z.rules z.goal) (raw [])

end Case

end

end QS.ClockCurve.Curve.Divergent
