module

public import QS.Lib.ActiveClockFieldRewrite
public import QS.Lib.ActiveClockFieldReduced
public import QS.Lib.ClockCurveExclusionExact

/-! At the shifted tilt, subtract multiples of Q and DQ from C₃₂.
The replacements differentiate the identities for x, p and 2Y in
the new coordinates. The multiplier of 64 clears the factors of 2. -/

@[expose] public section

namespace QS.ClockCurve.Tilt

open ActiveClock Packed Cert RowLift

noncomputable section

def S := v 40
def J := v 39
def P := v 46
def W := times (v 2) (sq (v 1))
def x₀ := plus S (times J W)
def p₀ := plus P x₀
def y₀ := plus (times (const 2) (plus W (neg (times J (plus S P)))))
  (times (times (sq (v 0)) (v 3)) (plus (plus (v 41) (neg (sq S))) (neg (sq (v 2)))))

def coords : List (ℕ × Packed) :=
  [(0,times (v 0) P),(1,neg (times (v 1) P)),
   (40,v 41),(41,v 42),(42,v 43),(43,v 44),(44,v 45),
   (46,v 47),(47,v 48),(48,v 49),(49,v 50),(50,v 51)]

def advance (p : Packed) := p.diff coords [2,3,39]

def rx : Rule := ⟨1,[4],x₀⟩
def rp (i : ℕ) : Rule := ⟨1,[5+i],advance^[i] p₀⟩
def ry (i : ℕ) : Rule := ⟨2,[12+i],advance^[i] y₀⟩
def rj : Rule := ⟨1,[39,39],const (-1)⟩
def rk : Rule := ⟨1,[0,1],const 1⟩
def rn : Rule := ⟨1,[2,3],const 1⟩


def mult := plus (plus (prod [const (-22),J,S]) (prod [const 6,v 3,v 27]))
  (plus (times (const 6) (v 35)) (plus (prod [const 3,v 3,v 37])
    (prod [const (-11),sq (v 0),v 3,sq S])))

def Qlead := prod [const 2,J,W,plus (v 19) (neg (prod [const 2,sq S,S]))]
def Rlead := times J (plus
  (plus (prod [const 56,sq (sq S),P]) (prod [const (-228),sq S,S,v 41]))
  (plus (prod [const (-28),S,P,v 19]) (prod [const 22,v 2,S,v 20])))

def full (p : CPoly) := times (const 64) (raw p)

def wt (i : ℕ) : ℤ :=
  if i = 19 ∨ i = 20 then 3 else if 40 ≤ i ∧ i < 46 then 1 else 0

def deg (m : ℕ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i s => s + (digit m i : ℤ)*wt i)

def cost (m : ℕ) := (digit m 1 : ℤ) - digit m 0

def safe (r : ℤ) (m : ℕ) : Bool :=
  let a := cost m
  let b := a + 2 * deg m 46
  decide (a ≤ r ∧ b ≤ 8 ∧ (a < r ∨ b < 8))

def bounded (r : ℤ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ b => safe r a.2 && b) p

def allowed := [0,1,2,3,19,20] ++ (List.range 27).map (25+·)

def test (r : ℤ) (p : Packed) : Bool :=
  p.ok && suppOk allowed 52 (orAll p.terms) && bounded r p.terms


def clean := [rk,rk,rk,rk,rk,rk,rk,rk,rk,rk,rn,rn,rn,rn,rn,rj,rj,rj,rj,rj]
def rules := [rx,rx,rx,rx,
  rp 0,rp 0,rp 0,rp 0,rp 1,rp 1,rp 1,rp 2,rp 2,rp 3,rp 4,rk,rk,rj,
  ry 0,ry 0,ry 0,ry 0,ry 1,ry 1,ry 2,ry 2,ry 3,ry 4] ++ clean

def newQ := plus (full jet_Q2_0) (neg (times (const 64) Qlead))
def newR := plus (plus (full jet_C32_0) (neg (times mult (full jet_Q2_0))))
  (plus (prod [const (-16),J,full jet_Q2_1])
    (times (const 64) (plus (times (const 12) (v 22)) (neg Rlead))))

end

end QS.ClockCurve.Tilt
