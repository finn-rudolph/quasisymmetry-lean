module

public import QS.Lib.ClockEndBalanceStationaryCode
public import QS.Lib.ClockDiskInputScale
public import QS.Data.ClockDiskInputRow42

/-!
# A shared leading comparison at the third and first matches

In the 48-slot convention, adjoin the two seventh derivatives to the P4 derivation. To 120 C₄₂
add the operators below on 3 Q₂ and 24 C. The multipliers have weight ≥ 3 and ≥ 2,
respectively. The operator on M has weight two. We can choose its multiple freely at the last
step, as M has weight at most two on both charts here.

The first line of each Q coefficient carries k⁴. The second, with
one spin jet, carries k². The C coefficients all carry k². We form
these expressions directly and differentiate the last known jets in
Lean. The checks use the entire row and test all term weights *after*
the differential subtractions.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.LeadingMatch

open ActiveClock Cert RowLift Slice.Lift

noncomputable section

/-- Slot 11 advances to 42 and slot 18 to 43. -/
def extendedRates :=
  rates.flatMap fun r =>
    if r.1 = 10 then [r,(11, (Packed.v 42).terms)] else
    if r.1 = 17 then [r,(18, (Packed.v 43).terms)] else [r]

def advance (q : CPoly) :=
  (Packed.raw q).diff (extendedRates.map fun r => (r.1,Packed.raw r.2)) consts

namespace Operator

open Form

def h := v 3
def x := v 4
def p := v 5
def d := v 6
def e := v 7
def y := v 12
def dy := v 13
def yy := v 14
def yyy := v 15
def w := Form.plus (times (num 2) (sq p)) d

def both (a b : Form) := Form.plus (times (sq (sq (v 0))) a) (times (sq (v 0)) b)

def q₀ := both
  (sum [prod [num 80,cube Slice.Lift.n],prod [num 150,Slice.Lift.n,sq x],prod [num (-20),Slice.Lift.n,x,p],
    prod [num (-10),Slice.Lift.n,w],prod [num (-10),cube h,sq (sq x),w],
    prod [num 70,h,sq (sq x)],prod [num (-20),h,cube x,p],prod [num (-20),h,sq x,w]])
  (sum [prod [num (-308),sq Slice.Lift.n,y],prod [num (-344),sq x,y],prod [num (-20),x,p,y],
    prod [num 202,x,dy],prod [num 288,p,dy],prod [num 24,d,y],times (num (-184)) yy,
    times (sq h) (sum [prod [num (-20),sq (sq x),y],prod [num 16,cube x,p,y],
      prod [num 80,cube x,dy],prod [num 264,sq x,p,dy],prod [num 72,sq x,d,y],
      prod [num (-276),sq x,yy],prod [num (-84),x,p,yy],prod [num (-72),x,d,dy],
      prod [num 12,x,e,y],prod [num 18,x,yyy],prod [num (-24),p,yyy],
      prod [num (-48),d,yy],prod [num (-24),e,dy],times (num 12) (v 16)])])

def q₁ := both
  (sum [prod [num (-50),Slice.Lift.n,x],prod [num (-8),Slice.Lift.n,p],prod [num (-24),cube h,sq (sq x),p],
    prod [num 2,cube h,cube x,w],prod [num (-54),h,cube x],prod [num (-28),h,sq x,p],
    prod [num 6,h,x,w]])
  (sum [prod [num 278,x,y],prod [num 300,p,y],times (num (-378)) dy,
    times (sq h) (sum [prod [num 32,cube x,y],prod [num 252,sq x,p,y],
      prod [num (-606),sq x,dy],prod [num (-168),x,p,dy],prod [num (-72),x,d,y],
      prod [num 46,x,yy],prod [num (-72),p,yy],prod [num (-96),d,dy],
      prod [num (-24),e,y],times (num 48) yyy])])

def q₂ := both
  (sum [times (num 14) Slice.Lift.n,prod [num 27,cube h,sq (sq x)],prod [num (-36),cube h,cube x,p],
    prod [num (-6),cube h,sq x,w],prod [num 40,h,sq x],prod [num (-24),h,x,p],
    prod [num (-4),h,w]])
  (sum [times (num (-266)) y,times (sq h) (sum [prod [num (-516),sq x,y],
    prod [num (-132),x,p,y],prod [num 22,x,dy],prod [num (-72),p,dy],
    prod [num (-48),d,y],times (num 74) yy])])

def q₃ := both
  (sum [prod [num (-31),cube h,cube x],prod [num (-8),cube h,sq x,p],
    prod [num 2,cube h,x,w],prod [num (-26),h,x],prod [num (-4),h,p]])
  (times (sq h) (sum [prod [num 14,x,y],prod [num (-20),p,y],times (num 54) dy]))

def q₄ := both (prod [cube h,x,Form.plus (times (num 4) p) (neg x)]) (prod [num 18,sq h,y])
def q₅ := prod [sq (sq (v 0)),cube h,x]

def c₀ := times (sq (v 0)) (sum [times (num (-16)) (sq Slice.Lift.n),prod [num 4,sq h,cube x,p],
  prod [num (-12),sq h,sq x,d],prod [num (-2),sq h,x,e],times (num (-14)) (sq x),
  prod [num 10,x,p],times (num (-4)) d])

def c₁ := times (sq (v 0)) (sum [prod [num (-2),sq h,cube x],prod [num (-12),sq h,sq x,p],
  prod [num (-4),sq h,x,d],times (num (-3)) x,times (num (-4)) p])

def c₂ := times (sq (v 0)) (sum [prod [num 7,sq h,sq x],prod [num (-2),sq h,x,p],num 3])
def c₃ := prod [sq (v 0),sq h,x]

end Operator

open Operator Packed

def ops : List (Form × Packed) :=
  [(q₀,raw jet_Q2_0),(q₁,raw jet_Q2_1),(q₂,raw jet_Q2_2),(q₃,raw jet_Q2_3),
   (q₄,raw jet_Q2_4),(q₅,advance jet_Q2_4),(c₀,raw jet_C_0),(c₁,raw jet_C_1),
   (c₂,raw jet_C_2),(c₃,advance jet_C_2)]

/-- In the active case the unrestricted slots 31 to 34 vanish. The four displaced strengths at 44
to 47 stay in the row. -/
def keep (m : ℕ) := (List.range 4).all fun j => Nat.beq (digit m (31+j)) 0

def base := PressurePlace.Quartic.row42.filter fun a => keep a.2

def inverseK : Rule := ⟨1,[0,1],const 1⟩
def simplify := List.replicate 4 inverseK ++ List.replicate 4 rn

def adjusted :=
  (collect (raw base :: ops.map (fun t => times (asPacked t.1) t.2))).rewriteAll simplify

end

end QS.ClockCurve.Curve.LeadingMatch
