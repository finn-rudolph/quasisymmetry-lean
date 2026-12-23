module

public import QS.Lib.ClockCurveBranchModel

/-! Exact identities. All checks start with the row polynomials of
PressureRows. Their integer multipliers for Q,C,M,N are 3,24,12,360. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch.Check

open ActiveClock Form Slice.Lift RowLift

noncomputable section

def subst (i : ℕ) (f : Form) (c : ℤ := 1) : Packed.Rule := ⟨c,[i],packed f⟩
def prof := sum [times (num (-12)) G,neg d₀]
def pp := sum [prod [num (-6),Form.plus (times (num 2) G) (num (-1)),Form.plus G (num 1),L],
  times (sum [times (num (-45)) G,num (-9)]) prof,times (num (-106)) (sq G),
  times (num 34) G,num (-4),prod [num 36,Form.plus G (num 1),W]]
def first := sum [times (Form.plus (times (num 2) G) (num 1)) L,times (num (-2)) prof,
  times (num (-9)) G,num (-1)]
def second := sum [times (Form.plus (num 1) (times (num (-2)) G)) prof,
  times (num (-6)) (sq G),times (num 4) G]
def common := [
  subst 26 (num 0),subst 29 (num 0),subst 35 (times W (v 3)),
  subst 25 (sum [times (num 2) (v 27),num 1,times (num 6) G]) 2,
  subst 28 (sum [times (num 6) (v 30),times (num 58) (sq G),times (num 8) G,num 1]) 6,
  subst 27 (Form.plus prof (neg (v 37))) 2,subst 37 pp 18,
  subst 24 (prod [num 2,G,v 21]) 3,
  subst 21 (prod [Slice.Lift.J,G,v 3,second]) 2,
  subst 19 (prod [num 2,Slice.Lift.J,G,v 3,first])]

def rt : Packed.Rule := ⟨1,[40,48],Packed.const 1⟩
def rg : Packed.Rule := ⟨1,[40,40],Packed.v 49⟩
def ri : Packed.Rule := ⟨1,[48,48],Packed.v 50⟩
def rinv : Packed.Rule := ⟨1,[49,50],Packed.const 1⟩
def rh := subst 51 (num 1) 2

def timesN (r : Packed.Rule) (j : ℕ) := List.replicate j r
def rules (pre post : List Packed.Rule) :=
  pre ++ timesN rh 8 ++ timesN rt 5 ++ timesN rg 4 ++ timesN ri 6 ++
  common ++ common ++ common ++ common ++ timesN rinv 7 ++ post ++
  timesN rn 12 ++ timesN rj 10

def at2 := [subst 46 (num 1), subst 47 (num 0)] ++ timesN (subst 45 (num 2)) 8
def resonant := timesN (subst 49 (num (-1))) 10 ++ timesN (subst 50 (num (-1))) 6 ++
  timesN (subst 53 (num 26) 3) 4
def deg3 := timesN (subst 53 (num 3)) 3
def middle := [subst 46 (num 0),subst 47 (num 0),subst 42 (num 0)]
def frac := timesN (subst 49 (num (-1)) 4) 10 ++ timesN (subst 50 (num (-4))) 6
def at5 := [subst 46 (num 0),subst 47 (num 1),subst 42 (num (-8))] ++
  timesN (subst 45 (num 5) 2) 8
def late := at5 ++ [
  subst 43 (sum [times (num 144) W,times (num 150) L,times (num (-192)) d₀,num 317]) 30,
  subst 44 (sum [times (num 72) W,times (num 180) L,times (num (-36)) d₀,num (-164)]) 15]

def den : ℤ := 2^45*3^15*5^2
def scale (p : Packed) := Packed.times (Packed.const den) p
def eqn (pre post : List Packed.Rule) (p : Packed) (f : Form) :=
  Packed.check ((scale p).rewriteAll (rules pre post)) (scale (asPacked f))

def q := (row data 2 jet_Q2_0).f
def cRow := Packed.times (Packed.v 2) (row data 3 jet_C_0).f
def m := (row data 2 jet_M_0).f
def nRow := Packed.times (Packed.v 2) (row data 4 jet_N_0).f

def combo := Packed.plus (Packed.times (Packed.const 1016) q)
  (Packed.plus (Packed.times (Packed.const (-56)) cRow)
    (Packed.plus (Packed.times (Packed.const 4) m)
      (Packed.times (Packed.neg (Packed.v 39)) nRow)))

def constant := sum [prod [num 216,Slice.Lift.J,v 31],prod [num (-504),Slice.Lift.J,v 33],
  times (num 240) (sq W),times (num (-1584)) W,times (num 384) (v 32),
  times (num (-576)) (v 34),times (num 48) (v 38),times (num 2112) (v 30),num 5792]

def quadratic := sum [times (num 1488) (sq L),prod [num 1056,L,W],times (num (-3936)) L,constant]

end
end QS.ClockCurve.Curve.Branch.Check
