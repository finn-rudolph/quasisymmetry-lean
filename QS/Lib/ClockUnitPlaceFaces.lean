module

public import QS.Lib.ClockUnitPlaceSigned
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Leading polynomials for the ordinary unit tests. The inputs are the
four reduced rows, including the oscillator terms. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

open Form RowLift
open Grade (plain)

def pureG (g : Grade) := decide (g.p = 0 ∧ g.q = 0 ∧ 0 ≤ g.d)
def highG (g : Grade) := decide (g.p = 0 ∧ 0 ≤ g.d+g.q ∧ 0 ≤ g.d+2*g.q)
def lowG (g : Grade) := decide (g.q = 0 ∧ 0 ≤ g.d ∧ 0 ≤ g.d+g.p)
def midG (g : Grade) := decide
  (0 ≤ g.d-g.q ∧ 0 ≤ g.d ∧ 0 ≤ g.d+g.p-g.q ∧ 0 ≤ g.d+g.p+g.q)
def nearG (g : Grade) := decide (g.p = 0 ∧ 0 ≤ g.d-g.q ∧ 0 ≤ g.d+g.q)

def P : Grade := ⟨0,1,0⟩
def Y : Grade := ⟨0,0,1⟩

def inc (d : Form) : ℕ → Form
  | 0 => d
  | i+1 => Form.plus d (num (i+1:ℕ))

def jetF (μ d a : Form) : ℕ → Form
  | 0 => a
  | i+1 => times (jetF μ d a i) (times (inc d i) μ)

structure Parts where
  x : Form
  p : ℕ → Form
  y : ℕ → Form
  other : ℕ → Form

def Parts.atI (h : Parts) (i : ℕ) : Form :=
  if i = 4 then h.x else
  if 5 ≤ i ∧ i < 12 then h.p (i-5) else
  if 12 ≤ i ∧ i < 19 then h.y (i-12) else
  if 40 ≤ i then h.y (i-40) else h.other i

def codes (h k : Parts) (i : ℕ) : Slice.Pair :=
  ⟨Slice.Lift.packed (h.atI i), Slice.Lift.packed (k.atI i)⟩

def formed (h k : Parts) := (List.range 47).all fun i => (h.atI i).ok && (k.atI i).ok

def noneP : Parts := ⟨num 0,fun _ => num 0,fun _ => num 0,fun _ => num 0⟩

structure Face where
  sign : Bool
  g : Grade → Bool
  R : Weights
  μ : Form
  a : Form
  b : Form
  x : Form
  p : Form
  y : Form

def Face.hi (f : Face) : Parts := ⟨f.x,jetF f.μ f.a f.p,jetF f.μ f.b f.y,Form.v⟩
def Face.run (f : Face) (d : Grade) (l : Cert.CPoly) (goal : Form)
    (factor := num 1) (rules : List Packed.Rule := []) :=
  check f.sign false false (codes f.hi noneP) f.R f.g d l factor rules goal

namespace Face

def K := Form.sq (v 0)
def N := v 2
def J := v 39
def A := v 6
def X := v 4
def Z := v 5
def L := v 7
def T := v 8
def H := v 9
def one := num 1
def topTilt : Face := ⟨false,pureG,⟨plain 1,plain 2⟩,H,one,num 2,one,one,A⟩

def wide : Face := ⟨false,highG,⟨plain 1,Y⟩,one,one,T,X,X,one⟩
def tied : Face := ⟨false,pureG,⟨plain 1,plain 1⟩,one,one,one,one,one,A⟩
def sub : Face := ⟨false,lowG,⟨P,P⟩,one,L,L,num 0,Z,A⟩
def mid : Face := ⟨true,midG,⟨P,Y⟩,one,L,T,num 0,one,one⟩
def under : Face := ⟨true,lowG,⟨P,plain (-1)⟩,one,L,num (-1),num 0,one,A⟩
def near : Face := ⟨true,nearG,⟨plain 1,Y⟩,one,one,T,one,one,one⟩
def edge : Face := ⟨true,pureG,⟨plain 1,plain (-1)⟩,one,one,num (-1),one,one,A⟩

def tiltQ := prod [num 4,Form.sq A,sum [prod [num (-3),A,N,Form.sq (v 1)],
  times (num 20) (Form.sq H),times (num (-10)) H,num (-1)]]
def tiltC := prod [num 12,cube A,sum [prod [num (-22),A,N,Form.sq (v 1)],
  times (num 80) (Form.sq H),times (num (-66)) H,num (-9)]]
def wideQ := sum [times (num 16) (Form.sq T),times (num 8) T,prod [num (-20),T,X],
  times (num (-4)) (Form.sq X)]
def tiedC := prod [num (-216),A,Form.plus (Form.sq A) one]
def tiedN := prod [num (-4320),Form.plus (Form.sq A) one,Form.plus (times (num 3) (Form.sq A)) (num 32)]
def subQ := prod [num 8,L,Form.plus (times (num 2) L) one,Form.plus (Form.sq Z) (Form.sq A)]
def midC := prod [num 24,J,Form.plus L (times (num (-1)) T),sum [L,T,one],sum [L,T,num 2]]
def underQ := prod [num 2,L,sum [prod [num 4,A,L],times (num (-4)) A,K]]
def underC := prod [num 6,J,L,Form.plus L one,sum [prod [num 4,A,L],times (num 4) A,K]]
def nearQ := prod [num 4,Form.plus T (num (-1)),Form.plus (times (num 2) T) (num 3)]

def d0 := sum [num 2,times (num (-4)) (v 25),times (num 2) (v 27),times (num (-1)) (v 37)]
def profile := Form.plus (Form.sq (v 35)) (prod [num (-3),J,v 26])
def wave := prod [J,v 19,v 3]
def edgeQ := sum [times (num (-8)) A,times (num 4) profile,times (Form.plus d0 (num (-4))) K]
def edgeC := Form.plus (prod [num 6,J,sum [times (num 152) A,times (num 8) (Form.sq (v 35)),
  times (Form.plus (num 7) (times (num (-3)) d0)) K]]) (times (num 144) (v 26))
def edgeM := times (num 2) (sum [times (num 3508) A,times (num 64) profile,
  times (sum [num 260,times (num (-80)) d0,times (num (-9)) wave]) K])
def edgeN := times (num 8) (sum [times (num (-17864)) A,times (num (-716)) profile,
  times (sum [num 1220,times (num (-335)) d0,times (num (-9)) wave]) K])

def allFaces := [topTilt,wide,tied,sub,mid,under,near,edge]

theorem slots : allFaces.all (fun f => formed f.hi noneP) = true := by decide +kernel

structure Checks : Prop where
  tiltQ_ok : topTilt.run (plain 6) jet_Q2_0 tiltQ = true
  tiltC_ok : topTilt.run (plain 8) jet_C_0 tiltC = true
  wideQ_ok : wide.run ⟨2,0,2⟩ jet_Q2_0 wideQ = true
  tiedC_ok : tied.run (plain 5) jet_C_0 tiedC = true
  tiedN_ok : tied.run (plain 7) jet_N_0 tiedN = true
  subQ_ok : sub.run ⟨2,2,0⟩ jet_Q2_0 subQ = true
  midC_ok : mid.run ⟨3,1,1⟩ jet_C_0 midC = true
  underQ_ok : under.run ⟨1,1,0⟩ jet_Q2_0 underQ = true
  underC_ok : under.run ⟨2,1,0⟩ jet_C_0 underC = true
  nearQ_ok : near.run ⟨3,0,1⟩ jet_Q2_0 nearQ = true
  edgeQ_ok : edge.run (plain 2) jet_Q2_0 edgeQ = true
  edgeC_ok : edge.run (plain 3) jet_C_0 edgeC one [Tilt.rj] = true
  edgeM_ok : edge.run (plain 4) jet_M_0 edgeM K [Tilt.rk,Tilt.rk] = true
  edgeN_ok : edge.run (plain 5) jet_N_0 edgeN = true

end Face

end

end QS.ClockCurve.Curve.UnitPlace
