module

public import QS.Lib.ClockSpinTriple
public import QS.Lib.ClockCurveExclusionAbsent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The unforced Q, C, M input slots. We allow either determination
of J² = −1. The signed speed is R, so P₀ = J n R and x₀ = −J n.
The 1/k corrections of x, p, Y/k have factors −Jt, −Jt, t²/n.
Their 1/k² corrections have factors −J/n, −J/n, t/n². -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock Slice RowLift Form

noncomputable section

def J := v 39
def t := v 40
def R := v 41
def X := v 43
def V := v 44
def U := v 45
def l := v 46
def T := v 47
def M := v 48
def d := v 49
def g := v 50
def A := v 25
def G := v 30
def W := times (v 2) (v 35)
def n := v 2
def m := v 3
def pp := v 37
def neg (a : Form) := times (num (-1)) a

structure Slot where
  hi : Form
  mid : Form
  lo : Form

def scalar (f : Form) : Slot := ⟨f,num 0,num 0⟩

def speed : Slot :=
  ⟨prod [J,n,R], prod [J,t,Form.plus X (neg V)], prod [J,Form.plus l (neg T),m]⟩

def xSlot : Slot := ⟨neg (times J n),neg (prod [J,t,X]),neg (prod [J,l,m])⟩

def pSlot : ℕ → Slot
  | 0 => ⟨prod [J,n,v 42],neg (prod [J,t,V]),neg (prod [J,T,m])⟩
  | j+1 => let s := pSlot j
           ⟨num 0,times (neg speed.hi) s.mid,
             Form.plus (prod [num (-2),speed.hi,s.lo]) (neg (times speed.mid s.mid))⟩

def ySlot : ℕ → Slot
  | 0 => ⟨t,prod [sq t,U,m],prod [t,M,sq m]⟩
  | j+1 => let s := ySlot j
           ⟨times speed.hi s.hi,times speed.mid s.hi,
             Form.plus (times speed.lo s.hi) (neg (times speed.hi s.lo))⟩

def slot (i : ℕ) : Slot :=
  if i < 2 then scalar (num 1) else
  if i < 4 then scalar (v i) else
  if i = 4 then xSlot else
  if i < 12 then pSlot (i-5) else
  if i < 19 then ySlot (i-12) else
  if i < 25 then scalar (num 0) else scalar (v i)

def table (i : ℕ) : Triple :=
  ⟨Lift.packed (slot i).hi,Lift.packed (slot i).mid,Lift.packed (slot i).lo⟩

def first (i : ℕ) : Pair := ⟨(table i).a,(table i).b⟩
def top (i : ℕ) : Pair := ⟨(table i).a,Pair.zeroP⟩

theorem valid : (List.range 39).all
    (fun i => (slot i).hi.ok && (slot i).mid.ok && (slot i).lo.ok) = true := by
  decide +kernel

def rule (a : ℤ) (i : ℕ) (f : Form) : Packed.Rule := ⟨a,[i],Lift.packed f⟩
def baseRules := [rule 1 26 (num 0),rule 1 29 (num 0)]
def qt : Packed.Rule := ⟨1,[40,40],Packed.v 50⟩
def st : Packed.Rule := ⟨1,[40,40],Packed.const (-1)⟩
def fullRules := [rule 1 41 (num 1),rule 1 42 (num 0),rule 1 43 (num 2),rule 1 45 V,
  rule 2 27 (sum [times (num 2) A,num (-1),times (num (-6)) g]),qt]
def smallRules := [rule 2 27 (Form.plus (times (num 2) A) (num 3)),
  rule 2 28 (Form.plus (times (num 2) G) (num 7))]
def slowRules := [rule 3 41 (num 2),rule 3 42 (num (-1)),rule 2 43 (num 3),
  rule 1 37 (sum [num 5,times (num (-2)) A,neg d]),st] ++ smallRules

def simplify (p : Packed) (rules : List Packed.Rule) :=
  (Packed.times (Packed.const (6^10)) p).rewriteAll
    (baseRules ++ (List.replicate 8 rules).flatten ++ Lift.elementary)

def compare (a : ℤ) (x : Packed) (rules : List Packed.Rule) (target : Form) :=
  Packed.check (simplify (Packed.times (Packed.const a) x) rules)
    (simplify (Lift.asPacked target) [])

def test (z : ℤ) (row : Cert.CPoly) (a : ℤ) (rules : List Packed.Rule) (target : Form) :=
  Triple.valid table z row && compare a (Triple.row table z row).d rules target

def testFirst (z : ℤ) (row : Cert.CPoly) (a : ℤ) (rules : List Packed.Rule) (target : Form) :=
  verified true first z row && compare a (Slice.reduce true first z row).lo rules target

def testTop (z : ℤ) (row : Cert.CPoly) (a : ℤ) (rules : List Packed.Rule) (target : Form) :=
  verified false top z row && compare a (Slice.reduce false top z row).hi rules target

end

end QS.ClockCurve.Curve.SpinJet
