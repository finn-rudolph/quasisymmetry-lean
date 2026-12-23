module

public import QS.Lib.ActiveClockFieldForms
public import QS.Lib.ActiveClockFieldRewrite
import Mathlib.Tactic.Ring

/-! Kernel-checked arithmetic for the value and first coefficient
of a scaled row. All terms are obtained directly from CPoly. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice

open ActiveClock Packed Cert

noncomputable section

structure Pair where
  hi : Packed
  lo : Packed

namespace Pair

def zeroP : Packed := raw []
def numP (n : ℤ) : Pair := ⟨const n,zeroP⟩
def zero : Pair := ⟨zeroP,zeroP⟩
def add (p q : Pair) : Pair := ⟨Packed.plus p.hi q.hi,Packed.plus p.lo q.lo⟩

def mul (p q : Pair) : Pair :=
  ⟨times p.hi q.hi,Packed.plus (times p.hi q.lo) (times p.lo q.hi)⟩

def powP (p : Pair) : ℕ → Pair
  | 0 => numP 1
  | 1 => p
  | n+2 => (powP p (n+1)).mul p

def down (p : Pair) : Pair := ⟨⟨[],p.lo.ok⟩,p.hi⟩

def ok (p : Pair) := p.hi.ok && p.lo.ok

end Pair

def weight (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then -1 else
  if i < 12 then 0 else if i < 21 then 1 else if i < 23 then 2 else
  if i = 23 then 1 else if i = 24 then 3 else 0

def degree (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => degree m n + digit m n * weight n

def mon (p : ℕ → Pair) (m : ℕ) : ℕ → Pair
  | 0 => Pair.numP 1
  | n+1 =>
    if Nat.beq (digit m n) 0 then mon p m n
    else (mon p m n).mul ((p n).powP (digit m n))

def guard (d : ℤ) (a : ℤ × ℕ) :=
  Nat.blt a.2 (256^39) && decide (degree a.2 39 ≤ d)

def term (keep : Bool) (p : ℕ → Pair) (d : ℤ) (a : ℤ × ℕ) : Pair :=
  let q := degree a.2 39
  if q = d then (Pair.numP a.1).mul (mon p a.2 39)
  else if q+1 = d then
    if keep then ((Pair.numP a.1).mul (mon p a.2 39)).down else Pair.zero
  else Pair.zero

def reduce (keep : Bool) (p : ℕ → Pair) (d : ℤ) : CPoly → Pair
  | [] => Pair.zero
  | a :: l => (term keep p d a).add (reduce keep p d l)

def verified (keep : Bool) (p : ℕ → Pair) (d : ℤ) (l : CPoly) :=
  l.all (guard d) && (reduce keep p d l).ok

end

end QS.ClockCurve.Curve.Slice
