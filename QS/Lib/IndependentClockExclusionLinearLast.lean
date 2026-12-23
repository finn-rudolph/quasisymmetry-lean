module

public import QS.Lib.IndependentClockExclusionLinearMotion

/-! Scalar obstruction without solving for either cubic profile.
The combination is N₂ + 12 K M₂ − 4 K (3 X₂ + 2 n²) M₀ + 40 I₂ C₁
in the integer row normalizations. The four zero substitutions follow
from the first order and the first sine test. -/

@[expose] public section

namespace QS.ClockExclusion.Linear

open ActiveClock Triple

noncomputable section

def combo : Packed :=
  open Packed in
  let k := sq (v 0)
  let r := times (Packed.const 12) k
  let s := times (times (Packed.const (-4)) k)
    (plus (times (Packed.const 3) (v 7)) (times (Packed.const 2) (sq (v 2))))
  let t := times (Packed.const 40) (v 35)
  plus (plus N₂.d (times r M₂.d)) (plus (times s M₂.a) (times t C₂.b))

def zeros := [(4,empty),(5,empty),(26,empty),(29,empty)]

def final (p : Packed) := (lock (profile p)).substs zeros

open Form

def qSecond := sum [
  prod [num (-6),E,K,sq (v 2)],prod [num (-4),K,v 8],prod [num (-4),K,v 7],
  prod [num 5,K,sq (v 2)],times (num (-128)) (v 8),times (num 88) (sq (v 2))]

def W := times (v 35) (v 2)
def cv := sum [prod [num (-216),E,sq K],prod [num (-6432),E,K],
  prod [num 432,sq K,W],times (num (-1212)) (sq K),prod [num 13888,K,W],
  times (num 20315) K,num 144468]
def cx := sum [prod [num 264,E,sq K],prod [num 10080,E,K],
  prod [num 496,sq K,W],times (num (-252)) (sq K),prod [num 1344,K,W],
  times (num 56887) K,num 843540]
def cn := sum [prod [num 1088,sq K,W],times (num (-1836)) (sq K),
  prod [num 18816,K,W],times (num (-65289)) K,num (-701216)]

def residual := sum [
  prod [num 576,sq E,sq K,sq (v 2)],
  prod [num (-12),E,K,sq (v 2),sum [prod [num 224,K,W],times (num (-196)) K,num (-2431)]],
  prod [num (-4),v 8,cv],prod [num (-4),v 7,cx],prod [num 2,sq (v 2),cn]]

theorem check_qSecond : identity (final Q₂.d) qSecond = true := by decide +kernel
theorem check_last : identity (final combo) residual = true := by decide +kernel

end
end QS.ClockExclusion.Linear
