module

public import QS.Lib.ClockRationalProjectionCode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common algebra of the two ends. All changes of variables are
fraction-free rewrites of the actual coefficient. The final checks
test equality, so failure to replace a term never proves its vanishing. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Curve

noncomputable section

def minus (p q : Packed) := Packed.plus p (neg q)
def sm (n : ℤ) (p : Packed) := times (const n) p

def ratio1 (p : Packed) := sm (-2)
  (collect [neg (sq p),prod [const 2,minus (v 4) (v 20),p],v 4])

def ratio2 (p : Packed) := neg (times p (minus (times (minus (sm 2 p)
  (const 1)) (v 20)) p))

def s1 := Packed.plus (v 2) (v 3)
def d1 := minus (v 2) (v 3)
def s2 := Packed.plus (sq (v 2)) (sq (v 3))

def axes : List Rule := [
  ⟨1,[6],prod [const 4,minus (sq (v 4)) (times (v 2) (v 3)),sq (minus (v 5) (const 1))]⟩,
  ⟨1,[7],ratio1 (v 2)⟩,⟨1,[8],ratio1 (v 3)⟩,
  ⟨2,[9],ratio2 (v 2)⟩,⟨2,[10],ratio2 (v 3)⟩,
  ⟨4,[11],collect [sm 2 (v 20),sm 3 s1,sm (-2) (v 19),const 2]⟩,
  ⟨2,[12],prod [const 3,v 1,d1]⟩,
  ⟨4,[13],collect [sm 2 (v 20),sm (-3) s1,sm (-2) (v 19)]⟩,
  ⟨6,[14],collect [sm 6 (v 16),sm 29 s2,sm 4 s1,const 1]⟩,
  ⟨6,[15],prod [v 1,d1,Packed.plus (sm 29 s1) (const 4)]⟩]

def spin : Rule := ⟨1,[1,1],const (-1)⟩

def common := axes ++ axes ++ axes ++ [spin,spin,spin]

def norm (rs : List Rule) (p : Packed) := (sm (6^30) p).rewriteAll (common ++ rs)

end
end QS.ClockCurve.Rational.Projection
