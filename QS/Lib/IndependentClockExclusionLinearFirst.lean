module

public import QS.Lib.IndependentClockExclusionTripleCanon
public import QS.Lib.IndependentClockExclusionTripleChecks

/-! At first order use M₁−2X₁M₀ to remove both degree-three profile parameters. Q₁ gives the speed
coefficient. -/

@[expose] public section

namespace QS.ClockExclusion.Linear

open ActiveClock Triple

noncomputable section

def pp : Packed :=
  open Packed in
  plus (plus (Packed.const (-6)) (times (Packed.const 2) (v 27)))
    (plus (times (Packed.const (-4)) (v 25)) (times (Packed.const (-80)) (sq (v 1))))

def profile (p : Packed) := p.subst 37 pp

def reducedM :=
  open Packed in
  plus M₂.b (times (times (Packed.const (-2)) (v 4)) M₂.a)

open Form

def K := sq (v 0)
def J := sq (v 1)
def E := plus (v 27) (times (num (-1)) (v 25))

def qFirst := sum [prod [num 6,v 26,K,v 2],
  prod [num (-2),plus K (num 68),v 5],prod [num (-2),plus K (num 20),v 4]]

def mFirst := sum [
  prod [num 3,v 26,v 2,sum [prod [num 54,E,K],times (num 39) K,num 614]],
  prod [num 108,K,v 29,v 2],prod [num 24,v 19,plus (v 35) (v 6),v 3],
  prod [num 2,v 5,sum [times (num 6) K,num 1127,times (num 7660) J]],
  prod [num (-2),v 4,sum [times (num 6) K,num (-185),times (num (-820)) J]]]

theorem check_qFirst : identity (profile Q₂.b) qFirst = true := by decide +kernel
theorem check_mFirst : identity (profile reducedM) mFirst = true := by decide +kernel

end
end QS.ClockExclusion.Linear
