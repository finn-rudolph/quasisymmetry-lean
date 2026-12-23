module

public import QS.Proofs.AngularHOnePivot

/-! H1 pressure projection. The first five pivots recover all five
normal coordinates. The two remaining rows generate the first two quadratic obstructions. -/

@[expose] public section

namespace QS.AngularHOne.System

def fifth := Jet.binary 235197037281 480201974100 168096940864
def sixth := Jet.binary 318167615745387 649687482039196 227240713397184

def test : Bool :=
  ((List.finRange 5).all fun i => Jet.same (pivots i.val).tangent (.eps (i.castLE (by decide)))) &&
  Jet.same (Jet.project (pivots 5) (pivots 6) fifth) fifth &&
  Jet.same (Jet.project (pivots 5) (pivots 6) sixth) sixth

set_option maxRecDepth 65536 in
-- Evaluate all seven iterated derivatives, the five pivots and both projections together.
set_option maxHeartbeats 1000000000 in
theorem direct : test = true := by decide +kernel

end QS.AngularHOne.System
