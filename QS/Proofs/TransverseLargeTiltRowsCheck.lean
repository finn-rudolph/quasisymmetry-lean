module

public import QS.Proofs.TransverseLargeTiltRowsInputs
public import QS.Lib.LargeTiltRowsCheck

/-! `TransverseKernelRigidity` in gauge V. The cleared profile is 16h = 13d² − 22d − 48H₂₂ + 24
and Π = 4H₁₃ − e j. The change of weights drops both the constant n² in DX and the n b₁₁ c y
correction. -/

@[expose] public section

namespace QS.RankTransverse.V.TiltRows

open ActiveClock ActiveClock.Packed LargeTilt.Rows

noncomputable section

def profile : Profile :=
  let d := plus (const 2) (neg (v 25))
  let h16 := plus (plus (times (const 13) (Packed.sq d)) (times (const (-22)) d))
    (plus (times (const (-48)) (v 28)) (const 24))
  let pole := plus (times (const 4) (v 29)) (neg (times (v 25) (v 26)))
  ⟨d,h16,pole,Packed.sq (v 35),v 26,raw [],const 1,raw []⟩

/-- Subtract 3/(24G) times 3Q or 3DQ from the radial slots.
Add 1/(24G) times 24C to the angular slot. The norm reduction
cancels the free jets. -/
def pivot (j : ℕ) (r : Packed) := plus (v j) (prod [const (-3),v 43,r])
def A := pivot 44 rowQ.val
def A' := pivot 46 rowQd.val
def B := plus (v 45) (times (v 43) rowC.val)
def input : Input :=
  ⟨1,profile,A,B.subst 44 A,
    prod [const 32,v 0,v 43,rowM.val.substs [(46,A'),(45,B),(44,A)]]⟩

-- Direct support check on Q, DQ, C and M after the three polar solves.
set_option maxHeartbeats 32000000 in
theorem verified : input.test = true := by decide +kernel

end
end QS.RankTransverse.V.TiltRows
