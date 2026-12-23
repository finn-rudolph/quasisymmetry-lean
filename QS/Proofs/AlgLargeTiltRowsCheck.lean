module

public import QS.Proofs.AlgFastConicChart
public import QS.Lib.LargeTiltRowsCheck

/-! Use the corrected angular and scalar polynomials of Conic20. L = Dα + 2α² and B = D²β + 4αDβ. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.TiltRows

open ActiveClock ActiveClock.Packed LargeTilt.Rows

noncomputable section

def profile : Profile :=
  let n := v 2
  let i := v 3
  let d := plus (plus (plus (const 2) (times (const (-4)) (v 25)))
    (times (const 2) (v 27))) (neg (v 37))
  let t := plus (v 25) (neg (v 27))
  let h16 := collect [prod [const 48,i,v 32],times (const 13) (Packed.sq d),
    prod [const 72,d,t],times (const (-22)) d,times (const 288) (Packed.sq t),
    times (const (-144)) t,times (const (-144)) (Packed.sq (v 26)),
    times (const (-144)) (v 28),times (const 144) (v 30),const 24]
  let pole := times i (plus
    (times (plus (plus (times (const (-12)) t) (const 2)) (neg d)) (v 26))
    (times (const 4) (plus (v 29) (neg (v 31)))))
  ⟨d,h16,pole,Packed.sq (v 35),times (const 3) (v 26),times n (v 26),n,Packed.sq n⟩

def input : Input :=
  ⟨2,profile,plus ActiveClock.Polar.L (times (const (-2)) (Packed.sq (v 40))),
    plus Conic20.fullB (prod [const (-4),v 40,v 42]),
    prod [const 32,Packed.sq (v 0),v 43,
      Conic20.fullM.substs [(46,Polar.DL),(45,Conic20.fullB),(44,ActiveClock.Polar.L)]]⟩

-- Direct support check on the three corrected Conic20 rows, with DL.
set_option maxHeartbeats 32000000 in
theorem verified : input.test = true := by decide +kernel

end
end QS.ParticularAlg.Fast.Branch.TiltRows
