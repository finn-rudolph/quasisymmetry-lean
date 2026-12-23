module

public import QS.Proofs.PlaceSpinLiftFast

/-! The resonant tests at a fast pole. All three are direct identities in the
unrestricted rows. The N row used here differs from the exact one
by terms of fast weight at most four (see `Lift.fast_degree`). -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I

open Formula Cert Face Rows

noncomputable section

theorem n_one : test 4 false (subF (first.row 7 rowN) (sc 180 (x 11))) = true := by
  decide +kernel

/-- After subtracting a multiple of Q, N fixes the tilt square. -/
def n₂ :=
  let n := x 2
  let L := add (subF (sc 144 gap) (sc 208 (mul (x 35) n))) (subF (sc 48 D) (c 97))
  mul (x 19) (add (mul L q₂) (sc 288 (add (sc 2 (sqF (x 4))) (sqF n))))

theorem n_two : test 4 false (add (sc 2 (second.row 7 rowN)) n₂) = true := by
  decide +kernel

def m₃ :=
  let n := x 2
  let odd := sc 84 (mul (x 18) (subF (x 31) (x 29)))
  let even := add (add (sc 72 (sqF gap)) (sc 156 gap)) (c 47)
  let cubic := sc 60 (subF (x 30) (x 28))
  sc 3 (mul n (subF (mul n (add (subF odd even) cubic)) (sc 12 (x 32))))

def c₃ :=
  let n := x 2
  let odd := sc 24 (mul (x 18) (subF (x 31) (x 29)))
  let even := subF (subF (sc 32 (sqF gap)) (sc 78 gap)) (c 49)
  let cubic := subF (sc 16 (x 30)) (sc 24 (x 28))
  sc 3 (add (mul n (add (subF (add odd even) (sc 6 (x 25))) cubic))
    (sc 2 (add (x 32) (mul (sqF n) (x 12)))))

theorem m_three : test 4 true (add (sc 2 (third.row 5 cleanM)) m₃) = true := by
  decide +kernel

theorem c_three : test 4 true (add (sc 2 (third.row 5 rowC)) c₃) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.I
