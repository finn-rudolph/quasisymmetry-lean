module

public import QS.Lib.ParticularPlaceSpinReady

/-! Leading M after the real sign has forced b₁₁ = 0. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def realSpin (i : ℕ) :=
  if i = 26 then zeroF else if i = 27 then add (x 25) (x 5) else linearSpin i

def mSpin :=
  let r := x 4
  let e := x 5
  let g := power (x 12) 2
  let g₂ := power g 2
  let eg := add (mul (c 144) r) (c (-1224))
  let e0 := add (mul (c 18) evenTerm) (add (mul (c 36) r) (c (-18)))
  let q := mul (power r 2) (add (mul (c (-576)) g₂)
    (add (mul (c (-612)) g) (c (-36))))
  let l := mul r (add (mul (c 4824) g₂)
    (add (mul (add (mul (c (-72)) evenTerm) (c 240)) g)
      (add (mul (c (-18)) evenTerm) (c (-48)))))
  let m := add (mul (c 1200) g₂) (add (mul (add (mul (c (-18)) evenTerm) (c 246)) g)
    (add (mul (c (-9)) evenTerm) (c (-27))))
  let w := add (mul (c (-144)) (power e 2)) (mul e (add (mul eg g) e0))
  mul (power (x 2) 2) (add (add w (add q (add l m))) (mul (c 144) mixTerm))

theorem spin_shift_check : checked realSpin (top (spinW 1) flat 2 0 rowM) mSpin = true := by
  decide +kernel

end QS.PressurePlace.Face
