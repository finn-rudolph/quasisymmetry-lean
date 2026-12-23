module

public import QS.Lib.ParticularPlaceM
public import QS.Lib.ParticularPlaceCZero

/-! The remaining cofactor at a weak zero. The same normalized
substitution as for C verifies M. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

noncomputable section

theorem m_bound_zero : good (weight (-1) 2 2) flat 14 0 rowM = true := by decide +kernel

def mFactor (X L : Formula) :=
  let X2 := power X 2
  let X4 := power X 4
  let L2 := power L 2
  let L4 := power L 4
  let r := add (mul (c 33) (power X 6)) (mul (mul (c 1560) (power X 5)) L)
  let s := mul X4 (add (mul (c 9420) L2) (c 139))
  let t := mul (power X 3) (add (mul (c 20016) (power L 3)) (mul (c 4272) L))
  let w := mul X2 (add (add (mul (c 14304) L4) (mul (c 13336) L2)) (c 142))
  let z := mul X (add (mul (c 20208) (power L 3)) (mul (c 1824) L))
  let u := add (add (mul (c 13152) L4) (mul (c (-3060)) L2)) (c 36)
  add (add r (add s t)) (add w (add z u))

def mZeroResult :=
  let X := x 4
  let L := x 5
  let h := mul (add (power X 2) (c 1)) (add (power (add X (mul (c 2) L)) 2) (c 1))
  mul (mul (c 32) (power (x 2) 6)) (mul h (mFactor X L))

theorem m_zero :
    check zeroModel 16 (top (weight (-1) 2 2) flat 14 0 rowM) mZeroResult = true := by
  decide +kernel

end

end QS.PressurePlace.Face
