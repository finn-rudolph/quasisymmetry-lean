module

public import QS.Proofs.PlaceMixtureLow
public import QS.Proofs.PlaceMixtureVariation
public import QS.Proofs.PlaceSpinLiftFastFinish

/-! The C equation at order four at a fast pole. Weighting Y by zero saves one
column. The last spin coefficient is resonant, and drops out.
We keep both speed coefficients free, using Q only in combination. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I.Fourth

open Formula Cert Face Rows

noncomputable section

def param (i : ℕ) := if i = 31 then x 29 else thirdParam i

def hom : Low.Model :=
  let Z := J.const (c 0)
  let X := J.const (c 0)
  let V := J.const (x 19)
  let U : J := ⟨x 12,c 0,c 0,x 13⟩
  ⟨⟨c 0,c 0,x 8,Z⟩,X,V,U,1,I.param⟩

def top : Low.Model :=
  let n := x 2
  let A := mul (x 18) n
  let Z : J := ⟨c 0,c 1,c 0,c 0⟩
  let X : J := ⟨c 0,A,sc 2 (mul (x 19) (sqF n)),sc (-2) (mul A (sqF n))⟩
  let V : J := ⟨x 19,c 0,x 5,x 11⟩
  let U : J := ⟨x 12,c 0,x 10,x 13⟩
  ⟨⟨c 0,c 1,c 3,Z⟩,X,V,U,1,param⟩

def factor :=
  let R := x 8
  mul R (mul (subF R (c 2)) (subF R (c 3)))

def qMul :=
  add (add (sc (-8) gap) (sc 2 (mul (x 35) (x 2)))) (subF (sc 4 (mul (x 2) (x 12))) (c 5))

def remaining :=
  let n := x 2
  let f := add (add (sc 128 (sqF gap)) (sc 138 gap)) (subF (c 39)
    (add (sc 6 (x 25)) (sc 8 (x 30))))
  let g := add (add (sc 22 (x 35)) (sc 20 (x 12))) (sc 24 (mul gap (add (x 35) (x 12))))
  subF (subF (mul n f) (sc 6 (x 32))) (mul (sqF n) g)

theorem c_bound : Spec.goodRow (weight 1 1 0) 4 rowC = true := by decide +kernel
theorem q_bound : Spec.goodRow (weight 1 1 0) 4 rowQ = true := by decide +kernel

theorem indicial : test 4 false
    (subF (sc 2 (hom.row 4 rowC)) (sc 3 (mul (x 13) factor))) = true := by
  decide +kernel

theorem fourth : test 4 true
    (add (subF (mul (x 2) (top.row 4 rowC)) (sc 3 (mul qMul (top.row 4 rowQ))))
      (sc 12 (mul (mul (mul (x 18) (sqF (x 2))) (x 19)) remaining))) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.I.Fourth
