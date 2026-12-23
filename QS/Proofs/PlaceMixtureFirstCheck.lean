module

public import QS.Proofs.PlaceSpinLiftSpinIdentity

/-! First-order equations at the two regular speeds. For r = −1
the extra M equations are needed only at g = −1/2 (to fix P) and
g = −1/4 (to fix b₂₀ for the test at order 5/2). -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows

noncomputable section

def D0 := add (add (sc 2 (x 25)) (x 37)) JB
def shift0 := add (mul (x 19) (subF (x 31) (x 29))) (subF (x 30) (x 28))
def ng := mul (x 2) (x 18)
def nng := mul (x 2) ng

def unitQVal :=
  let v := mul (x 10) (add (sc 2 G) (c 1))
  add (add (sc 2 D0) v) (add (sc (-7) G) (c (-3)))

def slowQVal :=
  add (add (sc 63 D0) (sc 28 (x 11))) (add (sc (-126) (x 10)) (c 144))

def slowCVal :=
  let v := add (add (sc 138 D0) (sc 36 shift0)) (add (sc 12 W) (c 477))
  add v (add (sc 44 (x 11)) (sc (-306) (x 10)))

def unitMVal :=
  let v := add (add (sc (-6) (sqF D0)) (sc (-171) D0)) (add (sc (-18) W) (c (-311)))
  let w := add (sc (-18) (add (sc 2 (x 25)) JB)) (sc (-144) shift0)
  add (add v w) (sc 6 (x 10))

def quarterMVal :=
  let v := add (add (sc (-24) (sqF D0)) (sc (-266) D0)) (add (sc (-108) W) (c (-4)))
  let w := add (sc (-72) (add (sc 2 (x 25)) JB)) (sc (-576) shift0)
  add (add v w) (mul (add (sc (-6) D0) (c (-77))) (x 10))

theorem firstQ_check : check 0 (subF (Q₁ full) (sc 4 (mul nng unitQVal))) = true := by
  decide +kernel

theorem slowQ_check : check 1 (subF (sc 9 (Q₁ slow)) (mul nng slowQVal)) = true := by
  decide +kernel

theorem slowC_check : check 1 (add (C₁ slow)
    (mul ng (add (mul (x 2) slowCVal) (sc 12 (x 32))))) = true := by
  decide +kernel

theorem unitM_check : check 2 (subF (M₁ full)
    (sc 6 (mul ng (subF (mul (x 2) unitMVal) (sc 48 (x 32)))))) = true := by
  decide +kernel

theorem quarterM_check : check 4 (subF (sc 2 (M₁ full))
    (sc 3 (mul ng (subF (mul (x 2) quarterMVal) (sc 192 (x 32)))))) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Spin
