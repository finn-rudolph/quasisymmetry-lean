module

public import QS.Proofs.PlaceMixtureLift

/-! Order two in the resonant r = −1 chart. Slots 9,10,11 give
dimensionless second coefficients and 13 gives the common P. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Second

open Formula Cert Face Rows

noncomputable section

def spec : Spec := ⟨c 1,c 0,c 2,⟨c 0,c 1,c 0,c 0⟩⟩

def profile (i : ℕ) :=
  if i = 26 then c 0 else
  if i = 27 then add (x 25) (add (sc (-24) (x 17)) (sc (-3) (sqF (x 18)))) else
  if i = 28 then add (x 30) (mul (sc 8 (x 17)) (add (c 1) (add (sc 8 (sqF (x 18)))
      (sc 58 (sqF (sqF (x 18))))))) else
  if i = 31 then x 29 else
  if i = 32 then c 0 else
  if i = 34 then c 0 else x i

def model : Model :=
  let X : J := ⟨jn,sc 2 (mul (x 19) (x 18)),c 0,mul jn (scale (scale (x 9)))⟩
  let V : J := ⟨sc (-1) jn,mul (mul (x 19) (x 18)) (subF (x 13) (c 2)),c 0,
    mul jn (scale (scale (subF (x 10) (x 9))))⟩
  let U : J := ⟨x 18,mul (x 18) (scale (x 13)),c 0,mul (x 18) (scale (scale (x 11)))⟩
  ⟨spec,X,V,U,0,profile⟩

def q₂ := model.row 2 rowQ
def c₂ := model.row 3 rowC

def D := add (sc 2 (x 25)) (x 37)
def g := sqF (x 18)
def P := x 13

def qLin := mul g (add (add
    (mul (x 9) (subF D (add (sc 6 g) (c 1))))
    (mul (x 10) (add (sc 4 g) (c 1))))
    (sc 2 (mul (x 11) g)))

def cLin := mul g (add (add
    (mul (x 9) (subF (sc 6 D) (add (sc 44 g) (c 8))))
    (mul (x 10) (add (sc 42 g) (c 9))))
    (mul (x 11) (add (sc 24 g) (c 2))))

def qBase := add (mul g (add
    (add (sc 2 (mul (add P (c 1)) D)) (sc (-4) W))
    (add (mul (add (sc 7 g) (c 1)) (sqF P))
      (add (sc (-14) (mul g P)) (add (sc (-12) g) (c (-2)))))))
    (subF (subF (sc 2 W) (sqF W)) (x 37))

def cBase := add
    (add (add (sc 6 (sqF D)) (sc 12 (mul W D)))
      (add (mul D (add (mul P (add (sc 34 g) (c 2))) (sc (-2) g))) (sc (-12) (x 25))))
    (add (add (sc (-6) (sqF W)) (mul W (add (mul P (add (sc 36 g) (c 12)))
      (add (sc (-108) g) (c (-28))))))
      (add (sc (-16) (x 30)) (add (mul (sqF P) (mul g (add (sc 94 g) (c 12))))
        (add (mul P (add (mul g (add (sc (-216) g) (c (-36)))) (c (-2))))
          (mul g (add (sc (-220) g) (c (-38))))))))

theorem q_ok : check 0 (subF q₂ (sc 2 (add qLin qBase))) = true := by decide +kernel
theorem c_ok : check 0 (subF c₂ (sc 6 (mul (x 18) (add cLin cBase)))) = true := by decide +kernel

end
end QS.PressurePlace.LiftJet.Spin.Second
