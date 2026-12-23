module

public import QS.Lib.ParticularPlaceCWeight

/-! C on the equal, interior and bounded-spin faces of finite
resonance. The entire range is checked by the two endpoint bounds. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

noncomputable section

theorem c_bound_equal : good (weight 0 1 1) flat 5 0 rowC = true := by decide +kernel

theorem c_bound_frac : good (weight 0 1 1) (weight 0 1 0) 5 4 rowC = true := by decide +kernel

def equalModel := model (c 1) (c 1) (x 12) (c 1) (c 1)

def equalResult := mul (mul (c (-216)) (x 12)) (add (power (x 12) 2) (c 1))

theorem c_equal : check equalModel 16 (top (weight 0 1 1) flat 5 0 rowC) equalResult = true := by
  decide +kernel

def fracModel := model (c 1) (c 1) (c 1) (c 1) (x 13)

def fracResult :=
  let q := x 13
  mul (mul (c (-12)) (add (mul (c 2) q) (c 7)))
    (add (add (power q 2) (mul (c 5) q)) (c (-4)))

theorem c_frac :
    check fracModel 16 (top (weight 0 1 1) (weight 0 1 0) 5 4 rowC) fracResult = true := by
  decide +kernel

def regModel := model (c 1) (c 1) (x 12) (c 1) zeroF

def regResult := mul (c 24) (add (add (mul (c 14) (x 12)) (mul (c (-13)) (x 35)))
    (mul (c 37) (mul (x 2) (power (x 1) 2))))

theorem c_reg : check regModel 38 (top (weight 0 1 0) flat 4 0 rowC) regResult = true := by
  decide +kernel

end

end QS.PressurePlace.Face
