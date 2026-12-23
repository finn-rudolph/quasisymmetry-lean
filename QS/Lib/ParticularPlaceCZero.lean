module

public import QS.Lib.ParticularPlaceCWeight

/-! Weak-zero initial C at weights 10 and 0. Write n = 2 Z to
avoid fractions in the integer substitution, and use Riccati to
eliminate the scaled spin. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

noncomputable section

theorem c_bound_zero : good (weight (-1) 2 2) flat 10 0 rowC = true := by decide +kernel

def zeroModel : ℕ → Formula
  | 0 | 1 => c 1
  | 2 => mul (c 2) (x 2)
  | j =>
    let Z := x 2
    let N := mul (c 2) Z
    let X := x 4
    let L := x 5
    let T := mul Z (add (c 1) (mul (c (-1)) (mul X (add X (mul (c 2) L)))))
    let a := mul (mul (c (-4)) Z) L
    model (mul N X) (mul N (add X L)) T a a j

def cFactor (X L : Formula) :=
  let r := add (mul (c 6) (power X 4)) (mul (mul (c 264) (power X 3)) L)
  let s := mul (power X 2) (add (mul (c 888) (power L 2)) (c 17))
  let v := mul X (add (mul (c 768) (power L 3)) (mul (c 384) L))
  add (add r s) (add v (add (mul (c (-1672)) (power L 2)) (c 11)))

def zeroResult :=
  let X := x 4
  let L := x 5
  let h := mul (add (power X 2) (c 1)) (add (power (add X (mul (c 2) L)) 2) (c 1))
  mul (mul (c (-16)) (power (x 2) 5)) (mul h (cFactor X L))

theorem c_zero :
    check zeroModel 16 (top (weight (-1) 2 2) flat 10 0 rowC) zeroResult = true := by
  decide +kernel

end

end QS.PressurePlace.Face
