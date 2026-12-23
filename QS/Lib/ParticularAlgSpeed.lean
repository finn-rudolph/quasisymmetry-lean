module

public import QS.Lib.ParticularAlgEdges
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Explicit speed equation for a prescribed algebraic norm. The regrouping of 3 Q₂ is checked
against the pressure row before substituting the polar rates. -/

@[expose] public section

namespace QS.ParticularAlg.Speed

open Cert RowLift Symbols Form TaylorField

noncomputable section

def qForm : Form :=
  let k₂ := (v 0).sq
  let h := (v 1).sq
  let n := v 2
  let x := v 4
  let p := v 5
  let w := v 6
  let t := v 12
  let u := v 13
  let i := v 35
  let b := v 26
  let pp := v 37
  let d := Symbols.profile
  let f := sub (sub (add (num (-1)) (scale 2 (v 25))) (scale 4 (v 27))) pp
  let g := add p.sq t.sq
  let dg := scale 2 (add (mul p w) (mul t u))
  let ddg := scale 2 (add (add w.sq (mul p (v 7))) (add u.sq (mul t (v 14))))
  let base := add (sub (sub (scale 4 ddg) (mul (add (scale 8 p) (scale 2 x)) dg))
      (scale 4 (mul (mul x p) (sub g i.sq)))) (scale 8 (mul (mul n.sq h.sq) g))
  let inverse := mul h (sub (add (sub (sub (mul n.sq d) (scale 12 (mul (mul n t) g)))
      (scale 8 (mul (mul n i) g))) (scale 4 (mul n (sub (mul t (add i.sq w)) (mul p u)))))
      (scale 12 (mul (mul n b) p)))
  let direct := mul k₂ (add (sub (add (add (mul n.sq f) (scale 6 (mul (mul n x) b)))
      (mul d x.sq)) (scale 6 (mul x p))) (scale 2 w))
  let rest := sub (add (add (sub (scale 2 (mul n.sq (sub g i.sq)))
      (scale 4 (mul (mul n t) (add (num 1) d)))) (scale 4 (mul n i)))
      (scale 12 (mul (mul x t) b))) (scale 2 pp)
  let modes := add (scale 2 (mul p (v 19))) (scale 2 (mul n (v 20)))
  add (add (add (add base inverse) direct) rest) modes

theorem qForm_check : qForm.checks jet_Q2_0 = true := by decide +kernel

def fval (y : ℕ → Germ) := -1 + 2 * y 25 - 4 * y 27 - y 37

def equation (k n x p t w u i b pp d f g dg ddg : Germ) :=
  (4 * ddg - (8*p + 2*x) * dg - 4*x*p*(g - i^2) + 8*n^2*k⁻¹^4*g) +
  k⁻¹^2 * (n^2*d - 12*n*t*g - 8*n*i*g + 4*n*(t*(i^2+w) - p*u) - 12*n*b*p) +
  k^2 * (n^2*f + 6*n*x*b + d*x^2 - 6*x*p + 2*w) +
  (2*n^2*(g-i^2) - 4*n*t*(1+d) + 4*n*i + 12*x*t*b - 2*pp)

theorem qForm_eq (y : ℕ → Germ) (hi : y 1 = (y 0)⁻¹) (ha : y 19 = 0) (hb : y 20 = 0) :
    eval y jet_Q2_0 =
      equation (y 0) (y 2) (y 4) (y 5) (y 12) (y 6) (y 13) (y 35) (y 26) (y 37)
        (dval y) (fval y) (Tilt.norm (y 5) (y 12)) (2 * (y 5 * y 6 + y 12 * y 13))
        (2 * (y 6 ^ 2 + y 5 * y 7 + (y 13 ^ 2 + y 12 * y 14))) := by
  rw [checked y qForm_check]
  simp only [qForm, Symbols.profile, scale, Form.sq, value, equation, dval, fval, Tilt.norm,
    hi, ha, hb]
  push_cast
  ring

end

end QS.ParticularAlg.Speed
