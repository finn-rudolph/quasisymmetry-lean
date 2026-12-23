module

public import QS.Lib.ClockCurveExclusionSpin
public import QS.Lib.ClockCurveExclusionShiftEval
public import QS.Lib.ActiveClockFieldForms
public import QS.Lib.ActiveClockFieldPacked
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A compact form of the original quadratic row. Group the terms
which differentiate G before any specializations. -/

@[expose] public section

namespace QS.ClockCurve.Low

open ActiveClock Cert RowLift

noncomputable section

open Form in
def compact : Form :=
  let K := sq (v 0)
  let H := sq (v 1)
  let n := v 2
  let x := v 4
  let p := v 5
  let dp := v 6
  let Y := v 12
  let dY := v 13
  let I := v 35
  let B := v 26
  let D := plus (times (num 2) (v 25)) (v 37)
  let δ := plus (v 27) (times (num (-1)) (v 25))
  let G := plus (sq p) (sq Y)
  let E := plus (prod [K,x,p]) (times n Y)
  let f := sum [times (sq n) (plus K H),times K (sq x)]
  let dG := times (num 2) (plus (times p dp) (times Y dY))
  let ddG := times (num 2) (sum [sq dp,times p (v 7),sq dY,times Y (v 14)])
  sum [
    times (sum [num 2,times (num (-1)) D,times (num 2) δ]) f,
    prod [plus (num (-3)) (times (num (-6)) δ),sq n,K],
    prod [sum [num (-6),times (num (-8)) δ,times (num 4) D],n,Y],
    times (num (-6)) E,prod [num 2,K,dp],times (num (-2)) (v 37),
    prod [num 4,n,I],prod [num (-8),H,n,I,G],
    times (sum [times (num (-2)) (sq n),prod [num 4,x,p],prod [num 4,H,n,Y]]) (sq I),
    times (sum [times (num 2) (sq n),prod [num 8,sq H,sq n],
      prod [num (-4),x,p],prod [num (-12),H,n,Y]]) G,
    times (plus (times (num (-2)) x) (times (num (-8)) p)) dG,
    times (num 4) ddG, prod [num 4,H,n,plus (times dp Y) (prod [num (-1),p,dY])],
    prod [num 2,p,v 19],prod [num 2,n,v 20],prod [num 6,K,n,x,B],
    prod [num (-12),H,n,p,B],prod [num 12,x,Y,B]]

theorem verified : Packed.check ⟨compact.code,compact.ok⟩ (Packed.raw jet_Q2_0) = true := by
  decide +kernel

theorem pilot (u : Curve) : Form.val (jetVars u.d u.s) compact = 0 := by
  have h := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  have he := Packed.check_eq (jetVars u.d u.s) verified
  have hc : compact.ok = true := ((Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp verified).1).1)
  exact (Form.eval_code _ _ hc).symm.trans (he.trans h.q2)

end

end QS.ClockCurve.Low
