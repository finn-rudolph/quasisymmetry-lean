module

public import QS.Proofs.AngularHOneVCoeff
public import QS.Proofs.AngularHOneVChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scale by the inverse pole order in the signed Laurent chart. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

open Normal Projective AngularHOne

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

theorem matchesProfile : Matches u.J u.I u.B u.params :=
  Matches.make (d := u.params.d) (j := u.j) (i := (z.c.I:ℂ)) (b := (z.c.j:ℂ)) u.J_sq

theorem accel_val (h : Path z) : (accel u.frame (u.D h)).val = c z^2*radialError z := by
  change 2*(δ z (a z)+u.L*a z)-principalA (x z) 1 (a z) = _
  rw [u.da h,sub_add_cancel,ac,xc,radialError,div_eq_inv_mul,← inv_pow]
  conv_lhs => rhs; arg 2; rw [← u.cp]
  rw [c,principalA,principalA]; ring

theorem sca_val (h : Path z) : (sca u.frame (u.D h) u.J u.I u.P).val =
    -u.i*(c z^2*sLow z) := by
  change -u.i*spinCoeff u.frame.x.val 1 (-u.J*u.frame.t).val u.frame.a.val
    (u.J*u.frame.b).val (accel u.frame (u.D h)).val u.frame.l.val u.I.val u.P.val = _
  rw [u.x_val,u.t_val,u.a_val,u.b_val,u.accel_val h,u.r_val h.toCorrect,u.I_val,u.P_val]
  conv_lhs => rhs; arg 2; rw [← u.cp]
  unfold spinCoeff sLow
  ring

theorem sla_val : (sla u.frame u.J u.I u.B).val = -u.i*(c z^3*cThree z) := by
  change -u.i*cRem u.frame.x.val 1 (-u.J*u.frame.t).val u.frame.a.val
    (u.J*u.frame.b).val u.I.val u.B.val = _
  rw [u.x_val,u.t_val,u.a_val,u.b_val,u.I_val,u.B_val]
  conv_lhs => rhs; arg 2; rw [← u.cp]
  unfold cThree cRem
  ring

theorem mca_val (h : Path z) : (mca u.frame (u.D h) u.J u.I u.P).val =
    c z^3*M.five z := by
  change magCoeff u.frame.x.val 1 (-u.J*u.frame.t).val u.frame.a.val
    (u.J*u.frame.b).val (u.J*u.frame.s).val (accel u.frame (u.D h)).val
    u.frame.l.val u.I.val u.P.val = _
  rw [u.x_val,u.t_val,u.a_val,u.b_val,u.s_val,u.accel_val h,u.r_val h.toCorrect,u.I_val,u.P_val]
  conv_lhs => arg 2; rw [← u.cp]
  unfold magCoeff M.five
  ring

theorem mla_val (h : Path z) : u.frame.l.val*(mla u.frame (u.D h) u.J u.I u.B).val =
    c z^4*mFour z := by
  change u.frame.l.val*mRem u.frame.x.val 1 (-u.J*u.frame.t).val u.frame.a.val
    (u.J*u.frame.b).val (u.frame.H (u.D h)).val (u.J*u.frame.N).val u.I.val u.B.val = _
  rw [u.x_val,u.t_val,u.a_val,u.b_val,u.H_val h,u.N_val,u.I_val,u.B_val,u.r_val h.toCorrect]
  conv_lhs => rhs; arg 2; rw [← u.cp]
  unfold mFour mRem
  ring

end
end QS.RankTransverse.V.Fast.Angle.Signed
