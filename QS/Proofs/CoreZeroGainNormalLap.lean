module

public import QS.Proofs.CoreZeroGainAxisTerms
public import QS.Proofs.CoreZeroGainAcceleration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The normal derivative of the first Laplacian equation.
Subtract the order-three part exactly before projecting. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g h : Field} {X Y : VF}

namespace AxisTerms

theorem normalLap (p : r.AxisTerms) : r.Adjust (r.lap (r.x r.phi)) (r.x (r.lap r.phi)) := by
  have l := r.frame.sL
  have n := r.frame.sN
  have a := smAct l r.ordU.sm
  have b := smAct n r.ordU.sm
  have k := comm_eq l n r.ordU.sm
  have s := p.twist.sm
  have u := (eq_act k _).chain (r.act_add r.L (smAct n a) (smAct s r.ordU.sm))
  have d := (comm_eq l n a).plus (same.self r (act r.L (act (bracket r.L r.N) r.phi)))
  have t := (same.self r (r.x (r.x (r.x r.phi)))).plus (u.chain d)
  have w := (r.act_add r.N (smAct n b) (smAct l a))
  have z := smAct n (smAct n b)
  have j := smAct n (smAct l a)
  have e := smAct s a
  have m := smAct l (smAct s r.ordU.sm)
  have v := Cong.same (n := 1) w (smAct n (r.smLap r.ordU.sm)) (z.add j)
  have q := Cong.same (n := 1) t (r.smLap b) (z.add ((j.add e).add m))
  apply q.adjust.trans
  have h := (Adjust.refl (r.x (r.x (r.x r.phi)))).add (((Adjust.refl (r.x (r.y (r.y r.phi)))).add (Adjust.low (p.twist.outer l))).add
    (Adjust.low (p.twist.inside l)))
  exact (h.eq (by rw [add_zero,add_zero]; rfl)).trans v.symm.adjust

theorem extra (p : r.AxisTerms) : r.Adjust
    (r.x (fixed r.c)*r.x (r.x r.phi)+r.y (fixed r.c)*r.y (r.x r.phi)) (3*r.leading) := by
  have e := p.gradN.xx.add p.gradL.yx
  change r.Offset ((r.x (fixed r.c)-3*fixed r.pivot)*r.x (r.x r.phi)+
    r.y (fixed r.c)*r.y (r.x r.phi)) at e
  unfold Adjust leading
  convert e using 1
  ring

theorem lapForce (p : r.AxisTerms) :
    r.Adjust (r.lap (fixed r.c*r.x r.phi))
      (fixed r.c*(-2*r.x r.velocitySum + r.slope₄ + fixed r.SZ*r.x (r.x r.psi)) +
        2*(3*r.leading)) :=
  (lapProduct (r.fixed_sm r.sC) (r.mildU.step r.frame.sN)).adjust.trans
    (((p.normalLap.trans r.xPrincipal.adjust).mul r.sC).add p.extra.two)

theorem lapDD (p : r.AxisTerms) :
    r.Adjust (r.lap (r.d (r.d r.phi)))
      (r.lap r.accel -
        (fixed r.c*(-2*r.x r.velocitySum + r.slope₄ + fixed r.SZ*r.x (r.x r.psi)) +
          2*(3*r.leading))) := by
  have a := (r.mildU.step r.frame.sN).mul (r.fixed_sm r.sC)
  have k := r.accel_eq.lap.chain (lapSub r.basicAccel.sm a.sm)
  have h := Cong.same (n := 1) k (r.smLap r.basicU.second.sm)
    ((r.smLap r.basicAccel.sm).sub (r.smLap a.sm))
  exact h.adjust.trans ((Adjust.refl _).sub p.lapForce)

end AxisTerms

end Run


end
end QS.CoreZero.Orbit
