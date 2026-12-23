module

public import QS.Proofs.CoreZeroGainVelocity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Second magnetic derivative of the first-order pressure equation.
Collect the first derivatives of u separately. Their principal terms
cancel against those coming from the normal derivative of that equation. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {X : VF} {a : RF}

theorem advanceU (s : r.frame.Smooth X) (t : r.frame.Smooth a) :
    r.Advance (fixed a*act X r.phi) (-(fixed r.c*(fixed a*act X (r.x r.phi)))) := by
  have u := Advance.transport r.mildU r.mildDU s t
  have h := r.mildU.step r.frame.sN
  have k := Cong.negdir (g := fixed r.c*r.x r.phi) (by rw [← mul_neg]; exact r.matchDU)
    r.basicU.second.sm (h.mul (r.fixed_sm r.sC)).sm s
  have z := Cong.coef h s (r.fixed_sm r.sC)
  have b := ((Cong.refl (r := r) (n := 1) 0).sub z).eq (zero_sub _)
  refine ⟨u.mild,u.step.trans ?_⟩
  exact (((k.trans (b.shift (zero_sub _))).adjust.mul t).eq (by rw [show r.frame.N = r.N from rfl,x]; ring))

theorem advanceZ : r.Advance (fixed r.SZ*r.x r.psi) 0 := by
  have p := Advance.transport r.mildZ r.mildDZ r.frame.sN r.sSZ
  have k := Cong.negdir r.matchDZ r.basicZ.second.sm (r.ordU.act r.frame.sL).sm r.frame.sN
  refine ⟨p.mild,p.step.trans ((k.adjust.mul r.sSZ).trans (Adjust.low ?_))⟩
  rw [mul_neg,← zero_sub]
  exact (Offset.low r.mildZero).sub r.vanSZ.xy

def slope₄ := fixed r.SX*r.x (r.x r.phi) + fixed r.SY*r.y (r.x r.phi)

theorem secondRight : r.Adjust (r.d (r.d (r.lap r.phi)))
    (2*r.stress (r.d r.phi) - fixed r.c*r.slope₄) := by
  have m := (r.matchPrincipal.next r.lapU.sm r.ordPrincipal.sm).adjust
  have k := ((r.advanceVS.twice.add (r.advanceU r.frame.sN r.sSX)).add
    (r.advanceU r.frame.sL r.sSY)).add r.advanceZ
  apply m.trans (k.step.eq ?_)
  unfold slope₄ x y
  rw [show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

theorem xPrincipal : r.Cong 1 (r.x (r.lap r.phi))
    (-2*r.x r.velocitySum + r.slope₄ + fixed r.SZ*r.x (r.x r.psi)) := by
  have n := r.frame.sN
  have l := r.frame.sL
  have a := (r.mildU.step n).mul (r.fixed_sm r.sSX)
  have b := (r.mildU.step l).mul (r.fixed_sm r.sSY)
  have c := (r.mildZ.step n).mul (r.fixed_sm r.sSZ)
  have v := r.mildVS.mul r.smNegTwo
  have i := (Cong.coef r.mildVS n r.smNegTwo).sum
    (Cong.coef (r.mildU.step n) n (r.fixed_sm r.sSX)) v.sm a.sm n
  have j := (i.sum (Cong.coef (r.mildU.step l) n (r.fixed_sm r.sSY)) (v.add a).sm b.sm n).sum
    (Cong.coef (r.mildZ.step n) n (r.fixed_sm r.sSZ)) ((v.add a).add b).sm c.sm n
  apply (r.matchPrincipal.le.dir n r.lapU.sm r.ordPrincipal.sm).trans
  have k : r.Cong 1 (r.x (r.y r.phi)) (r.y (r.x r.phi)) :=
    Cong.turn r.mildU n l
  exact j.trans ((((Cong.refl _).add (k.mul (r.fixed_sm r.sSY))).add (Cong.refl _)).eq
    (by unfold slope₄ x y; rw [show r.frame.N = r.N from rfl]; ring))

end Run


end
end QS.CoreZero.Orbit
