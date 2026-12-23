module

public import QS.Proofs.CoreZeroGainDriftVelocity
import QS.Proofs.CoreZeroGainStressRate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The diagonal term under one further derivative. Its order-two
velocity part is the normal Hessian of v with coefficient c times
the pressure pivot. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {a : RF} {X Y : VF}

theorem dirOrder (p : r.Order 0 f) (q : r.Order 0 (r.d f)) (s : r.frame.Smooth X)
    (t : r.frame.Smooth Y) : r.Order 2 (r.d (act X (act Y f))) := by
  have b : r.frame.Smooth r.b.B := r.frame.sB
  have k := ((q.act t).act s).sub (commuteThree p s t b)
  simpa only [d,sub_sub_cancel] using k

theorem fadedDir (p : r.Order 0 f) (q : r.Order 0 (r.d f)) (s : r.frame.Smooth X)
    (t : r.frame.Smooth Y) (h : r.Vanish a) :
    r.Weak 2 (r.d (fixed a*act X (act Y f))) :=
  Weak.fading ((p.act t).act s) (dirOrder p q s t) h

theorem dXX : r.Weak 2 (r.d (r.x (r.x r.phi))-r.x (r.x (r.d r.phi))) := by
  have b := r.frame.sB
  have n := r.frame.sN
  have p := smAct n r.ordU.sm
  have k := (comm_eq b n p).chain
    (((eq_act (comm_eq b n r.ordU.sm) r.N).chain
      (r.act_add r.N (smAct n r.ordDU.sm) (smAct r.sBN r.ordU.sm))).plus (same.self _ _))
  have u := (weakHessian n r.sBN).add (weakHessian r.sBN n)
  refine u.eq ((smAct b (smAct n p)).sub (smAct n (smAct n r.ordDU.sm))) ?_
  intro z hz x hx
  change _ = act r.frame.b.B (act r.frame.N (act r.frame.N r.phi)) z x -
    act r.N (act r.N (r.d r.phi)) z x
  rw [k z hz hx]
  simp only [Pi.add_apply,d,BN,show r.frame.b = r.b from rfl,show r.frame.N = r.N from rfl]
  ring

theorem XXmul (p : r.Mild 0 f) (s : r.frame.Smooth a) :
    r.Cong 1 (r.x (r.x (fixed a*f))) (fixed a*r.x (r.x f)) := by
  have n := r.frame.sN
  have t := r.fixed_sm s
  have k : r.Cong 0 (r.x (fixed a*f)) (fixed a*r.x f) := by
    have v := p.mul (smAct n t)
    refine v.eq ((smAct n (p.mul t).sm).sub (p.step n |>.mul t).sm) ?_
    intro z hz x hx
    change _ = act r.N (fixed a*f) z x - _
    rw [r.act_mul r.N t p.sm z hz hx]
    exact (add_sub_cancel_left _ _).symm
  exact (k.dir n (p.mul t |>.step n).sm (p.step n |>.mul t).sm).trans
    (Cong.coef (p.step n) n t)

theorem XXadd (p : r.Sm f) (q : r.Sm g) :
    r.same (r.x (r.x (f+g))) (r.x (r.x f)+r.x (r.x g)) :=
  (eq_act (r.act_add _ p q) _).chain (r.act_add _ (smAct r.frame.sN p) (smAct r.frame.sN q))

variable (r)

theorem weakXX : r.Weak 2 (r.x (r.x (r.d r.phi))-fixed r.c*r.x (r.x r.chi)) := by
  have n := r.frame.sN
  have a := r.basicV.mul (r.fixed_sm r.sC)
  have b := r.basicU.mul (r.fixed_sm r.sA₁)
  have c := r.basicZ.mul (r.fixed_sm r.sA₂)
  have e := (eq_act (eq_act r.equationU r.N) r.N).chain
    ((XXadd (a.add b).sm c.sm).chain ((XXadd a.sm b.sm).plus (same.self _ _)))
  have p := (XXmul r.mildV r.sC).weak
  have q := (XXmul r.mildU r.sA₁).extend ((weakHessian n n).mul (r.fixed_sm r.sA₁))
  have t := (XXmul r.mildZ r.sA₂).extend (((r.ordZ.act n).act n).fade r.vanA₂)
  refine ((p.add q).add t).eq ((smAct n (smAct n r.ordDU.sm)).sub
    (((r.ordV.act n).act n).mul (r.fixed_sm r.sC)).sm) ?_
  intro z hz x hx
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [show r.x (r.x (r.d r.phi)) z x = _ from e z hz hx]
  simp only [Pi.add_apply]
  ring

end Run


end
end QS.CoreZero.Orbit
