module

public import QS.Proofs.CoreZeroGainWeakTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Commute the highest derivatives before estimating the result.
All derivatives of order three cancel here, including those with one
magnetic slot. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {X Y : VF} {n : ℕ}

theorem firstProduct (p : r.Order n f) (s : r.Sm g) (t : r.frame.Smooth X) :
    r.Order n (act X (g*f)-g*act X f) := by
  refine (p.mul (smAct t s)).eq ((smAct t (p.mul s).sm).sub (s.mul (smAct t p.sm))) ?_
  intro z hz x hx
  simp only [Pi.sub_apply,r.act_mul X s p.sm z hz hx,Pi.add_apply,add_sub_cancel_left]

theorem secondProduct (p : r.Order 1 f) (s : r.Sm g) (t : r.frame.Smooth X)
    (u : r.frame.Smooth Y) :
    r.Order 2 (act X (act Y (g*f))-g*act X (act Y f)) := by
  have m := firstProduct p s u
  have k : r.Order 2 (act X (act Y (g*f))-act X (g*act Y f)) :=
    (m.act t).eq ((smAct t (smAct u (p.mul s).sm)).sub
    (smAct t ((p.act u).mul s).sm))
    (r.act_sub _ (smAct u (p.mul s).sm) ((p.act u).mul s).sm)
  simpa only [sub_add_sub_cancel] using k.add (firstProduct (p.act u) s t)

theorem ddOrder (r : Run) :
    r.Order 0 (r.d (r.d r.phi)+fixed r.c*r.x r.phi) := by
  have a := r.accel_eq.plus (same.self r (fixed r.c*r.x r.phi))
  rw [sub_add_cancel] at a
  exact a.transfer (r.basicU.second.sm.add ((r.ordU.act r.frame.sN).mul (r.fixed_sm r.sC)).sm)
    r.basicAccel.ord

theorem dirTwo (p : r.Order 0 (f+g)) (s : r.Sm f) (t : r.Sm g) (u : r.frame.Smooth X)
    (v : r.frame.Smooth Y) :
    r.Order 2 (act X (act Y f)+act X (act Y g)) :=
  ((p.act v).act u).eq ((smAct u (smAct v s)).add (smAct u (smAct v t)))
    ((eq_act (r.act_add Y s t) X).chain (r.act_add X (smAct v s) (smAct v t)))

theorem stressOrder (s : r.frame.Smooth X) (t : r.frame.Smooth Y) :
    r.Order 2 (r.d (act X (act Y (r.d r.phi))) + fixed r.c*r.x (act X (act Y r.phi))) := by
  have b : r.frame.Smooth r.b.B := r.frame.sB
  have a : r.frame.Smooth r.N := r.frame.sN
  have h := r.ordU.act a
  have c := r.fixed_sm r.sC
  have p := dirTwo r.ddOrder r.basicU.second.sm (h.mul c).sm s t
  have q := p.sub (commuteThree r.ordDU s t b)
  have k := q.sub (secondProduct h c s t)
  have w := k.sub ((commuteThree r.ordU s t a).mul c)
  convert w using 1
  unfold x d
  ring

end Run


end
end QS.CoreZero.Orbit
