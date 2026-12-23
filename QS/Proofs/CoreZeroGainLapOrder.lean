module

public import QS.Proofs.CoreZeroGainWeak
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A third spatial derivative in a derivative of Δu costs only
two jets, also after commuting arbitrary smooth directions. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {X Y : VF} {n : ℕ}

theorem same.transfer (e : r.same f g) (t : r.Sm f) (p : r.Order n g) : r.Order n f :=
  p.eq t e.flip

theorem Order.lap (p : r.Order n f) : r.Order (n+2) (r.lap f) :=
  ((p.act r.frame.sN).act r.frame.sN).add ((p.act r.frame.sL).act r.frame.sL)

theorem commuteThree {Z : VF} (p : r.Order 0 f) (s : r.frame.Smooth X)
    (w : r.frame.Smooth Z) (t : r.frame.Smooth Y) :
    r.Order 2 (act X (act Z (act Y f))-act Y (act X (act Z f))) := by
  have q := r.frame.sBracket s t
  have d := r.frame.sBracket w t
  have a := p.act w
  have b := smAct s a.sm
  have u := smAct t p.sm
  have e := (eq_act (comm_eq w t p.sm) X).chain
    (r.act_add X (smAct t a.sm) (smAct d p.sm))
  have k := e.chain ((comm_eq s t a.sm).plus (same.self r _))
  refine ((a.act q).add ((p.act d).act s)).eq ((smAct s (smAct w u)).sub (smAct t b)) ?_
  intro z hz x hx
  simp only [Pi.sub_apply]
  rw [k z hz hx]
  simp only [Pi.add_apply]
  ring

theorem lapDiff (p : r.Order 0 f) (s : r.frame.Smooth X) :
    r.Order 2 (r.lap (act X f)-act X (r.lap f)) := by
  have u := (p.act r.frame.sN).act r.frame.sN
  have v := (p.act r.frame.sL).act r.frame.sL
  have k := (commuteThree p r.frame.sN r.frame.sN s).add (commuteThree p r.frame.sL r.frame.sL s)
  refine k.eq ((r.smLap (smAct s p.sm)).sub (smAct s (r.smLap p.sm))) ?_
  intro z hz x hx
  unfold lap
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [r.act_add X (f := r.x (r.x f)) (g := r.y (r.y f)) u.sm v.sm z hz hx]
  simp only [Pi.add_apply,Run.x,y,show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

theorem lapDirU (s : r.frame.Smooth X) : r.Order 2 (r.lap (act X r.phi)) := by
  simpa only [sub_add_cancel] using (lapDiff r.ordU s).add (r.lapU.act s)

theorem rateLap (p : r.Order 0 f) (q : r.Order 0 (r.d f)) :
    r.Order 2 (r.d (r.lap f)) := by
  simpa only [d,show r.frame.b = r.b from rfl,sub_sub_cancel] using q.lap.sub (lapDiff p r.frame.sB)

theorem rateLapV (p : r.Order 0 f) (q : r.Order 0 (r.d f + act X r.phi))
    (s : r.frame.Smooth X) : r.Order 2 (r.d (r.lap f)) := by
  have t : r.Order 2 (r.lap (r.d f) + r.lap (act X r.phi)) :=
    q.lap.eq ((r.smLap (smAct r.frame.sB p.sm)).add (r.smLap (smAct s r.ordU.sm)))
      (lapAdd (smAct r.frame.sB p.sm) (smAct s r.ordU.sm))
  have h : r.Order 2 (r.lap (r.d f)) := by simpa only [add_sub_cancel_right] using t.sub (lapDirU s)
  simpa only [d,show r.frame.b = r.b from rfl,sub_sub_cancel] using h.sub (lapDiff p r.frame.sB)

end Run


end
end QS.CoreZero.Orbit
