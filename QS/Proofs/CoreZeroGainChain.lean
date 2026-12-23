module

public import QS.Proofs.CoreZeroGainProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Commutation and product rules for the magnetic derivative,
keeping terms of order two. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g h k a : Field} {X Y : VF}

theorem same.chain (p : r.same f g) (q : r.same g h) : r.same f h :=
  fun _ hz _ hx => (p _ hz hx).trans (q _ hz hx)

theorem same.plus (p : r.same f g) (q : r.same h k) : r.same (f+h) (g+k) :=
  fun _ hz _ hx => congrArg₂ (·+·) (p _ hz hx) (q _ hz hx)

theorem same.minus (p : r.same f g) (q : r.same h k) : r.same (f-h) (g-k) :=
  fun _ hz _ hx => congrArg₂ (·-·) (p _ hz hx) (q _ hz hx)

theorem same.times (p : r.same f g) (a : Field) : r.same (a*f) (a*g) :=
  fun z hz x hx => congrArg (a z x * ·) (p z hz hx)

theorem same.self (r : Run) (f : Field) : r.same f f := fun _ _ _ _ => rfl

theorem comm_eq (s : r.frame.Smooth X) (t : r.frame.Smooth Y) (h : r.Sm f) :
    r.same (act X (act Y f)) (act Y (act X f) + act (bracket X Y) f) :=
  fun _ hz _ hx => sub_eq_iff_eq_add'.mp (commute s t h _ hz hx)

theorem comm₂ (s : r.frame.Smooth X) (p : r.Sm f) :
    r.same (r.d (r.d (act X f)))
      (act X (r.d (r.d f)) + act (bracket r.b.B X) (r.d f) +
        (act (bracket r.b.B X) (r.d f) + act (bracket r.b.B (bracket r.b.B X)) f)) := by
  have b := r.frame.sB
  have t := r.frame.sBracket b s
  exact (eq_act (comm_eq b s p) r.b.B).chain
    ((r.act_add r.b.B (smAct s (smAct b p)) (smAct t p)).chain
      ((comm_eq b s (smAct b p)).plus (comm_eq b t p)))

theorem prod₂ (s : r.Sm a) (p : r.Sm f) :
    r.same (r.d (r.d (a*f)))
      (a*r.d (r.d f) + r.d a*r.d f + (r.d a*r.d f+r.d (r.d a)*f)) := by
  have b := r.frame.sB
  exact (eq_act (r.act_mul r.b.B s p) r.b.B).chain
    ((r.act_add r.b.B (f := a*r.d f) (g := r.d a*f)
      (s.mul (smAct b p)) ((smAct b s).mul p)).chain
      ((r.act_mul _ s (smAct b p)).plus (r.act_mul _ (smAct b s) p)))

namespace Cong

theorem replace (e : r.Cong 1 f g) (s : r.Sm f) (t : r.Sm h) (v : r.same f h) :
    r.Cong 1 h g := (Cong.same v.flip t s).trans e

theorem deriv (e : r.Cong 1 (act X f) g) (p : r.Mild 1 f) (t : r.Sm a)
    (s : r.frame.Smooth X) : r.Cong 1 (act X (a*f)) (a*g) := by
  have d := (e.mul t).add (Cong.low (p.mul (smAct s t)))
  exact (d.eq (add_zero _)).replace
    ((t.mul (smAct s p.sm)).add ((smAct s t).mul p.sm))
    (smAct s (f := a*f) (t.mul p.sm)) (r.act_mul X t p.sm).flip

theorem sum (e : r.Cong 1 (act X f) g) (d : r.Cong 1 (act X h) k)
    (p : r.Sm f) (q : r.Sm h) (s : r.frame.Smooth X) :
    r.Cong 1 (act X (f+h)) (g+k) :=
  (e.add d).replace ((smAct s p).add (smAct s q)) (smAct s (f := f+h) (p.add q))
    (r.act_add X p q).flip

theorem sum₂ (e : r.Cong 1 (r.d (r.d f)) g) (d : r.Cong 1 (r.d (r.d h)) k)
    (p : r.Sm f) (q : r.Sm h) :
    r.Cong 1 (r.d (r.d (f+h))) (g+k) :=
  (e.sum d (smAct r.frame.sB p) (smAct r.frame.sB q) r.frame.sB).replace
    (smAct r.frame.sB (f := r.d f+r.d h) ((smAct r.frame.sB p).add (smAct r.frame.sB q)))
    (smAct r.frame.sB (smAct r.frame.sB (f := f+h) (p.add q)))
    (eq_act (r.act_add _ p q) _).flip

theorem jump (e : r.Cong 0 (r.d f) g) (p : r.Mild 0 f) (t : r.Sm g)
    (s : r.frame.Smooth X) :
    r.Cong 1 (r.d (act X f)) (act X g) := by
  have b := r.frame.sB
  have u := (e.dir s (smAct b p.sm) t).add (Cong.low (p.step (r.frame.sBracket b s)))
  exact (u.eq (add_zero _)).replace
    ((smAct s (smAct b p.sm)).add (smAct (r.frame.sBracket b s) p.sm))
    (smAct b (smAct s p.sm)) (comm_eq b s p.sm).flip

end Cong

end Run


end
end QS.CoreZero.Orbit
