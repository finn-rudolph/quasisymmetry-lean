module

public import QS.Proofs.CoreZeroGainSecondLeft
public import QS.Proofs.CoreZeroGainSecondRight
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Product rule for the transverse Laplacian modulo first
derivatives, including the derivatives of the normal force. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {a f g : Field} {X : VF}

theorem square_prod (t : r.frame.Smooth X) (s : r.Sm a) (p : r.Sm f) :
    r.same (act X (act X (a*f)))
      (a*act X (act X f) + act X a*act X f + (act X a*act X f+act X (act X a)*f)) :=
  (eq_act (r.act_mul X s p) X).chain
    ((r.act_add X (f := a*act X f) (g := act X a*f)
      (s.mul (smAct t p)) ((smAct t s).mul p)).chain
      ((r.act_mul _ s (smAct t p)).plus (r.act_mul _ (smAct t s) p)))

theorem Cong.square (t : r.frame.Smooth X) (s : r.Sm a) (p : r.Mild 1 f) :
    r.Cong 1 (act X (act X (a*f)))
      (a*act X (act X f) + 2*(act X a*act X f)) := by
  have u := smAct t s
  have d := smAct t p.sm
  have k := p.mul (smAct t u)
  have h := Cong.same (n := 1) (square_prod t s p.sm) (smAct t (smAct t (p.mul s).sm))
    (((s.mul (smAct t d)).add (u.mul d)).add ((u.mul d).add k.sm))
  exact h.trans (((Cong.refl _).add ((Cong.refl _).add (Cong.low k))).eq (by ring))

theorem lapProduct (s : r.Sm a) (p : r.Mild 1 f) :
    r.Cong 1 (r.lap (a*f)) (a*r.lap f + 2*(r.x a*r.x f+r.y a*r.y f)) := by
  apply ((Cong.square r.frame.sN s p).add (Cong.square r.frame.sL s p)).eq
  unfold lap x y
  rw [show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

theorem lapBasic (s : r.Sm a) (p : r.Mild 0 f) :
    r.Cong 1 (r.lap (a*f)) (a*r.lap f) := by
  have e := ((p.step r.frame.sN).mul (smAct r.frame.sN s)).add
    ((p.step r.frame.sL).mul (smAct r.frame.sL s))
  exact (lapProduct s (p.raise (by decide))).trans
    (((Cong.refl _).add (Cong.low (e.mul r.smTwo))).eq (add_zero _))

theorem lapAdd (p : r.Sm f) (q : r.Sm g) :
    r.same (r.lap (f+g)) (r.lap f + r.lap g) := by
  have t (Y) (s : r.frame.Smooth Y) := (eq_act (r.act_add Y p q) Y).chain
    (r.act_add Y (smAct s p) (smAct s q))
  intro z hz x hx
  have k := (t _ r.frame.sN).plus (t _ r.frame.sL)
  exact (k z hz hx).trans (add_add_add_comm _ _ _ _)

theorem lapSub (p : r.Sm f) (q : r.Sm g) :
    r.same (r.lap (f-g)) (r.lap f - r.lap g) := by
  have t (Y) (s : r.frame.Smooth Y) := (eq_act (r.act_sub Y p q) Y).chain
    (r.act_sub Y (smAct s p) (smAct s q))
  intro z hz x hx
  have k := (t _ r.frame.sN).plus (t _ r.frame.sL)
  exact (k z hz hx).trans ((add_sub_add_comm _ _ _ _).symm)

theorem same.lap (p : r.same f g) : r.same (r.lap f) (r.lap g) :=
  (eq_act (eq_act p _) _).plus (eq_act (eq_act p _) _)

end Run


end
end QS.CoreZero.Orbit
