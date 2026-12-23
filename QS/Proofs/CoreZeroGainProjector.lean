module

public import QS.Proofs.CoreZeroGainFirstSymbol
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The two spatial slots commute modulo controlled first derivatives.
Keep the longitudinal term when the inner field is Du. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g h k : Field} {X Y : VF}

theorem Cong.turn (p : r.Mild 0 f) (s : r.frame.Smooth X) (t : r.frame.Smooth Y) :
    r.Cong 1 (act X (act Y f)) (act Y (act X f)) :=
  (p.step (r.frame.sBracket s t)).eq
    ((smAct s (smAct t p.sm)).sub (smAct t (smAct s p.sm))) (commute s t p.sm).flip

theorem Cong.coef (p : r.Mild 1 f) (s : r.frame.Smooth X) (a : r.Sm g) :
    r.Cong 1 (act X (g*f)) (g*act X f) :=
  (Cong.refl _).deriv p a s

theorem project₂ (p : r.Basic f) (q : r.Mild 1 g) (e : r.Match (r.d f) g)
    (s : r.frame.Smooth X) (t : r.frame.Smooth Y) :
    r.Cong 1 (act X (act Y f))
      (fixed (r.timePart Y)*act X g + fixed (r.horizontal Y)*act X (r.x f) +
        fixed (r.verticalPart Y)*act X (r.y f)) := by
  have a := r.fixed_sm (r.sTime t)
  have b := r.fixed_sm (r.frame.prod t r.frame.sN)
  have c := r.fixed_sm (r.frame.prod t r.frame.sL)
  have v := p.toMild.step r.frame.sN
  have w := p.toMild.step r.frame.sL
  have m := (q.mul a).add (v.mul b)
  have u := (Cong.coef q s a).sum (Cong.coef v s b) (q.mul a).sm (v.mul b).sm s
  exact ((e.frame p t).le.dir s (smAct t p.sm) (m.add (w.mul c)).sm).trans
    (u.sum (Cong.coef w s c) m.sm (w.mul c).sm s)

theorem projectU (p : r.Basic f) (e : r.Basic (r.d f)) (s : r.frame.Smooth X)
    (t : r.frame.Smooth Y) :
    r.Cong 1 (act X (act Y f))
      (fixed (r.horizontal Y)*act X (r.x f)+fixed (r.verticalPart Y)*act X (r.y f)) := by
  have u := project₂ p e.asOne.toMild (Match.self r _ _) s t
  have a := Cong.low ((e.toMild.step s).mul (r.fixed_sm (r.sTime t)))
  exact u.trans (((a.add (Cong.refl _)).add (Cong.refl _)).eq (by rw [zero_add]))

theorem commSquare (p : r.Mild 0 f) (s : r.frame.Smooth X) :
    r.Cong 1 (r.d (act X (act X f)))
      (act X (act X (r.d f)) + 2*act X (act (bracket r.b.B X) f)) := by
  have b := r.frame.sB
  have t := r.frame.sBracket b s
  have d := smAct b p.sm
  have k := smAct t p.sm
  have a := comm_eq b s (smAct s p.sm)
  have j := (eq_act (comm_eq b s p.sm) X).chain (r.act_add X (smAct s d) k)
  have e := a.chain (j.plus (same.self _ _))
  have g := (smAct s (smAct s d)).add (smAct s k)
  refine (Cong.same e (smAct b (smAct s (smAct s p.sm))) (g.add (smAct t (smAct s p.sm)))).trans ?_
  exact ((Cong.refl _).add (Cong.turn p t s)).eq (by rw [show r.frame.b = r.b from rfl,Run.d]; ring)

variable (r)

def corners (f : Field) := r.x (act r.BN f)+r.y (act r.BL f)

theorem commLap (p : r.Mild 0 f) :
    r.Cong 1 (r.d (r.lap f)) (r.lap (r.d f)+2*r.corners f) := by
  have a := r.frame.sN
  have b := r.frame.sL
  have k := (commSquare p a).sum (commSquare p b) (smAct a (smAct a p.sm))
    (smAct b (smAct b p.sm)) r.frame.sB
  apply k.eq
  unfold corners lap x y BN BL
  rw [show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

end Run


end
end QS.CoreZero.Orbit
