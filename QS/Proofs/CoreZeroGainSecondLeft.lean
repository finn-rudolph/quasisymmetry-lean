module

public import QS.Proofs.CoreZeroGainAdvance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Second magnetic derivative of the transverse Laplacian. Retain
the longitudinal parts of both first commutators on Du. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g h k : Field} {X : VF}

theorem Adjust.dirSum {Y} (s : r.frame.Smooth Y) (a : r.Sm f) (b : r.Sm g)
    (u : r.Adjust (act Y f) h) (v : r.Adjust (act Y g) k) :
    r.Adjust (act Y (f+g)) (h+k) :=
  (u.add v).replace ((smAct s a).add (smAct s b)) (smAct s (f := f+g) (a.add b))
    (r.act_add Y a b).flip

theorem innerComm (s : r.frame.Smooth X) (p : r.Parallel (bracket r.b.B X)) :
    r.Adjust (act X (r.d (r.d (act X r.phi))))
      (act X (act X (r.d (r.d r.phi))) + 2*act X (act (bracket r.b.B X) (r.d r.phi))) := by
  have t := p.bracketB
  have a := smAct s r.basicU.second.sm
  have u := smAct p.sm r.ordDU.sm
  have v := smAct t.sm r.ordU.sm
  have e := Adjust.dirSum s a u (Adjust.refl _) (Adjust.refl _)
  have f := Adjust.dirSum s u v (Adjust.refl _) (Adjust.low (t.inside s))
  have k := Adjust.dirSum (f := act X (r.d (r.d r.phi))+act (bracket r.b.B X) (r.d r.phi)) (g := act (bracket r.b.B X) (r.d r.phi)+act (bracket r.b.B (bracket r.b.B X)) r.phi) s (a.add u) (u.add v) e f
  refine (k.eq (by ring)).replace ?_
    (smAct s (smAct r.frame.sB (smAct r.frame.sB (smAct s r.ordU.sm))))
    (eq_act (comm₂ s r.ordU.sm) X).flip
  exact smAct s ((a.add u).add (u.add v))

theorem outerComm (s : r.frame.Smooth X) (p : r.Parallel (bracket r.b.B X)) :
    r.Adjust (act (bracket r.b.B X) (r.d (act X r.phi)))
      (act X (act (bracket r.b.B X) (r.d r.phi))) := by
  have e := (Cong.turn r.mildDU p.sm s).adjust
  have a := smAct s r.ordDU.sm
  have b := smAct p.sm r.ordU.sm
  have k := Adjust.dirSum p.sm a b e (Adjust.low (p.inside p.sm))
  exact (k.eq (add_zero _)).replace (smAct p.sm (f := act X (r.d r.phi) +
    act (bracket r.b.B X) r.phi) (a.add b)) (smAct p.sm (smAct r.frame.sB
      (smAct s r.ordU.sm))) (eq_act (comm_eq r.frame.sB s r.ordU.sm) _).flip

theorem twiceSquare (s : r.frame.Smooth X) (p : r.Parallel (bracket r.b.B X)) :
    r.Adjust (r.d (r.d (act X (act X r.phi))))
      (act X (act X (r.d (r.d r.phi))) + 4*act X (act (bracket r.b.B X) (r.d r.phi))) := by
  have t := p.bracketB
  have e := outerComm s p
  have h := ((innerComm s p).add e).add (e.add (Adjust.low (t.outer s)))
  have b := r.frame.sB
  have a := smAct s r.ordU.sm
  have u := smAct p.sm (smAct b a)
  refine (h.eq (by ring)).replace ?_ (smAct b (smAct b (smAct s a))) (comm₂ s a).flip
  exact ((smAct s (smAct b (smAct b a))).add u).add (u.add (smAct t.sm a))

variable (r)

theorem secondLeft : r.Adjust (r.d (r.d (r.lap r.phi)))
    (r.lap (r.d (r.d r.phi)) + 4*r.corners (r.d r.phi)) := by
  have n := r.frame.sN
  have l := r.frame.sL
  have h := (twiceSquare n r.parN).sum₂ (twiceSquare l r.parL)
    (smAct n (smAct n r.ordU.sm)) (smAct l (smAct l r.ordU.sm))
  apply h.eq
  unfold lap corners x y BN BL
  rw [show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

end Run


end
end QS.CoreZero.Orbit
