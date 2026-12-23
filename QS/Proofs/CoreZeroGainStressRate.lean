module

public import QS.Proofs.CoreZeroGainDriftVelocity
public import QS.Proofs.CoreZeroGainStressOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Pair the magnetic derivative of the stress with the normal
derivative of the pressure stress. Terms involving derivatives of the
coefficients have no order-three part. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {a : RF} {X Y : VF}

theorem weakHessian (s : r.frame.Smooth X) (t : r.frame.Smooth Y) :
    r.Weak 2 (act X (act Y r.phi)) := ((r.paidU.dir t).dir s).weak

theorem stressTerm (s : r.frame.Smooth X) (t : r.frame.Smooth Y) (q : r.Vanish a) :
    r.Opp 2 (r.d (fixed a*act X (act Y (r.d r.phi))))
      (fixed r.c*r.x (fixed a*act X (act Y r.phi))) := by
  let v := act X (act Y (r.d r.phi))
  let w := act X (act Y r.phi)
  have b := r.frame.sB
  have l := r.frame.sN
  have u := r.fixed_sm q.sm
  have c := r.fixed_sm r.sC
  have i : r.Order 2 v := (r.ordDU.act t).act s
  have j : r.Weak 2 w := weakHessian s t
  have m : r.Opp 2 (fixed a*r.d v) (fixed r.c*(fixed a*r.x w)) := by
    rw [Opp,mul_left_comm (fixed r.c),← mul_add]
    exact (stressOrder s t).fade q
  have k := (m.left (i.fade q.magnetic)).right ((j.mul (smAct l u)).mul c)
  refine k.eq (smAct b (i.mul u).sm) (c.mul (smAct l (j.mul u).sm))
    (r.act_mul _ u i.sm).flip ?_
  rw [← mul_add]
  exact (r.act_mul r.N u j.sm).flip.times _

theorem stressHigh (r : Run) :
    r.Opp 2 (r.d (r.stress (r.d r.phi))) r.highTerm := by
  have n : r.frame.Smooth r.N := r.frame.sN
  have l : r.frame.Smooth r.L := r.frame.sL
  have a := stressTerm n n r.vanα
  have b := stressTerm n l r.vanβ
  have c := stressTerm l n r.vanδ
  have d := stressTerm l l r.vanε
  have i := ((r.ordDU.act n).act n).mul (r.fixed_sm r.sα)
  have j := ((r.ordDU.act l).act n).mul (r.fixed_sm r.sβ)
  have k := ((r.ordDU.act n).act l).mul (r.fixed_sm r.sδ)
  have m := ((r.ordDU.act l).act l).mul (r.fixed_sm r.sε)
  have e := ((r.ordU.act n).act n).mul (r.fixed_sm r.sα)
  have f := ((r.ordU.act l).act n).mul (r.fixed_sm r.sβ)
  have g := ((r.ordU.act n).act l).mul (r.fixed_sm r.sδ)
  have h := ((r.ordU.act l).act l).mul (r.fixed_sm r.sε)
  have w := r.fixed_sm r.sC
  exact ((a.combine b i.sm j.sm e.sm f.sm w).combine c (i.add j).sm k.sm
    (e.add f).sm g.sm w).combine d ((i.add j).add k).sm m.sm ((e.add f).add g).sm h.sm w

end Run


end
end QS.CoreZero.Orbit
