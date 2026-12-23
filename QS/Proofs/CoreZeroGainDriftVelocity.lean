module

public import QS.Proofs.CoreZeroGainOpposite
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The first contribution to the third-order term is minus twice
the normal derivative of the pressure stress, times c. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {X Y : VF} {a : RF}

theorem velocityTerm (s : r.frame.Smooth X) (t : r.frame.Smooth Y)
    (p : r.Basic (r.dotV Y)) (q : r.Vanish a) :
    r.Opp 1 (r.d (fixed a * act X (r.dotV Y))) (fixed a * act X (act Y r.phi)) := by
  have b := r.frame.sB
  have h := p.toMild.step s
  have k := Cong.advect p (smAct t r.ordU.sm) (by
    rw [Match,sub_neg_eq_add]
    exact (r.basicRow t).eq (p.first.sm.add (smAct t r.ordU.sm)) (r.equationV t).flip) s
  rw [Cong,sub_neg_eq_add] at k
  have w : r.Opp 1 (fixed a*r.d (act X (r.dotV Y))) (fixed a*act X (act Y r.phi)) := by
    rw [Opp,← mul_add]; exact k.ord.fade q
  have u := w.left (h.ord.fade q.magnetic)
  exact u.eq (smAct b (h.mul (r.fixed_sm q.sm)).sm)
    ((r.fixed_sm q.sm).mul (smAct s (smAct t r.ordU.sm)))
    (r.act_mul _ (r.fixed_sm q.sm) h.sm).flip (same.self _ _)

variable (r)

theorem weakVS : r.Weak 1 r.velocitySum :=
  ((((r.ordV.act r.frame.sN).fade r.vanα).add
    ((r.ordW.act r.frame.sN).fade r.vanβ)).add
    ((r.ordV.act r.frame.sL).fade r.vanδ)).add
    ((r.ordW.act r.frame.sL).fade r.vanε)

theorem oppositeVS : r.Opp 1 (r.d r.velocitySum) (r.stress r.phi) := by
  have n : r.frame.Smooth r.N := r.frame.sN
  have l : r.frame.Smooth r.L := r.frame.sL
  have v : r.Basic (r.dotV r.N) := r.basicV
  have w : r.Basic (r.dotV r.L) := r.basicW
  have a := velocityTerm n n v r.vanα
  have b := velocityTerm n l w r.vanβ
  have c := velocityTerm l n v r.vanδ
  have d := velocityTerm l l w r.vanε
  have i := (r.ordV.act n).mul (r.fixed_sm r.sα)
  have j := (r.ordW.act n).mul (r.fixed_sm r.sβ)
  have k := (r.ordV.act l).mul (r.fixed_sm r.sδ)
  have m := (r.ordW.act l).mul (r.fixed_sm r.sε)
  have e := ((r.ordU.act n).act n).mul (r.fixed_sm r.sα)
  have f := ((r.ordU.act l).act n).mul (r.fixed_sm r.sβ)
  have g := ((r.ordU.act n).act l).mul (r.fixed_sm r.sδ)
  have h := ((r.ordU.act l).act l).mul (r.fixed_sm r.sε)
  exact ((a.dsum b i.sm j.sm e.sm f.sm).dsum c (i.add j).sm k.sm (e.add f).sm g.sm).dsum d
    ((i.add j).add k).sm m.sm ((e.add f).add g).sm h.sm

def highTerm := fixed r.c*r.x (r.stress r.phi)

theorem velocityHigh : r.Opp 2 (r.d (fixed r.c*r.x r.velocitySum)) r.highTerm := by
  have b := r.frame.sB
  have s := r.frame.sN
  have w := r.weakVS.dir s
  have k := (r.oppositeVS.dir (smAct b r.ordVS.sm) (r.ordStress r.ordU).sm s).left
    (r.weakVS.dir r.sBN)
  have u := k.eq (smAct b w.sm) (smAct s (r.ordStress r.ordU).sm)
    (comm_eq b s r.ordVS.sm).flip (same.self _ _)
  have p := (u.mul (r.fixed_sm r.sC)).left (w.mul (smAct b (r.fixed_sm r.sC)))
  exact p.eq (smAct b ((r.fixed_sm r.sC).mul w.sm))
    ((r.fixed_sm r.sC).mul (smAct s (r.ordStress r.ordU).sm))
    (r.act_mul _ (r.fixed_sm r.sC) w.sm).flip (same.self _ _)

end Run


end
end QS.CoreZero.Orbit
