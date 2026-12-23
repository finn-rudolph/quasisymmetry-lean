module

public import QS.Proofs.CoreZeroGainAdvance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Two derivatives of the transverse velocity terms. The small
quadratic terms act only on u. The leading velocity term is a
Hessian of Du, including its longitudinal pressure contribution. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {a : RF} {X Y : VF}

theorem Linear.weighted (p : r.Linear (f+g)) (h : r.Sm f) (k : r.Sm g)
    (s : r.frame.Smooth X) (q : r.Vanish a) :
    r.Adjust (fixed a*act X f) (-(fixed a*act X g)) := by
  have e := Cong.same (n := 1) (r.act_add X h k)
    (smAct s p.mild.sm) ((smAct s h).add (smAct s k))
  rw [Adjust,sub_neg_eq_add,← mul_add]
  exact (e.symm.adjust.mul q.sm).use (p.small s q)

theorem velocityAux (p : r.Basic f) (s : r.frame.Smooth X)
    (q : r.Vanish a) (u : r.Linear (r.d f)) :
    r.Adjust (fixed a*r.d (r.d (act X f))) (fixed a*act X (r.d (r.d f))) := by
  have b := r.frame.sB
  have t := r.frame.sBracket b s
  have c := u.small t q
  have v := p.toMild.step (r.frame.sBracket b t)
  have m := Offset.low (v.mul (r.fixed_sm q.sm))
  have k := Cong.same (n := 1) (comm₂ s p.sm) (smAct b (smAct b (smAct s p.sm)))
    (((smAct s p.second.sm).add (smAct t p.first.sm)).add ((smAct t p.first.sm).add v.sm))
  apply (k.adjust.mul q.sm).trans
  rw [mul_add,mul_add,mul_add]
  exact (((Adjust.refl _).add (Adjust.low c)).add ((Adjust.low c).add (Adjust.low m))).eq
    (by rw [add_zero,add_zero,add_zero])

theorem advanceV (s : r.frame.Smooth X) (t : r.frame.Smooth Y) (p : r.Basic (r.dotV Y))
    (q : r.Vanish a) :
    r.Advance (fixed a*act X (r.dotV Y)) (-(fixed a*act X (act Y (r.d r.phi)))) := by
  have b := r.frame.sB
  have u := r.linearDV t
  have h := p.toMild.step s
  have k := r.linearDDV t
  have v := (velocityAux p s q u).trans (k.weighted p.second.sm (smAct t r.ordDU.sm) s q)
  have e := (Cong.advect p (smAct t r.ordU.sm) (by
    rw [Match,sub_neg_eq_add]
    exact (r.basicRow t).eq (p.first.sm.add (smAct t r.ordU.sm)) (r.equationV t).flip) s)
  have m := (e.adjust.mul q.magnetic.sm).use (by
    rw [mul_neg,← zero_sub]
    exact (Offset.low r.mildZero).sub (q.magnetic.hessian s t))
  have w : r.Advance (act X (r.dotV Y)) (r.d (r.d (act X (r.dotV Y)))) :=
    ⟨h,Adjust.refl _⟩
  exact ⟨(w.mul q.sm m).mild,(w.mul q.sm m).step.trans v⟩

theorem advanceVS (r : Run) : r.Advance r.velocitySum (-r.stress (r.d r.phi)) := by
  have n := r.frame.sN
  have l := r.frame.sL
  have v : r.Basic (r.dotV r.frame.N) := r.basicV
  have w : r.Basic (r.dotV r.frame.L) := r.basicW
  have e := (((advanceV n n v r.vanα).add (advanceV n l w r.vanβ)).add
    (advanceV l n v r.vanδ)).add (advanceV l l w r.vanε)
  apply e.eq
  unfold stress x y
  rw [show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl]
  ring

end Run


end
end QS.CoreZero.Orbit
