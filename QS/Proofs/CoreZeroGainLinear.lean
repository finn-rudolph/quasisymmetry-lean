module

public import QS.Proofs.CoreZeroGainParallel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! First derivatives of u, together with order-zero terms.
An extra spatial derivative with a vanishing coefficient changes
only the small diagonal correction. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Linear (r : Run) (f : Field) : Prop where
  mild : r.Mild 1 f
  small : ∀ {X a}, r.frame.Smooth X → r.Vanish a → r.Offset (fixed a*act X f)

variable {r : Run} {f g : Field} {X Y : VF} {a : RF}

namespace Linear

theorem eq (p : r.Linear f) (s : r.Sm g) (e : r.same f g) : r.Linear g := by
  refine ⟨p.mild.eq s e,fun {_ _} t q => ?_⟩
  exact (((Cong.same (eq_act e _).flip (smAct t s) (smAct t p.mild.sm)).adjust).mul q.sm).use
    (p.small t q)

theorem low (p : r.Mild 0 f) : r.Linear f :=
  ⟨p.raise (by decide),fun {_ _} s q => Offset.low ((p.step s).mul (r.fixed_sm q.sm))⟩

theorem grad (s : r.frame.Smooth X) : r.Linear (act X r.phi) :=
  ⟨r.mildU.step s,fun {_ _} t q => q.hessian t s⟩

theorem plus (p : r.Linear f) (q : r.Linear g) : r.Linear (f+g) := by
  refine ⟨p.mild.add q.mild,fun {X a} t b => ?_⟩
  have e := Cong.same (n := 1) (r.act_add X p.mild.sm q.mild.sm)
    (smAct t (p.mild.add q.mild).sm) ((smAct t p.mild.sm).add (smAct t q.mild.sm))
  apply (e.adjust.mul b.sm).use
  rw [mul_add]
  exact (p.small t b).add (q.small t b)

theorem sub (p : r.Linear f) (q : r.Linear g) : r.Linear (f-g) := by
  refine ⟨p.mild.sub q.mild,fun {X a} t b => ?_⟩
  have e := Cong.same (n := 1) (r.act_sub X p.mild.sm q.mild.sm)
    (smAct t (p.mild.sub q.mild).sm) ((smAct t p.mild.sm).sub (smAct t q.mild.sm))
  apply (e.adjust.mul b.sm).use
  rw [mul_sub]
  exact (p.small t b).sub (q.small t b)

theorem mul (p : r.Linear f) (t : r.frame.Smooth a) : r.Linear (fixed a*f) := by
  refine ⟨p.mild.mul (r.fixed_sm t),fun {_ _} u v => ?_⟩
  apply ((Cong.coef p.mild u (r.fixed_sm t)).adjust.mul v.sm).use
  rw [← mul_assoc]
  exact p.small u (v.right t)

theorem dmul (p : r.Mild 0 f) (q : r.Linear (r.d f)) (t : r.frame.Smooth a) :
    r.Linear (r.d (fixed a*f)) :=
  ((q.mul t).plus (low (p.mul (smAct r.frame.sB (r.fixed_sm t))))).eq
    (smAct r.frame.sB (p.mul (r.fixed_sm t)).sm) (r.act_mul _ (r.fixed_sm t) p.sm).flip

theorem dadd (p : r.Linear (r.d f)) (q : r.Linear (r.d g)) (s : r.Sm f) (t : r.Sm g) :
    r.Linear (r.d (f+g)) :=
  (p.plus q).eq (smAct r.frame.sB (f := f+g) (s.add t)) (r.act_add _ s t).flip

end Linear

variable (r)

theorem linearDV (s : r.frame.Smooth X) : r.Linear (r.d (r.dotV X)) :=
  ((Linear.low (r.mildRow s)).sub (Linear.grad s)).eq (r.strongDV s).sm (r.dv_eq s).flip

theorem linearRow (s : r.frame.Smooth X) : r.Linear (r.d (r.row X)) := by
  have b := r.sFlow r.frame.sT s
  have n := r.sFlow r.frame.sN s
  have l := r.sFlow r.frame.sL s
  have p := Linear.dmul r.basicT.toMild (Linear.low r.basicDT.toMild) b
  have q := Linear.dmul r.mildV (r.linearDV r.frame.sN) n
  have a := r.basicT.mul (r.fixed_sm b)
  have c := r.basicV.mul (r.fixed_sm n)
  exact (p.dadd q a.sm c.sm).dadd (Linear.dmul r.mildW (r.linearDV r.frame.sL) l)
    (a.add c).sm (r.basicW.mul (r.fixed_sm l)).sm

theorem linearDDV (s : r.frame.Smooth X) :
    r.Linear (r.d (r.d (r.dotV X))+act X (r.d r.phi)) := by
  have p := (r.linearRow s).sub (Linear.grad (r.frame.sBracket r.frame.sB s))
  have e := (eq_act (r.dv_eq s) r.b.B).chain
    (r.act_sub _ (r.ordRow s).sm (smAct s r.ordU.sm))
  refine p.eq ((r.strongDV s).first.sm.add (smAct s r.ordDU.sm)) ?_
  intro z hz x hx
  have a := e z hz hx
  have b := comm_eq r.frame.sB s r.ordU.sm z hz hx
  change r.d (r.d (r.dotV X)) z x = r.d (r.row X) z x - r.d (act X r.phi) z x at a
  change r.d (act X r.phi) z x = act X (r.d r.phi) z x +
    act (bracket r.b.B X) r.phi z x at b
  change r.d (r.row X) z x - act (bracket r.b.B X) r.phi z x =
    r.d (r.d (r.dotV X)) z x + act X (r.d r.phi) z x
  rw [a,b]; ring

end Run


end
end QS.CoreZero.Orbit
