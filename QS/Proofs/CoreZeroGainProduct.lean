module

public import QS.Proofs.CoreZeroGainCong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Rules for obtaining the full first-order principal part,
including the derivatives on u and z. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g h k a : Field} {X : VF}

theorem same.flip (e : r.same f g) : r.same g f := fun _ hz => (e _ hz).symm

theorem basicZero (r : Run) : r.Basic 0 := by
  simpa only [sub_self] using r.basicU.sub r.basicU

theorem Match.replace (e : r.Match f g) (s : r.Sm h) (v : r.same f h) : r.Match h g := by
  have t : r.Sm g := by
    have a := s.sub (Mild.sm (Basic.toStrong e).toMild)
    exact a.congr fun p hp => by
      change g p.1 p.2 = h p.1 p.2 - (f p.1 p.2 - g p.1 p.2)
      rw [← v p.1 hp.1 hp.2,sub_sub_cancel]
  exact e.change s t v (fun _ _ _ _ => rfl)

theorem Match.prod (e : r.Match (act X f) g) (p : r.Basic f) (t : r.Sm a)
    (s : r.frame.Smooth X) : r.Match (act X (a*f)) (a*g) := by
  have d := (e.mul t).add (Match.low (p.mul (smAct s t)))
  exact (d.eq (add_zero _)).replace (smAct s (f := a*f) (t.mul p.sm))
    (r.act_mul X t p.sm).flip

theorem Match.sum (e : r.Match (act X f) g) (d : r.Match (act X h) k)
    (p : r.Sm f) (q : r.Sm h) (s : r.frame.Smooth X) :
    r.Match (act X (f+h)) (g+k) :=
  (e.add d).replace (smAct s (f := f+h) (p.add q)) (r.act_add X p q).flip

theorem Match.self (r : Run) (X : VF) (f : Field) :
    r.Match (act X f) (act X f) := by
  rw [Match,sub_self]; exact r.basicZero

theorem Match.prod₂ (e : r.Match (r.d (r.d f)) g) (p : r.Basic f)
    (k : r.Basic (r.d f)) (t : r.Sm a) :
    r.Match (r.d (r.d (a*f))) (a*g) := by
  have m := e.prod k t r.frame.sB
  have b := p.dmul k (smAct r.frame.sB t)
  have v := m.sum (Match.low b) (t.mul k.sm) ((smAct r.frame.sB t).mul p.sm) r.frame.sB
  exact (v.eq (add_zero _)).replace (smAct r.frame.sB
    (smAct r.frame.sB (f := a*f) (t.mul p.sm))) (eq_act (r.act_mul _ t p.sm) _).flip

theorem Match.sum₂ (e : r.Match (r.d (r.d f)) g) (d : r.Match (r.d (r.d h)) k)
    (p : r.Sm f) (q : r.Sm h) : r.Match (r.d (r.d (f+h))) (g+k) :=
  (e.sum d (smAct r.frame.sB p) (smAct r.frame.sB q) r.frame.sB).replace
    (smAct r.frame.sB (smAct r.frame.sB (f := f+h) (p.add q)))
    (eq_act (r.act_add _ p q) _).flip

variable (r)

theorem matchV : r.Match (r.d r.chi) (-r.x r.phi) := by
  rw [Match,sub_neg_eq_add]
  exact (r.basicRow r.frame.sN).eq ((smAct r.frame.sB r.ordV.sm).add
    (smAct r.frame.sN r.ordU.sm)) (r.equationV r.frame.sN).flip

theorem matchW : r.Match (r.d r.eta) (-r.y r.phi) := by
  rw [Match,sub_neg_eq_add]
  exact (r.basicRow r.frame.sL).eq ((smAct r.frame.sB r.ordW.sm).add
    (smAct r.frame.sL r.ordU.sm)) (r.equationV r.frame.sL).flip

theorem matchDU : r.Match (r.d (r.d r.phi)) (fixed r.c*(-r.x r.phi)) := by
  have e := r.matchV.prod r.basicV (r.fixed_sm r.sC) r.frame.sB
  have p := r.basicV.mul (r.fixed_sm r.sC)
  have a := r.basicU.mul (r.fixed_sm r.sA₁)
  have b := r.basicZ.mul (r.fixed_sm r.sA₂)
  have t := e.sum (Match.low (r.basicU.dmul r.basicDU (r.fixed_sm r.sA₁))) p.sm a.sm r.frame.sB
  have u := t.sum (Match.low (r.basicZ.dmul r.basicDZ (r.fixed_sm r.sA₂)))
    (p.add a).sm b.sm r.frame.sB
  exact (u.eq (by rw [add_zero,add_zero])).replace (smAct r.frame.sB r.ordDU.sm)
    (eq_act r.equationU _).flip

theorem matchDZ : r.Match (r.d (r.d r.psi)) (-r.y r.phi) := by
  have a := r.basicU.mul (r.fixed_sm r.sB₁)
  have b := r.basicZ.mul (r.fixed_sm r.sB₂)
  have t := r.matchW.sum (Match.low (r.basicU.dmul r.basicDU (r.fixed_sm r.sB₁)))
    r.ordW.sm a.sm r.frame.sB
  have u := t.sum (Match.low (r.basicZ.dmul r.basicDZ (r.fixed_sm r.sB₂)))
    (r.basicW.add a).sm b.sm r.frame.sB
  exact (u.eq (by rw [add_zero,add_zero])).replace (smAct r.frame.sB r.ordDZ.sm)
    (eq_act r.equationZ _).flip

end Run


end
end QS.CoreZero.Orbit
