module

public import QS.Proofs.CoreZeroGainPrincipal
public import QS.Proofs.CoreZeroGainChain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Differentiation of the right side of the first Laplacian equation.
Terms where D hits a coefficient have order at most one. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g a : Field} {X Y : VF}

theorem Match.le : r.Match f g → r.Cong 0 f g := fun e => (Basic.toStrong e).toMild

theorem Cong.negdir (e : r.Match f (-g)) (p : r.Sm f) (q : r.Sm g)
    (s : r.frame.Smooth X) : r.Cong 1 (act X f) (-act X g) := by
  rw [Match,sub_neg_eq_add] at e
  rw [Cong,sub_neg_eq_add]
  exact (e.toMild.step s).eq ((smAct s p).add (smAct s q)) (r.act_add X p q)

theorem Cong.advect (p : r.Basic f) (q : r.Sm g) (d : r.Match (r.d f) (-g))
    (s : r.frame.Smooth X) : r.Cong 1 (r.d (act X f)) (-act X g) := by
  have b := r.frame.sB
  have k := (Cong.negdir d (smAct b p.sm) q s).add
    (Cong.low (p.toMild.step (r.frame.sBracket b s)))
  exact (k.eq (add_zero _)).replace
    ((smAct s (smAct b p.sm)).add (smAct (r.frame.sBracket b s) p.sm))
    (smAct b (smAct s p.sm)) (comm_eq b s p.sm).flip

theorem smNegTwo (r : Run) : r.Sm (-2:Field) := contDiffOn_const (c := (-2:ℝ))
theorem smTwo (r : Run) : r.Sm (2:Field) := contDiffOn_const (c := (2:ℝ))

variable (r)

def stress (f : Field) := fixed r.α*r.x (r.x f) + fixed r.β*r.x (r.y f) +
  fixed r.δ*r.y (r.x f) + fixed r.ε*r.y (r.y f)

theorem mildVS : r.Mild 1 r.velocitySum :=
  ((((r.mildV.step r.frame.sN).mul (r.fixed_sm r.sα)).add
    ((r.mildW.step r.frame.sN).mul (r.fixed_sm r.sβ))).add
    ((r.mildV.step r.frame.sL).mul (r.fixed_sm r.sδ))).add
    ((r.mildW.step r.frame.sL).mul (r.fixed_sm r.sε))

theorem dVS : r.Cong 1 (r.d r.velocitySum) (-r.stress r.phi) := by
  have b := r.frame.sB
  have n := r.frame.sN
  have l := r.frame.sL
  have u := smAct n r.ordU.sm
  have z := smAct l r.ordU.sm
  have a := (Cong.advect r.basicV u r.matchV n).deriv (r.mildV.step n) (r.fixed_sm r.sα) b
  have e := (Cong.advect r.basicW z r.matchW n).deriv (r.mildW.step n) (r.fixed_sm r.sβ) b
  have p := (Cong.advect r.basicV u r.matchV l).deriv (r.mildV.step l) (r.fixed_sm r.sδ) b
  have q := (Cong.advect r.basicW z r.matchW l).deriv (r.mildW.step l) (r.fixed_sm r.sε) b
  have i := (r.mildV.step n).mul (r.fixed_sm r.sα)
  have j := (r.mildW.step n).mul (r.fixed_sm r.sβ)
  have k := (r.mildV.step l).mul (r.fixed_sm r.sδ)
  have m := (r.mildW.step l).mul (r.fixed_sm r.sε)
  apply (((a.sum e i.sm j.sm b).sum p (i.add j).sm k.sm b).sum q
    ((i.add j).add k).sm m.sm b).eq
  simp only [stress,x,y,show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl,
    mul_neg,neg_add_rev]
  ring

theorem dLapR : r.Cong 1 (r.d (r.lap r.phi)) (2*r.stress r.phi) := by
  have b := r.frame.sB
  have a := (r.mildU.transport r.mildDU r.frame.sN).mul (r.fixed_sm r.sSX)
  have e := (r.mildU.transport r.mildDU r.frame.sL).mul (r.fixed_sm r.sSY)
  have q := (r.mildZ.transport r.mildDZ r.frame.sN).mul (r.fixed_sm r.sSZ)
  have w := r.mildVS.mul r.smNegTwo
  have p := (r.dVS.deriv r.mildVS r.smNegTwo b).sum (Cong.low a.first) w.sm a.sm b
  have u := (p.sum (Cong.low e.first) (w.add a.toMild).sm e.sm b).sum (Cong.low q.first)
    ((w.add a.toMild).add e.toMild).sm q.sm b
  have h : r.Cong 1 (r.d (r.lap r.phi)) (r.d r.principal) :=
    (r.matchPrincipal.first r.lapU.sm r.ordPrincipal.sm).toMild
  exact h.trans (u.eq (by ring))

end Run


end
end QS.CoreZero.Orbit
