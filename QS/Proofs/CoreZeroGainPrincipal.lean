module

public import QS.Proofs.CoreZeroGainCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The first-order part of the transverse Laplacian equation.
The lower remainder has two controlled magnetic derivatives. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def velocitySum := fixed r.α*r.x r.chi + fixed r.β*r.x r.eta +
  fixed r.δ*r.y r.chi + fixed r.ε*r.y r.eta

def principal := (-2:Field)*r.velocitySum + fixed r.SX*r.x r.phi +
  fixed r.SY*r.y r.phi + fixed r.SZ*r.x r.psi

theorem ordVS : r.Order 1 r.velocitySum :=
  ((((r.ordV.act r.frame.sN).mul (r.fixed_sm r.sα)).add
    ((r.ordW.act r.frame.sN).mul (r.fixed_sm r.sβ))).add
    ((r.ordV.act r.frame.sL).mul (r.fixed_sm r.sδ))).add
    ((r.ordW.act r.frame.sL).mul (r.fixed_sm r.sε))

theorem ordPrincipal : r.Order 1 r.principal :=
  ((((r.ordVS.mul (show r.Sm (fun _ _ => (-2:ℝ)) from contDiffOn_const)).add
    ((r.ordU.act r.frame.sN).mul (r.fixed_sm r.sSX))).add
    ((r.ordU.act r.frame.sL).mul (r.fixed_sm r.sSY))).add
    ((r.ordZ.act r.frame.sN).mul (r.fixed_sm r.sSZ)))

theorem matchPrincipal : r.Match (r.lap r.phi) r.principal := by
  have a := r.matchRow r.frame.sN
  have b := r.matchRow r.frame.sL
  have d := r.matchV.frame r.basicV r.sBN
  have e := r.matchW.frame r.basicW r.sBL
  have t := (((a.add b).add d).add e).sub r.matchSource
  apply t.change r.lapU.sm r.ordPrincipal.sm r.fourth_eq.flip
  intro z _ x hx
  have k := r.jointN hx
  have l := r.jointL hx
  have p := r.jointNL hx
  have q := r.jointLN hx
  simp only [principal,velocitySum,SX,SY,SZ,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,
    Pi.mul_apply,fixed,show r.frame.N = r.N from rfl,show r.frame.L = r.L from rfl,r.noTL hx,Pi.ofNat_apply]
  rw [show act r.N = r.x from rfl,show act r.L = r.y from rfl,
    eq_sub_of_add_eq k,eq_sub_of_add_eq l,eq_sub_of_add_eq p,eq_sub_of_add_eq q]
  ring

end Run


end
end QS.CoreZero.Orbit
