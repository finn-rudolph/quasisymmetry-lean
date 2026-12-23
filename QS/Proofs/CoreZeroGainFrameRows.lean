module

public import QS.Proofs.CoreZeroGainProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Principal derivatives of the longitudinal divergence, the two
velocity transports and their commutators. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def sourceX := r.speed⁻¹*(r.p₁*r.c)+divergence r.N
def sourceY := r.speed⁻¹*r.p₂+divergence r.L

theorem sSourceX : r.frame.Smooth r.sourceX :=
  ((r.frame.sSpeed.inv (fun _ h => r.frame.speed_ne h)).mul (r.sP₁.mul r.sC)).add
    (r.smDiv r.frame.sN)

theorem sSourceY : r.frame.Smooth r.sourceY :=
  ((r.frame.sSpeed.inv (fun _ h => r.frame.speed_ne h)).mul r.sP₂).add (r.smDiv r.frame.sL)

theorem matchDT : r.Match (r.d (r.d r.tang))
    (fixed r.p₁*(fixed r.c*(-r.x r.phi))+fixed r.p₂*(-r.y r.phi)) :=
  (r.matchDU.prod₂ r.basicU r.basicDU (r.fixed_sm r.sP₁)).sum₂
    (r.matchDZ.prod₂ r.basicZ r.basicDZ (r.fixed_sm r.sP₂))
    (r.basicU.mul (r.fixed_sm r.sP₁)).sm (r.basicZ.mul (r.fixed_sm r.sP₂)).sm

theorem matchSource : r.Match (r.d r.sourceV)
    (fixed r.sourceX*r.x r.phi + fixed r.sourceY*r.y r.phi) := by
  have b := r.frame.sB
  have t := r.fixed_sm (r.frame.sSpeed.inv fun _ h => r.frame.speed_ne h)
  have p := r.fixed_sm (r.smDiv r.frame.sT)
  have q := r.fixed_sm (r.smDiv r.frame.sN)
  have s := r.fixed_sm (r.smDiv r.frame.sL)
  have e := (r.matchDT.prod r.basicDT t b).sum
    (Match.low (r.basicT.dmul r.basicDT p)) (r.basicDT.mul t).sm (r.basicT.mul p).sm b
  have h := (r.basicDT.mul t).add (r.basicT.mul p)
  have d := e.sum (r.matchV.prod r.basicV q b) h.sm (r.basicV.mul q).sm b
  have k := h.add (r.basicV.mul q)
  have m := d.sum (r.matchW.prod r.basicW s b) k.sm (r.basicW.mul s).sm b
  have neg : r.Sm (fun _ _ => (-1:ℝ)) := contDiffOn_const
  apply (m.prod (k.add (r.basicW.mul s)) neg b).eq
  funext z x
  simp only [fixed,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.zero_apply,sourceX,sourceY,speed,N,L,Frame.N,Frame.L,frame]
  ring

variable {X Y : VF}

theorem matchT (s : r.frame.Smooth X) : r.Match (act X r.tang)
    (fixed r.p₁*act X r.phi + fixed r.p₂*act X r.psi) :=
  ((Match.self r X r.phi).prod r.basicU (r.fixed_sm r.sP₁) s).sum
    ((Match.self r X r.psi).prod r.basicZ (r.fixed_sm r.sP₂) s)
    (r.basicU.mul (r.fixed_sm r.sP₁)).sm (r.basicZ.mul (r.fixed_sm r.sP₂)).sm s

theorem matchRow (s : r.frame.Smooth X) :
    r.Match (act X (r.row X))
      (fixed (r.flow r.frame.T X)*(fixed r.p₁*act X r.phi + fixed r.p₂*act X r.psi) +
       fixed (r.flow r.N X)*act X r.chi + fixed (r.flow r.L X)*act X r.eta) := by
  have p := r.fixed_sm (r.sFlow r.frame.sT s)
  have q := r.fixed_sm (r.sFlow r.frame.sN s)
  have t := r.fixed_sm (r.sFlow r.frame.sL s)
  have e := ((r.matchT s).prod r.basicT p s).sum
    ((Match.self r X r.chi).prod r.basicV q s) (r.basicT.mul p).sm (r.basicV.mul q).sm s
  exact e.sum ((Match.self r X r.eta).prod r.basicW t s)
    ((r.basicT.mul p).add (r.basicV.mul q)).sm (r.basicW.mul t).sm s

def timePart (X : VF) := dot X r.frame.T / r.speed
def horizontal (X : VF) := dot X r.N
def verticalPart (X : VF) := dot X r.L

theorem sTime (s : r.frame.Smooth X) : r.frame.Smooth (r.timePart X) :=
  (r.frame.prod s r.frame.sT).div r.frame.sSpeed (fun _ h => r.frame.speed_ne h)

theorem frame_split (X : VF) (f : Field) :
    r.same (act X f) (fixed (r.timePart X)*r.d f +
    fixed (r.horizontal X)*r.x f + fixed (r.verticalPart X)*r.y f) :=
  fun _ _ _ hx => frame_deriv (r := r) hx _ _

variable {r} {f g : Field}

theorem Match.frame (e : r.Match (r.d f) g) (p : r.Basic f) (s : r.frame.Smooth X) :
    r.Match (act X f) (fixed (r.timePart X)*g +
      fixed (r.horizontal X)*r.x f + fixed (r.verticalPart X)*r.y f) := by
  have a := e.mul (r.fixed_sm (r.sTime s))
  have b := (Match.self r r.N f).mul (r.fixed_sm (r.frame.prod s r.frame.sN))
  have c := (Match.self r r.L f).mul (r.fixed_sm (r.frame.prod s r.frame.sL))
  exact ((a.add b).add c).replace (smAct s p.sm) (r.frame_split _ _).flip

end Run


end
end QS.CoreZero.Orbit
