module

public import QS.Proofs.CoreZeroGainParallel
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Exact normal acceleration of the pressure variation. All
coefficients here are independent of the fit. The time component
of the force is retained away from the critical orbit. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {x : E3}

def grad := gradient r.frame.pressure
def changeGrad := D r.b.B r.grad
def timeForce := D r.frame.T r.frame.pressure / r.speed
def axU := r.c⁻¹*D r.N r.frame.drift₂ + 2*dot r.changeGrad r.frame.T*r.p₁ -
  r.timeForce*r.A₁
def axZ := r.frame.line₂ + 2*dot r.changeGrad r.frame.T*r.p₂ - r.timeForce*r.A₂
def axV := 2*dot r.changeGrad r.N - r.timeForce*r.c
def axW := 2*dot r.changeGrad r.L
def accel := fixed r.axU*r.phi + fixed r.axZ*r.psi + fixed r.axV*r.chi + fixed r.axW*r.eta

theorem sGrad : r.frame.Smooth r.grad :=
  r.hw.setting.c_smooth.mono (fun _ h => r.hw.within h.1)
theorem sChange : r.frame.Smooth r.changeGrad := r.frame.dir r.sGrad r.frame.sB
theorem sTimeForce : r.frame.Smooth r.timeForce :=
  (r.frame.dir r.frame.sPressure r.frame.sT).div r.frame.sSpeed (fun _ h => r.frame.speed_ne h)

theorem sTwo : r.frame.Smooth (2:RF) := contDiffOn_const (c := (2:ℝ))
theorem sAxU : r.frame.Smooth r.axU :=
  ((r.sCinv.mul (r.frame.dir r.frame.sD₂ r.frame.sN)).add
    ((r.sTwo.mul (r.frame.prod r.sChange r.frame.sT)).mul r.sP₁)).sub
    (r.sTimeForce.mul r.sA₁)

theorem sAxZ : r.frame.Smooth r.axZ :=
  (r.frame.sLine₂.add ((r.sTwo.mul (r.frame.prod r.sChange r.frame.sT)).mul r.sP₂)).sub
    (r.sTimeForce.mul r.sA₂)

theorem sAxV : r.frame.Smooth r.axV :=
  (r.sTwo.mul (r.frame.prod r.sChange r.frame.sN)).sub (r.sTimeForce.mul r.sC)

theorem sAxW : r.frame.Smooth r.axW := r.sTwo.mul (r.frame.prod r.sChange r.frame.sL)

theorem basicAccel : r.Basic r.accel :=
  (((r.basicU.mul (r.fixed_sm r.sAxU)).add (r.basicZ.mul (r.fixed_sm r.sAxZ))).add
    (r.basicV.mul (r.fixed_sm r.sAxV))).add (r.basicW.mul (r.fixed_sm r.sAxW))

theorem grad_dot (X : VF) (x : E3) : dot r.grad X x = D X r.frame.pressure x :=
  (fderiv_eq_inner_gradient _ _ _).symm

theorem grad_act (f : Field) (z) (hz : z ∈ r.frame.patch) (h : x ∈ r.frame.patch) :
    act r.grad f z x = r.timeForce x*r.d f z x+r.c x*r.x f z x := by
  have k := r.frame_split r.grad f z hz h
  change act r.grad f z x = dot r.grad r.frame.T x / r.speed x*r.d f z x +
    dot r.grad r.N x*r.x f z x + dot r.grad r.L x*r.y f z x at k
  have q : dot r.grad r.L x = 0 := (r.grad_dot _ _).trans (r.frame.no_vertical h)
  rw [q,zero_mul,add_zero,r.grad_dot,r.grad_dot] at k
  exact k

theorem accel_eq : r.same (r.d (r.d r.phi)) (r.accel - fixed r.c*r.x r.phi) := by
  intro z hz x hx
  have e : r.d (r.d r.phi) z x = fderiv ℝ r.frame.drift₂ x (r.b.departure z x) +
      2*inner ℝ (r.changeGrad x) (r.b.second z x) - act r.grad r.phi z x :=
    r.hw.setting.fderiv_vard_field _ _ (r.hw.within hx.1)
  rw [e,r.expandU z hx,r.expandV z hx,r.grad_act _ z hz hx,r.equationU z hz hx]
  simp only [accel,axU,axZ,axV,axW,tang,fixed,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,
    Pi.ofNat_apply,Pi.inv_apply,map_add,map_smul,smul_eq_mul,inner_add_right,
    real_inner_smul_right,dot,Frame.line₂,D]
  rw [show r.frame.L = r.L from rfl]
  ring

end Run


end
end QS.CoreZero.Orbit
