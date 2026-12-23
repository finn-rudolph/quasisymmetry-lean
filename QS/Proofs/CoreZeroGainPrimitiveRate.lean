module

public import QS.Proofs.CoreZeroGainPrimitive
import QS.Proofs.AngularDefectFlow
import QS.Lib.Vector3
public import QS.Lib.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! The derivative of Y in the generator direction, including the
rotation of the testing vector. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set CoreVariation Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

def testKernel (z v : E3) (p : E3 × ℝ) := b.weighted v (z,p)
def spin (z v : E3) := cross (fitAxis b.K z) v
def rateY (z v x : E3) (t : ℝ) :=
  paramDeriv (b.testKernel z v) (x,t) (b.K x)

variable {b} {W : Set E3} {x z : E3}

theorem Ready.rateY_eq (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W) (v : E3) (t : ℝ) :
    b.rateY z v x t = (t*period)*inner ℝ (b.Q z v t)
      (fderiv ℝ (b.err z) (b.path x t) (b.K (b.path x t))) := by
  let A := b.core.extended.action
  have h := (hw.within hx).1
  have hs : DifferentiableAt ℝ (b.testKernel z v) (x,t) :=
    ((((hw.primitive_row v).smooth hw hz).contDiffAt ((hw.open_fit.prod isOpen_univ).mem_nhds
      (show (x,t) ∈ W ×ˢ univ from ⟨hx,trivial⟩))).differentiableAt (by simp))
  have d := A.velocity x h 0
  rw [A.zero _ h] at d
  have k : HasDerivAt (fun s => b.testKernel z v (b.Φ s x,t)) (b.rateY z v x t) 0 := by
    have e := d.prodMk (hasDerivAt_const (0:ℝ) t)
    exact hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by simp [A.zero _ h])
  have e : HasDerivAt (fun s => b.path (b.Φ s x) t) (b.K (b.path x t)) (0:ℝ) := by
    have l := (hasDerivAt_id' (0:ℝ)).const_add (t*period)
    have g := (A.velocity x h _).scomp _ l
    simp only [add_zero,one_smul] at g
    exact g.congr_of_eventuallyEq (Eventually.of_forall (fun s => (A.add x h _ s).symm))
  have w := ((b.sErr z).contDiffAt (b.fill.equilibrium.isOpen.mem_nhds
    (A.mem h (t*period)))).differentiableAt (by simp)
  have u := w.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by simp [A.zero _ h,path])
  have l := ((hasDerivAt_const (0:ℝ) (b.Q z v t)).inner ℝ u).const_mul (t*period)
  simp only [inner_zero_left,add_zero] at l
  exact k.unique l

theorem Ready.deriv_Y_kernel (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W)
    (v : E3) (t : ℝ) :
    HasDerivAt (fun s => s*b.pairing z v x s)
      (b.pairing z v x t + b.weighted (b.spin z v) (z,x,t) + b.rateY z v x t) t := by
  have h := (hw.within hx).1
  have d := ((b.sErr z).contDiffAt (b.fill.equilibrium.isOpen.mem_nhds
    (b.core.extended.action.mem h (t*period)))).differentiableAt (by simp)
  have u := d.hasFDerivAt.comp_hasDerivAt t (path_deriv h t)
  refine ((hasDerivAt_id' t).mul ((hw.dQ hz v t).inner ℝ u)).congr_deriv ?_
  rw [hw.rateY_eq hz hx]
  simp only [weighted,pairing,spin,b.Q_cross,Function.comp_apply,path,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem Ready.dY (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ W) (v : E3) :
    fderiv ℝ (b.Y z v) x (b.K x) = inner ℝ v (b.err z x) - b.Y z (b.spin z v) x := by
  have s : ContDiffOn ℝ ∞ (b.testKernel z v) (W ×ˢ univ) := (hw.primitive_row v).smooth hw hz
  have d : Continuous (fun t => paramDeriv (b.testKernel z v) (x,t)) :=
    continuousOn_univ.mp ((contDiffOn_paramDeriv hw.open_fit s).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hx,trivial⟩)
  have e : fderiv ℝ (b.Y z v) x (b.K x) = ∫ t in (0:ℝ)..1, b.rateY z v x t := by
    change fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, b.testKernel z v (y,t)) x (b.K x) = _
    rw [(hasFDerivAt_paramIntegral hw.open_fit s hx).fderiv,
      ContinuousLinearMap.intervalIntegral_apply (d.intervalIntegrable 0 1)]
    rfl
  have hu := (hw.within hx).1
  have a := (hw.cPairing hz hu v).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have g := ((hw.primitive_row (b.spin z v)).cont_time hw hz hx).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have k := (show Continuous (b.rateY z v x) from d.clm_apply continuous_const).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hw.deriv_Y_kernel hz hx v t) ((a.add g).add k)
  rw [intervalIntegral.integral_add (a.add g) k,intervalIntegral.integral_add a g,
    hw.pairing_mean hz hu v,zero_add,one_mul,zero_mul,sub_zero,pairing,Q_one,path_one hu] at h
  rw [e]
  exact eq_sub_of_add_eq' h

end
end QS.CoreZero.Background
