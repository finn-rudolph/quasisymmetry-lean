module

public import QS.Proofs.CoreZeroGainMagnetic
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Divergence equations for the vector variations. The scalar
residuals in both equations have differential order zero. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem smDiv {X : VF} (s : r.frame.Smooth X) : r.frame.Smooth (divergence X) := by
  have a (i) : r.frame.Smooth (fun y => partialDeriv X y i i) :=
    contDiffOn_euclidean.mp (r.frame.dir s
      (X := fun _ => EuclideanSpace.single i (1:ℝ)) contDiffOn_const) i
  unfold divergence
  simp only [Fin.sum_univ_three]
  exact ((a 0).add (a 1)).add (a 2)

def divU : Field := fun z x => (r.frame.A x)⁻¹ *
  (inner ℝ (r.b.K x) (r.b.second z x) + r.b.divCovector x (r.b.departure z x))

theorem divU_eq (z) {x} (h : x ∈ r.frame.patch) :
    divergence (r.b.departure z) x = r.divU z x := by
  unfold divU
  apply mul_left_cancel₀ (r.frame.A_ne h)
  rw [mul_inv_cancel_left₀ (r.frame.A_ne h)]
  change angularPairing r.b.B r.b.K x * divergence (varU _ _ _ _) x = _
  rw [r.hw.setting.pairing_mul_divergence_varU _ _ (r.hw.within h.1)]
  simp only [divCovector,sub_apply,add_apply,ContinuousLinearMap.comp_apply,
    second,departure,lieMagneticForm,add_sub_assoc]
  rfl

theorem ordDivU : r.Order 0 r.divU := by
  have s : r.Sm (fixed r.b.divCovector) :=
    r.fixed_sm (r.hw.pairing_covector.mono fun _ h => r.hw.within h.1)
  have a (i) := (r.ordVec (.inl i)).mul
    (g := fun _ x => r.b.divCovector x (EuclideanSpace.single i 1))
    (s.clm_apply contDiffOn_const)
  have b := r.ordDot r.smSecond (r.fixed_sm r.frame.sK) (fun i => r.ordVec (.inr i))
  have u := r.fixed_sm (r.frame.sA.inv fun _ h => r.frame.A_ne h)
  have k : r.Sm r.divU :=
    u.mul (((r.fixed_sm r.frame.sK).inner ℝ r.smSecond).add (s.clm_apply r.smDeparture))
  refine ((b.add (((a 0).add (a 1)).add (a 2))).mul u).eq k ?_
  intro z _ x _
  unfold divU
  conv_rhs => rw [E3.eq_sum_single (r.b.departure z x),real_inner_comm]
  simp only [Pi.mul_apply,Pi.add_apply,fixed,Pi.inv_apply,dot,vec,pairComp,comp,
    map_add,map_smul,smul_eq_mul]
  rw [show r.frame.b.K = r.b.K from rfl]
  ring

def sourceU := fixed r.c*(r.divU -
  fixed (D r.N r.c⁻¹ + r.c⁻¹ * divergence r.N)*r.phi - fixed (divergence r.L)*r.psi)

theorem sourceU_order : r.Order 0 r.sourceU :=
  ((r.ordDivU.sub (r.ordU.mul (r.fixed_sm ((r.frame.dir r.sCinv r.frame.sN).add
    (r.sCinv.mul (r.smDiv r.frame.sN)))))).sub
      (r.ordZ.mul (r.fixed_sm (r.smDiv r.frame.sL)))).mul (r.fixed_sm r.sC)

theorem div_equationU : r.same (r.x r.phi+fixed r.c*r.y r.psi) r.sourceU := by
  intro z hz x hx
  let u := r.c⁻¹*r.phi z
  let v := r.psi z
  have t := r.section_sm r.ordU.sm hz
  have f : r.frame.Smooth u := r.sCinv.mul t
  have g : r.frame.Smooth v := r.section_sm r.ordZ.sm hz
  have e : r.b.departure z =ᶠ[𝓝 x] fun y => u y • r.frame.N y + v y • r.frame.L y :=
    (r.frame.op.eventually_mem hx).mono fun _ h => r.expandU z h
  have p := divergence_congr e
  have n := r.frame.df r.frame.sN hx
  have l := r.frame.df r.frame.sL hx
  rw [r.divU_eq z hx,divergence_add (X := fun y => u y • r.frame.N y) (Y := fun y => v y • r.frame.L y)
    ((r.frame.df f hx).smul n) ((r.frame.df g hx).smul l),
    divergence_smul (r.frame.df f hx) n,divergence_smul (r.frame.df g hx) l] at p
  have d : fderiv ℝ u x (r.frame.N x) =
      (r.c x)⁻¹ * D r.frame.N (r.phi z) x + D r.frame.N r.c⁻¹ x * r.phi z x :=
    r.frame.d_mul _ r.sCinv t hx
  rw [d] at p
  change D r.frame.N (r.phi z) x+r.c x*D r.frame.L v x = r.c x*(r.divU z x-
    (D r.frame.N r.c⁻¹ x+(r.c x)⁻¹*divergence r.frame.N x)*r.phi z x-
      divergence r.frame.L x*v x)
  rw [p]
  have c : r.c x ≠ 0 := r.frame.force_ne hx
  simp only [D,u,Pi.mul_apply,Pi.inv_apply]
  field_simp
  ring

theorem divU_order : r.Order 0 (r.x r.phi+fixed r.c*r.y r.psi) :=
  r.sourceU_order.eq ((smAct r.frame.sN r.ordU.sm).add
    ((r.fixed_sm r.sC).mul (smAct r.frame.sL r.ordZ.sm)))
    fun _ hz => (r.div_equationU _ hz).symm

end Run

end
end QS.CoreZero.Orbit
