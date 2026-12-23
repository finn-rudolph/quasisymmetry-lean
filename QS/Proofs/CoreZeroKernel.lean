module

public import QS.Proofs.CoreZeroOrbit
public import QS.Proofs.PropagateFlow
import QS.Proofs.CoreZeroTaylor
import QS.Proofs.NonzeroJoinGeometry
import QS.Proofs.AngularDefectFlow
import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A smooth averaging kernel for fitted departures. Rotate one fixed test vector K(x) uniformly
about the fitted axis, pair it against the orbit displacement, and integrate by parts. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set CoreVariation Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

/-- Rescaled period and comparison vectors. -/
def path (x : E3) (t : ℝ) := b.Φ (t * period) x
def testVec (z x : E3) (t : ℝ) := rotatePoint 0 (fitAxis b.K z) (t * period) (b.K x)

def weight (z x : E3) (t : ℝ) := inner ℝ (b.testVec z x t) (b.K (b.path x t))
def prim (z x : E3) (t : ℝ) := ∫ s in (0 : ℝ)..t, b.weight z x s

def departure (z : E3) := varU b.B b.K (fitOrigin b.K z) (fitAxis b.K z)
def ratio (z : E3) := coeff b.B b.K (fitOrigin b.K z) (fitAxis b.K z)

/-- Q' = testVec · U + period div(U) prim. -/
def primitiveRow (z x : E3) (t : ℝ) :=
  inner ℝ (b.testVec z x t) (b.path x t - fitOrigin b.K z) * period⁻¹ +
  (b.ratio z (b.path x t) - 1) * b.prim z x t

def row (z x : E3) (t : ℝ) :=
  inner ℝ (b.testVec z x t) (b.departure z (b.path x t)) +
    period * divergence (b.departure z) (b.path x t) * b.prim z x t

/-- Exact integral row for component i of K − R*. -/
def kernel (z : E3) (i : Fin 3) (x : E3) (t : ℝ) :=
  b.departure z (b.path x t) i + (t - 1) * period *
    fderiv ℝ (comp (b.departure z) i) (b.path x t) (b.K (b.path x t)) -
    b.K x i / b.prim z x 1 * b.row z x t

def kernelPrimitive (z : E3) (i : Fin 3) (x : E3) (t : ℝ) :=
  (t - 1) * b.departure z (b.path x t) i - b.K x i / b.prim z x 1 * b.primitiveRow z x t

variable {b} {W : Set E3} {x z : E3}

theorem path_zero (hx : x ∈ b.U) : b.path x 0 = x := by
  rw [path, zero_mul, b.core.extended.action.zero _ hx]

theorem path_one (hx : x ∈ b.U) : b.path x 1 = x := by
  rw [path, one_mul]
  exact b.core.extended.action.period hx

theorem test_zero (b : Background) (z x : E3) : b.testVec z x 0 = b.K x := by
  rw [testVec, zero_mul, rotatePoint_zero]

theorem test_one (b : Background) (z x : E3) : b.testVec z x 1 = b.K x := by
  rw [testVec, one_mul, period, NonzeroJoin.rotatePoint_two_pi]

theorem path_deriv (hx : x ∈ b.U) (t : ℝ) :
    HasDerivAt (b.path x) (period • b.K (b.path x t)) t := by
  have he := (hasDerivAt_id' t).mul_const period
  rw [one_mul] at he
  exact (b.core.extended.action.velocity _ hx (t * period)).scomp t he

theorem test_deriv (hw : b.Ready W) (hz : z ∈ W) (x : E3) (t : ℝ) :
    HasDerivAt (b.testVec z x) (period • cross (fitAxis b.K z) (b.testVec z x t)) t := by
  have he := (hasDerivAt_id' t).mul_const period
  rw [one_mul] at he
  have hd := (hasDerivAt_rotatePoint (o := 0) (hw.fit z hz).unit (b.K x)
    (t * period)).scomp t he
  simpa only [rotationField, sub_zero] using! hd

theorem weight_continuous (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U) :
    Continuous (b.weight z x) := by
  refine continuous_iff_continuousAt.mpr fun t => (test_deriv hw hz x t).continuousAt.inner ?_
  have hy : b.path x t ∈ b.U := b.core.extended.action.mem hx (t * period)
  exact (b.core.extended.action.generator_smooth.continuousOn.continuousAt
    (b.fill.equilibrium.isOpen.mem_nhds hy)).comp (path_deriv hx t).continuousAt

theorem prim_deriv (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U) (t : ℝ) :
    HasDerivAt (b.prim z x) (b.weight z x t) t := by
  have hc := weight_continuous hw hz hx
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem test_on_core (hw : b.Ready W) (hz : z ∈ b.Γ) (hx : x ∈ b.Γ) (t : ℝ) :
    b.testVec z x t = b.K (b.path x t) := by
  let g := fun t => b.K (b.Φ t x)
  have hmem (u : ℝ) : b.Φ u x ∈ b.Γ := b.core.orbit x hx ▸ mem_range_self u
  have eq : g = fun u => rotationField b.o b.e (b.Φ u x) := by
    funext u
    exact sub_eq_zero.mp (DFunLike.congr_fun (b.flat _ (hmem u) 0) 0)
  have hv : ∀ u, HasDerivAt g (rotationField 0 b.e (g u)) u := by
    intro u
    have d := (differentiableAt_rot b.o b.e (b.Φ u x)).hasFDerivAt.comp_hasDerivAt u
      (b.core.extended.action.velocity x (b.fill.axis.1 hx) u)
    rw [fderiv_rot_apply] at d
    have eg : g = rotationField b.o b.e ∘ (fun u => b.Φ u x) := eq
    have d' : HasDerivAt g (cross b.e (g u)) u := by
      exact d.congr_of_eventuallyEq (Eventually.of_forall fun y => congrFun eg y)
    simpa only [rotationField, sub_zero] using d'
  have hn := (hw.fit z (hw.around hz)).unit
  rw [(hw.exact_fit z hz).1] at hn
  have h := rotate_of_velocity hn hv (t * period)
  have h0 : g 0 = b.K x := by unfold g; rw [b.core.extended.action.zero _ (b.fill.axis.1 hx)]
  rw [h0] at h
  rw [testVec, (hw.exact_fit z hz).1]
  exact h.symm

theorem prim_pos (hw : b.Ready W) (hz : z ∈ b.Γ) (hx : x ∈ b.Γ) :
    0 < b.prim z x 1 := by
  have hc := weight_continuous hw (hw.around hz) (b.fill.axis.1 hx)
  have pos (t : ℝ) : 0 < b.weight z x t := by
    rw [weight, test_on_core hw hz hx, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (b.core.extended.action.nonzero _
      (b.core.extended.action.mem (b.fill.axis.1 hx) _))) _
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) (g := b.weight z x) zero_lt_one continuousOn_const hc.continuousOn
    (fun t _ => (pos t).le) ⟨0, left_mem_Icc.mpr zero_le_one, pos 0⟩
  simpa only [intervalIntegral.integral_zero] using! h


theorem ratio_deriv (hw : b.Ready W) (z : E3) (hx : x ∈ b.region) :
    fderiv ℝ (b.ratio z) x (b.K x) = divergence (b.departure z) x := by
  let s := hw.setting
  let o := fitOrigin b.K z
  let e := fitAxis b.K z
  have eq : b.departure z = fun y => coeff b.B b.K o e y • b.K y - rotationField o e y := rfl
  rw [eq, divergence_sub_rot (X := fun y => coeff b.B b.K o e y • b.K y)
    (s.dsmulK o e hx), divergence_smul (s.dcoeff o e hx) (s.dK hx),
    s.generator_solenoidal x hx, mul_zero, add_zero]
  rfl

theorem paired_deriv (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U) (t : ℝ) :
    HasDerivAt (fun u => inner ℝ (b.testVec z x u) (b.path x u - fitOrigin b.K z) * period⁻¹)
      (inner ℝ (b.testVec z x t) (b.K (b.path x t) - fit b.K z (b.path x t))) t := by
  have hd := ((test_deriv hw hz x t).inner ℝ ((path_deriv hx t).sub_const
    (fitOrigin b.K z))).mul_const period⁻¹
  refine hd.congr_deriv ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm _ (cross _ _),
    inner_cross_skew, inner_sub_right]
  unfold fit rotationField
  have hp := period_pos.ne'
  field_simp
  ring

theorem primitiveRow_deriv (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U)
    (t : ℝ) (ht : b.path x t ∈ b.region) :
    HasDerivAt (b.primitiveRow z x) (b.row z x t) t := by
  have hr : DifferentiableAt ℝ (b.ratio z) (b.path x t) :=
    hw.setting.dcoeff _ _ ht
  have hc := hr.hasFDerivAt.comp_hasDerivAt t (path_deriv hx t)
  rw [map_smul, smul_eq_mul, ratio_deriv hw z ht] at hc
  have hd := (paired_deriv hw hz hx t).add
    ((hc.sub_const 1).mul (prim_deriv hw hz hx t))
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply, row, weight, departure, varU, ratio, fit, inner_sub_right, real_inner_smul_right]
  ring

theorem kernel_deriv (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U)
    (i : Fin 3) (t : ℝ) (ht : b.path x t ∈ b.region) :
    HasDerivAt (b.kernelPrimitive z i x) (b.kernel z i x t) t := by
  have hd : DifferentiableAt ℝ (comp (b.departure z) i) (b.path x t) :=
    ((contDiffOn_comp (hw.setting.varU_smooth _ _) i).contDiffAt
      (hw.setting.isOpen.mem_nhds ht)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt t (path_deriv hx t)
  rw [map_smul, smul_eq_mul] at he
  refine ((((hasDerivAt_id' t).sub_const 1).mul he).sub
    ((primitiveRow_deriv hw hz hx t ht).const_mul (b.K x i / b.prim z x 1))).congr_deriv ?_
  simp only [kernel, Function.comp_apply, comp]
  ring

theorem kernel_integral (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U) (hn : b.prim z x 1 ≠ 0)
    (hm : ∀ t, b.path x t ∈ b.region) (i : Fin 3)
    (hc : Continuous (b.kernel z i x)) :
    (∫ t in (0 : ℝ)..1, b.kernel z i x t) = (b.K x - fit b.K z x) i := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => kernel_deriv hw hz hx i t (hm t))
    (hc.intervalIntegrable _ _)]
  have h0 : b.prim z x 0 = 0 := intervalIntegral.integral_same
  simp only [kernelPrimitive, primitiveRow, test_one, test_zero, path_one hx, path_zero hx, h0,
    sub_self, zero_mul, mul_zero, add_zero, zero_sub, departure, varU, ratio, fit,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

end

end QS.CoreZero.Background
