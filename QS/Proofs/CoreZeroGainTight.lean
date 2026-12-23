module

public import QS.Proofs.CoreZeroGainPull
public import QS.Proofs.CoreZeroKernelBound
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A same-order recovery formula. In the ratio integral, replace div U by the order-zero pressure
equation on the pair U,V. Thus the unprojected velocity is a local U plus an average. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology Asymptotics CoreVariation
open scoped ContDiff

noncomputable section

variable (b : Background)

def second (z : E3) := varV b.B (fitOrigin b.K z) (fitAxis b.K z)

def pairArray : ArrayField b (Fin 3 ⊕ Fin 3) where
  val i z := pairComp (b.departure z) (b.second z) i
  sm i z := by
    have s : Setting b.region b.B b.K b.p := setting_of_coreData b.fill b.core
    exact contDiffOn_pairComp (s.varU_smooth _ _) (s.varV_smooth _ _) i

def divCovector (x : E3) : E3 →L[ℝ] ℝ :=
  fderiv ℝ (angularPairing b.B b.K) x -
    (innerSL ℝ (fderiv ℝ b.B x (b.K x)) + (innerSL ℝ (b.B x)).comp (fderiv ℝ b.K x))

def atPath (p : Args) := b.path p.2.1 p.2.2

variable {b} {W : Set E3}

theorem eval_row {f : Args → E3 →L[ℝ] ℝ} {X : Args → E3}
    {ι : Type} {F : ArrayField b ι} {n : ℕ}
    (s : ContDiffOn ℝ ∞ f (domain W))
    (h : ∀ i : Fin 3, F.Pull W n (fun p => X p i)) :
    F.Pull W n (fun p => f p (X p)) := by
  have d (i) := ArrayField.Pull.mul (s.clm_apply
    (contDiffOn_const (c := EuclideanSpace.single i (1:ℝ)))) (h i)
  refine (((d 0).add (d 1)).add (d 2)).congr ?_
  intro p _
  change _ = f p (X p)
  conv_rhs => rw [E3.eq_sum_single (X p)]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem Ready.pathK (hw : b.Ready W) :
    ContDiffOn ℝ ∞ (b.K ∘ b.atPath) (domain W) :=
  hw.setting.generator_smooth.comp hw.smooth_path fun _ hp => path_mem (hw.within hp.2.1) _

theorem Ready.pairing_covector (hw : b.Ready W) :
    ContDiffOn ℝ ∞ b.divCovector b.region := by
  have s := hw.setting
  have a : ContDiffOn ℝ ∞ (angularPairing b.B b.K) b.region :=
    s.field_smooth.inner ℝ s.generator_smooth
  have d : ContDiffOn ℝ ∞ (fderiv ℝ b.B) b.region :=
    s.field_smooth.fderiv_of_isOpen s.isOpen (by simp)
  have k : ContDiffOn ℝ ∞ (fderiv ℝ b.K) b.region :=
    s.generator_smooth.fderiv_of_isOpen s.isOpen (by simp)
  exact (a.fderiv_of_isOpen s.isOpen (by simp)).sub
    (((innerSL ℝ).contDiff.comp_contDiffOn (d.clm_apply s.generator_smooth)).add
      (((innerSL ℝ).contDiff.comp_contDiffOn s.field_smooth).clm_comp k))

theorem Ready.div_zero_order (hw : b.Ready W) :
    b.pairArray.Pull W 0 (fun p => divergence (b.departure p.1) (b.atPath p)) := by
  let X := fun p : Args => b.departure p.1 (b.atPath p)
  let Y := fun p : Args => b.second p.1 (b.atPath p)
  have s := hw.setting
  have a : ContDiffOn ℝ ∞ (fun p => angularPairing b.B b.K (b.atPath p)) (domain W) :=
    (s.field_smooth.inner ℝ s.generator_smooth).comp hw.smooth_path fun _ hp =>
      path_mem (hw.within hp.2.1) _
  have n (p) (hp : p ∈ domain W) : angularPairing b.B b.K (b.atPath p) ≠ 0 :=
    ne_of_gt (path_mem (hw.within hp.2.1) p.2.2).2
  have x : b.pairArray.Pull W 0 (fun p => b.divCovector (b.atPath p) (X p)) :=
    eval_row (F := b.pairArray) (n := 0) (X := X) (hw.pairing_covector.comp hw.smooth_path (fun _ hp =>
      path_mem (hw.within hp.2.1) _)) (fun i => .input (Sum.inl i : Fin 3 ⊕ Fin 3) [] le_rfl)
  have y : b.pairArray.Pull W 0 (fun p => inner ℝ (b.K (b.atPath p)) (Y p)) :=
    eval_row (F := b.pairArray) (n := 0) (X := Y) ((innerSL ℝ).contDiff.comp_contDiffOn hw.pathK)
      (fun i => .input (Sum.inr i : Fin 3 ⊕ Fin 3) [] le_rfl)
  refine (ArrayField.Pull.mul (a.inv n) (y.add x)).congr ?_
  intro p hp
  apply mul_left_cancel₀ (n p hp)
  simp only [Pi.inv_apply,mul_inv_cancel_left₀ (n p hp)]
  rw [departure,s.pairing_mul_divergence_varU _ _ (show b.atPath p ∈ b.region from path_mem (hw.within hp.2.1) _)]
  simp only [divCovector,sub_apply,add_apply,ContinuousLinearMap.comp_apply,
    X,Y,second,departure,lieMagneticForm,add_sub_assoc]
  rfl

theorem Ready.tight_row (hw : b.Ready W) :
    b.pairArray.Pull W 0 (extend b.row) := by
  have a : b.pairArray.Pull W 0 (fun p => inner ℝ (b.testVec p.1 p.2.1 p.2.2)
      (b.departure p.1 (b.atPath p))) :=
    eval_row (F := b.pairArray) (n := 0) (X := fun p => b.departure p.1 (b.atPath p))
      ((innerSL ℝ).contDiff.comp_contDiffOn hw.smooth_test)
        (fun i => .input (Sum.inl i : Fin 3 ⊕ Fin 3) [] le_rfl)
  have d := ArrayField.Pull.mul (contDiffOn_const (c := period) |>.mul hw.smooth_prim)
    hw.div_zero_order
  refine (a.add d).congr ?_
  intro p _
  simp only [extend,row,atPath]
  ring


def correction (b : Background) (i : Fin 3) (p : Args) :=
  b.K p.2.1 i / b.prim p.1 p.2.1 1 * extend b.row p

theorem Ready.correction_row (hw : b.Ready W)
    (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0) (i : Fin 3) :
    b.pairArray.Pull W 0 (b.correction i) := by
  have hx : ContDiffOn ℝ ∞ (fun p : Args => b.K p.2.1) (domain W) :=
    hw.setting.generator_smooth.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      fun _ hp => hw.within hp.2.1
  exact .mul ((contDiffOn_euclidean.mp hx i).div (extend_one_time hw.smooth_prim)
    (fun _ hp => hn _ hp.1 _ hp.2.1)) hw.tight_row

theorem Ready.velocity_formula (hw : b.Ready W)
    (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0) {z : E3} (hz : z ∈ W)
    (i : Fin 3) : EqOn (comp (b.K - CoreZero.fit b.K z) i)
      (comp (b.departure z) i - averaged (b.correction i) z) W := by
  intro x hx
  have u := (hw.within hx).1
  have d (t) := primitiveRow_deriv hw hz u t (path_mem (hw.within hx) t)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((show Continuous (b.row z x) from hw.tight_row.cont_time hw hz hx).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1)
  have o : b.prim z x 0 = 0 := intervalIntegral.integral_same
  change b.K x i - CoreZero.fit b.K z x i = b.departure z x i -
    ∫ t in (0:ℝ)..1, b.K x i / b.prim z x 1 * b.row z x t
  rw [intervalIntegral.integral_const_mul,r]
  simp only [primitiveRow,test_one,test_zero,path_one u,path_zero u,o,mul_zero,add_zero,
    departure,varU,ratio,CoreZero.fit,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp [hn _ hz _ hx]
  ring

end
end QS.CoreZero.Background
