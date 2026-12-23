module

public import QS.Proofs.CoreZeroGainBudget
import QS.Proofs.CoreZeroTaylor
import QS.Proofs.NonzeroJoinGeometry
import QS.Proofs.AngularDefectFlow
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An angular primitive of the unprojected velocity. The fit
parameters in Q are constant for every spatial and time derivative. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set CoreVariation Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

def err (z : E3) := b.K - fit b.K z
def Q (z v : E3) (t : ℝ) := rotatePoint 0 (fitAxis b.K z) (t*period) v
def pairing (z v x : E3) (t : ℝ) := inner ℝ (b.Q z v t) (b.err z (b.path x t))
def weighted (v : E3) (p : Args) := (p.2.2*period) * b.pairing p.1 v p.2.1 p.2.2
def Y (z v x : E3) := averaged (b.weighted v) z x

variable {b} {W : Set E3} {x z : E3}

theorem sErr (b : Background) (z : E3) : ContDiffOn ℝ ∞ (b.err z) b.U :=
  b.core.extended.action.generator_smooth.sub (contDiff_rot _ _).contDiffOn

theorem Ready.sQ (hw : b.Ready W) (v : E3) :
    ContDiffOn ℝ ∞ (fun p : Args => b.Q p.1 v p.2.2) (domain W) := by
  have he : ContDiffOn ℝ ∞ (fun p : Args => fitAxis b.K p.1) (domain W) :=
    hw.axis.comp contDiffOn_fst fun _ hp => hp.1
  have hk : ContDiffOn ℝ ∞ (fun _ : Args => v) (domain W) := contDiffOn_const
  have ht : ContDiffOn ℝ ∞ (fun p : Args => p.2.2 * period) (domain W) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.mul contDiffOn_const
  simp only [Q,rotatePoint,rotateVector,sub_zero,zero_add]
  exact ((ht.cos.smul hk).add (ht.sin.smul (contDiffOn_cross he hk))).add
    (((contDiffOn_const.sub ht.cos).mul (hk.inner ℝ he)).smul he)

theorem Ready.primitive_row (hw : b.Ready W) (v : E3) :
    b.velocityArray.Pull W 0 (b.weighted v) := by
  have ht : ContDiffOn ℝ ∞ (fun p : Args => p.2.2*period) (domain W) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.mul contDiffOn_const
  exact .mul ht (eval_row (F := b.velocityArray) (n := 0) (X := fun p => b.err p.1 (b.atPath p))
    ((innerSL ℝ).contDiff.comp_contDiffOn (hw.sQ v)) (fun i => .input i [] le_rfl))

theorem Ready.sY (hw : b.Ready W) (v : E3) :
    ContDiffOn ℝ ∞ (fun p : E3 × E3 => b.Y p.1 v p.2) (W ×ˢ W) := by
  have e : ContDiffOn ℝ ∞ (fun p : Args => fitAxis b.K p.1) (domain W) :=
    hw.axis.comp contDiffOn_fst fun _ hp => hp.1
  have o : ContDiffOn ℝ ∞ (fun p : Args => fitOrigin b.K p.1) (domain W) :=
    hw.origin.comp contDiffOn_fst fun _ hp => hp.1
  have ht : ContDiffOn ℝ ∞ (fun p : Args => p.2.2*period) (domain W) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.mul contDiffOn_const
  have s : ContDiffOn ℝ ∞ (b.weighted v) (domain W) :=
    ht.mul ((hw.sQ v).inner ℝ (hw.pathK.sub (contDiffOn_cross e (hw.smooth_path.sub o))))
  exact contDiffOn_paramIntegral_infty (hw.open_fit.prod hw.open_fit)
    (k := fun p => b.weighted v (p.1.1,p.1.2,p.2))
    (s.comp (contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_snd))
      fun _ hp => ⟨hp.1.1,hp.1.2,trivial⟩)

theorem Q_zero (b : Background) (z v : E3) : b.Q z v 0 = v := by
  rw [Q,zero_mul,rotatePoint_zero]

theorem Q_one (b : Background) (z v : E3) : b.Q z v 1 = v := by
  rw [Q,one_mul,period,NonzeroJoin.rotatePoint_two_pi]

theorem Q_cross (b : Background) (z v : E3) (t : ℝ) :
    b.Q z (cross (fitAxis b.K z) v) t = cross (fitAxis b.K z) (b.Q z v t) := by
  simp only [Q,rotatePoint,sub_zero,zero_add,rotateVector,cross_add_right',cross_smul_right',
    cross_self_eq_zero,inner_cross_self_left,mul_zero,zero_smul,smul_zero,add_zero]

theorem Ready.dQ (hw : b.Ready W) (hz : z ∈ W) (v : E3) (t : ℝ) :
    HasDerivAt (b.Q z v) (period • cross (fitAxis b.K z) (b.Q z v t)) t := by
  have he := (hasDerivAt_id' t).mul_const period
  rw [one_mul] at he
  have hd := (hasDerivAt_rotatePoint (o := 0) (hw.fit z hz).unit v (t * period)).scomp t he
  simpa only [rotationField,sub_zero] using! hd

theorem Ready.cPairing (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U) (v : E3) :
    Continuous (b.pairing z v x) := by
  exact continuous_iff_continuousAt.mpr fun t => (hw.dQ hz v t).continuousAt.inner
    (((b.sErr z).continuousOn.continuousAt (b.fill.equilibrium.isOpen.mem_nhds
      (b.core.extended.action.mem hx (t*period)))).comp (f := b.path x) (x := t) (path_deriv hx t).continuousAt)

theorem Ready.pairing_mean (hw : b.Ready W) (hz : z ∈ W) (hx : x ∈ b.U) (v : E3) :
    (∫ t in (0:ℝ)..1, b.pairing z v x t) = 0 := by
  have a (t) : HasDerivAt (fun u => inner ℝ (b.Q z v u) (b.path x u - fitOrigin b.K z) * period⁻¹)
      (b.pairing z v x t) t := by
    refine (((hw.dQ hz v t).inner ℝ ((path_deriv hx t).sub_const
      (fitOrigin b.K z))).mul_const period⁻¹).congr_deriv ?_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm _ (cross _ _),
      inner_cross_skew,pairing,err,Pi.sub_apply,inner_sub_right]
    unfold CoreZero.fit rotationField
    have hp := period_pos.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => a t)
    ((hw.cPairing hz hx v).intervalIntegrable _ _),Q_one,Q_zero,path_one hx,path_zero hx,sub_self]

end
end QS.CoreZero.Background
