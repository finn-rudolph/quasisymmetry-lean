module

public import QS.Proofs.CoreZeroGainDecompose
public import QS.Proofs.CoreZeroGainLift
public import QS.Proofs.CoreZeroGainMagnetic
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Small moving-frame rotation and the coefficients of the two
binormal transport equations. -/

@[expose] public section

namespace QS.CoreZero

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Frame

variable (c : Frame) {x : E3}

theorem unitL (hx : x ∈ c.patch) : dot c.L c.L x = 1 := by
  change inner ℝ (cross (c.T x) (c.N x)) (c.L x) = _
  rw [inner_cross_eq,c.NL hx,c.TT hx]

theorem constant_dot {U V} {e : ℝ} (s : c.Smooth U) (t : c.Smooth V)
    (h : ∀ x ∈ c.patch, dot U V x = e) (hx : x ∈ c.patch) :
    dot U (D c.b.B V) x + dot (D c.b.B U) V x = 0 := by
  rw [← c.d_dot _ s t hx,c.d_eq _ (v := fun _ => e) (fun _ hy => h _ hy) hx]
  simp [D]

theorem constant_self {U} (s : c.Smooth U) (h : ∀ x ∈ c.patch, dot U U x = 1)
    (hx : x ∈ c.patch) : dot U (D c.b.B U) x = 0 := by
  have d := c.constant_dot s s h hx
  unfold dot at d ⊢
  rw [real_inner_comm (U x)] at d
  linarith only [d]

theorem no_turn (hx : x ∈ c.patch) :
    dot c.T (D c.b.B c.L) x = 0 ∧ dot (D c.T c.b.B) c.L x = 0 := by
  have d : dot (D c.b.B c.b.B) c.L x = 0 := by
    change inner ℝ (fderiv ℝ c.b.B x (c.b.B x)) (c.L x) = _
    rw [c.hw.setting.field_accel (c.hw.within hx.1),← fderiv_eq_inner_gradient]
    exact c.no_vertical hx
  have k := c.constant_dot c.sB c.sL (fun _ hy => c.binormal_orth hy) hx
  rw [d,add_zero] at k
  constructor
  · change inner ℝ (‖c.b.B x‖⁻¹ • c.b.B x) (D c.b.B c.L x) = 0
    rw [real_inner_smul_left]
    exact mul_eq_zero_of_right _ k
  · change inner ℝ (fderiv ℝ c.b.B x (‖c.b.B x‖⁻¹ • c.b.B x)) (c.L x) = 0
    rw [map_smul,real_inner_smul_left]
    exact mul_eq_zero_of_right _ d

end Frame

namespace Orbit.Run

variable (r : Run)

theorem rateBlock : r.here (dot r.N (D r.b.B r.L)) =O[sweep] r.S := by
  refine (r.smallNL.sub r.smallCoupling).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with v
  simp only [here,val,fixed,Frame.coupling,bracket,dot,Pi.sub_apply,inner_sub_right]
  exact sub_sub_cancel _ _

theorem smallB₁ : r.here r.B₁ =O[sweep] r.S := by
  have d := times (over_sum r.rateBlock r.smallLN) (r.here_bound r.sCinv)
  have v := times r.h_small.isBigO
    (r.here_bound (r.frame.sA.inv fun _ h => r.frame.A_ne h))
  refine (d.sub v).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with x
  simp only [B₁,here,val,fixed,dot,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  rw [real_inner_comm (r.L _) (D r.N r.b.B _)]
  rfl

theorem smallB₂ : r.here r.B₂ =O[sweep] r.S := by
  refine r.smallLL.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  have d := r.frame.constant_self r.frame.sL (fun _ hx => r.frame.unitL hx) hv.2
  let x := r.sample v.1 v.2
  change dot r.frame.L (D r.frame.L r.frame.b.B) x =
    dot r.frame.L (D r.frame.b.B r.frame.L) x + dot (D r.frame.L r.frame.b.B) r.frame.L x
  rw [d,zero_add]
  exact real_inner_comm _ _

theorem smallTL : r.here (r.flow r.frame.T r.L) =O[sweep] r.S := by
  refine IsBigO.congr' (isBigO_zero _ _) ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  have d := r.frame.no_turn hv.2
  exact (sub_eq_zero.mpr (d.1.trans d.2.symm)).symm

theorem smallFL : r.here (r.flow r.N r.L) =O[sweep] r.S := by
  refine (r.rateBlock.sub r.smallLN).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with v
  exact congrArg (fun t => r.here (dot r.N (D r.b.B r.L)) v - t) (real_inner_comm _ _)

theorem smallLL' : r.here (r.flow r.L r.L) =O[sweep] r.S := by
  refine r.smallLL.neg_left.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  have d := r.frame.constant_self r.frame.sL (fun _ hx => r.frame.unitL hx) hv.2
  let x := r.sample v.1 v.2
  change -dot r.frame.L (D r.frame.L r.frame.b.B) x =
    dot r.frame.L (D r.frame.b.B r.frame.L) x - dot (D r.frame.L r.frame.b.B) r.frame.L x
  rw [d,zero_sub]
  exact congrArg Neg.neg (real_inner_comm _ _)

end Orbit.Run
end
end QS.CoreZero
