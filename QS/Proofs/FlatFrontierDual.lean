module

public import QS.Proofs.FlatFrontierSlopeProfile
public import QS.Proofs.FlatFrontierSmallField
import QS.Lib.Vector3
import QS.Proofs.JointBoozerFrame
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A dual vector reading off the exact phase from a pushed tangent.
Its difference from the field-line prediction belongs to the linear error class. -/

@[expose] public section

namespace QS.FrontierMarked

open Set FlatCollar Translation JointBoozer
open scoped ContDiff

noncomputable section

def dual (d : FlatCollar) (k : ℤ × ℤ) (r : ℝ) (x : E3) : E3 :=
  let n := cross (axis d k x) (d.Z x)
  (‖n‖ ^ 2)⁻¹ • (r • cross (d.Z x) n - cross n (axis d k x))

def fieldError (d : FlatCollar) (G : E3 → E3) (x : E3) :=
  d.defect G x + d.deltaStrength G x • Y d (G x)

def pitchError (d : FlatCollar) (G : E3 → E3) (k : ℤ × ℤ) (r : ℝ) (x : E3) :=
  inner ℝ (dual d k r (G x)) (fieldError d G x) / d.frame.b x

end

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
include hv hk

theorem dual_smooth (r : ℝ) {x} (hx : x ∈ d.V) : ContDiffAt ℝ ∞ (dual d k r) x := by
  have hn := hv.frontier.band.label.isOpen.mem_nhds hx
  have ha := (smooth_axis hv k).contDiffAt hn
  have hz := hv.frontier.translation.action.generator_smooth.contDiffAt hn
  have hc := contDiffAt_cross ha hz
  have hne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (independent hv hk hx))
  exact ((hc.norm_sq ℝ).inv hne).smul
    (((contDiffAt_const (c := r)).smul (contDiffAt_cross hz hc)).sub (contDiffAt_cross hc ha))

theorem dual_axis (r : ℝ) {x} (hx : x ∈ d.V) : inner ℝ (dual d k r x) (axis d k x) = r := by
  let n := cross (axis d k x) (d.Z x)
  have hn : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (independent hv hk hx))
  have he : inner ℝ (cross (d.Z x) n) (axis d k x) = ‖n‖ ^ 2 := by
    rw [real_inner_comm,← inner_cross_eq]
    exact real_inner_self_eq_norm_sq _
  change inner ℝ ((‖n‖ ^ 2)⁻¹ • (r • cross (d.Z x) n - cross n (axis d k x))) _ = _
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,he,inner_cross_self_right,sub_zero,
    mul_comm r,inv_mul_cancel_left₀ hn]

theorem dual_Z (r : ℝ) {x} (hx : x ∈ d.V) : inner ℝ (dual d k r x) (d.Z x) = -1 := by
  let n := cross (axis d k x) (d.Z x)
  have hn : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (independent hv hk hx))
  have he : inner ℝ (cross n (axis d k x)) (d.Z x) = ‖n‖ ^ 2 := by
    rw [inner_cross_eq]
    exact real_inner_self_eq_norm_sq _
  change inner ℝ ((‖n‖ ^ 2)⁻¹ • (r • cross (d.Z x) n - cross n (axis d k x))) _ = _
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,inner_cross_self_left,he,mul_zero,
    zero_sub,mul_neg,inv_mul_cancel₀ hn]

theorem dual_Y (r : ℝ) {x} (hx : x ∈ d.V) :
    inner ℝ (dual d k r x) (Y d x) = pitchA d (d.s x) * (r - pitchQ d k (d.s x)) := by
  rw [Y_eq hv hk hx,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    dual_axis hv hk r hx,dual_Z hv hk r hx,mul_neg_one,← sub_eq_add_neg,pitchQ,
    mul_sub,mul_div_cancel₀ _ (pitchA_ne hv hk (mem_I hv.frontier.band hx))]

include hG

omit hk in
theorem fieldError_smooth {x} (hx : x ∈ d.slab ε) :
    ContDiffAt ℝ ∞ (fieldError d G) x := by
  have hy := (smooth_Y hv).contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx))
  exact (hG.defect_smooth hv hx).add ((hG.delta_smooth hv hx).smul (hy.comp x (hG.smoothAt hx)))

omit hk in
theorem fieldError_small : d.Small 1 (fieldError d G) := by
  refine (hG.defect_small hv).add ((hG.delta_bound hv).small.scale hv hG.width hG.le_width
    (c := fun x => Y d (G x)) ?_ ?_)
  · intro x hx
    have hy := (smooth_Y hv).contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx))
    exact (hy.comp x (hG.smoothAt hx)).continuousAt
  · intro x _
    rw [norm_smul,mul_comm]

theorem pitchError_bound (r : ℝ) : d.ScalarBound 1 (pitchError d G k r) := by
  let a (x) := dual d k r (G x)
  have ha (x) (hx : x ∈ d.slab ε) : ContDiffAt ℝ ∞ a x :=
    (dual_smooth hv hk r (hG.maps x hx)).comp x (hG.smoothAt hx)
  have hb (x) (hx : x ∈ d.slab ε) : ContDiffAt ℝ ∞ d.frame.b x ∧ 0 < d.frame.b x := by
    have hr := hv.regular_slab hG.le_width hx
    exact ⟨hv.regular.smooth_b.contDiffAt (hv.regular.isOpen.mem_nhds hr),hv.regular.b_pos hr⟩
  refine physical_bound hv hG.width hG.le_width
    (fun x hx => ((ha x hx).inner ℝ (fieldError_smooth hv hG hx)).div
      (hb x hx).1 (hb x hx).2.ne') ?_
  refine (fieldError_small hv hG).scale hv hG.width hG.le_width
    (c := fun x => ‖a x‖ / d.frame.b x) ?_ ?_
  · intro x hx
    exact (ha x hx).continuousAt.norm.div (hb x hx).1.continuousAt (hb x hx).2.ne'
  · intro x _
    change ‖inner ℝ (a x) (fieldError d G x) / d.frame.b x‖ ≤ _
    rw [norm_div,norm_div,norm_norm,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)

end QS.FrontierMarked
