module

public import QS.Defs.RegularBand
public import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import QS.Proofs.ZeroMomentBracketCross
import QS.Lib.Vector3

/-! # The tangent frame commutes (step A6)

Let `Y = B/|B|²` and `Y⊥ = ∇s × B/|B|²`, and `W_v = v₁ Y + v₂ Y⊥`, in Lean
`frameField B s v.1 v.2`. These are the tangent fields on which the two
Boozer forms `B · dx` and `|∇s|⁻² (∇s × B) · dx` take the constant values
`v₁` and `v₂`. If `div B = 0` and `curl B · ∇s = 0` at a point, then
`[W_v, W_w] = 0` there. The bracket is computed in three components:
differentiating `W · ∇s = 0` and `B · W = v₁` gives the components along
the normal and along the field, and the divergence gives the third.
-/

public section

namespace QS.Analytic

open JointBoozer
open FillingExample (ext3 cross_apply0 cross_apply1 cross_apply2 inner_eq3 norm_sq_eq3)
open scoped ContDiff

private theorem expand_linear (L : E3 →L[ℝ] E3) (v : E3) (i : Fin 3) : (L v) i =
    v 0 * L (EuclideanSpace.single 0 1) i + v 1 * L (EuclideanSpace.single 1 1) i +
      v 2 * L (EuclideanSpace.single 2 1) i := by
  conv_lhs => rw [show v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ)
    + v 2 • EuclideanSpace.single 2 (1 : ℝ) by apply ext3 <;> simp]
  simp [map_add, map_smul]

/-- The alternating part of the derivative is contraction with the curl. -/
theorem inner_sub_inner_eq_curl (F : E3 → E3) (x a b : E3) :
    inner ℝ (fderiv ℝ F x a) b - inner ℝ (fderiv ℝ F x b) a = inner ℝ (curl F x) (cross a b) := by
  simp only [inner_eq3, cross_apply0, cross_apply1, cross_apply2, curl, partialDeriv,
    expand_linear (fderiv ℝ F x) a, expand_linear (fderiv ℝ F x) b]
  simp
  ring

/-- The trace acts on the volume form by the sum of the three slot derivatives. -/
private theorem trace_identity (F : E3 → E3) (x n u w : E3) :
    inner ℝ (fderiv ℝ F x n) (cross u w) + inner ℝ n (cross (fderiv ℝ F x u) w) +
      inner ℝ n (cross u (fderiv ℝ F x w)) = divergence F x * inner ℝ n (cross u w) := by
  simp only [inner_eq3, cross_apply0, cross_apply1, cross_apply2, divergence, partialDeriv,
    Fin.sum_univ_three,
    expand_linear (fderiv ℝ F x) n, expand_linear (fderiv ℝ F x) u, expand_linear (fderiv ℝ F x) w]
  ring

/-- Two frame fields span the oriented area `(v₁ w₂ - v₂ w₁)/|B|²` in the
direction of `∇s`. -/
theorem cross_frameField_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3} (hB : B x ≠ 0)
    (hBn : inner ℝ (B x) (gradient s x) = 0) (v w : ℝ × ℝ) :
    cross (frameField B s v.1 v.2 x) (frameField B s w.1 w.2 x) =
      ((v.1 * w.2 - v.2 * w.1) / ‖B x‖ ^ 2) • gradient s x := by
  have hb2 : (B x) 0 ^ 2 + (B x) 1 ^ 2 + (B x) 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  rw [inner_eq3] at hBn
  unfold frameField
  apply ext3 <;>
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply0, cross_apply1,
    cross_apply2, norm_sq_eq3] <;> field_simp
  · linear_combination (-(B x 0) * (v.1 * w.2 - v.2 * w.1)) * hBn
  · linear_combination (-(B x 1) * (v.1 * w.2 - v.2 * w.1)) * hBn
  · linear_combination (-(B x 2) * (v.1 * w.2 - v.2 * w.1)) * hBn

private theorem gradient_symmetric {s : E3 → ℝ} {x : E3} (hs : ContDiffAt ℝ ∞ s x)
    (hgd : DifferentiableAt ℝ (gradient s) x) :
    ∀ h k, inner ℝ (fderiv ℝ (gradient s) x h) k = inner ℝ (fderiv ℝ (gradient s) x k) h := by
  have hs2 : IsSymmSndFDerivAt ℝ s x :=
    hs.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hdd : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have e : ∀ h k, inner ℝ (fderiv ℝ (gradient s) x h) k = fderiv ℝ (fderiv ℝ s) x h k := by
    intro h k
    have h1 : HasFDerivAt (fun y => inner ℝ (gradient s y) k) _ x :=
      hgd.hasFDerivAt.inner ℝ (hasFDerivAt_const k x)
    have h2 : HasFDerivAt (fun y => fderiv ℝ s y k) _ x :=
      hdd.hasFDerivAt.clm_apply (hasFDerivAt_const k x)
    have h3 : (fun y => inner ℝ (gradient s y) k) = fun y => fderiv ℝ s y k := by
      funext y; rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h3] at h1
    have := congrArg (fun L => L h) (h1.unique h2)
    simpa [fderivInnerCLM_apply] using this
  intro h k
  rw [e, e, hs2 h k]

/-- Differentiate the two forms and the tangency relation by the same product rule. -/
private theorem derivative_inner_const {F G : E3 → E3} {x : E3} {c : ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (he : (fun y => inner ℝ (F y) (G y)) =ᶠ[nhds x] fun _ => c) (h : E3) :
    inner ℝ (fderiv ℝ F x h) (G x) + inner ℝ (F x) (fderiv ℝ G x h) = 0 := by
  have hd := hF.hasFDerivAt.inner ℝ hG.hasFDerivAt
  have hz := congrArg (fun L => L h) (hd.unique ((hasFDerivAt_const c x).congr_of_eventuallyEq he))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply, add_comm] using hz

/-- Step A6 at a point. Where the current is tangent to the surface and the
field is divergence-free, any two frame fields commute. -/
theorem frame_comm_at {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} (hF : FrameHyp V B s)
    {x : E3} (hx : x ∈ V) (hdiv : divergence B x = 0)
    (hJ : inner ℝ (curl B x) (gradient s x) = 0) (v w : ℝ × ℝ) :
    fderiv ℝ (frameField B s v.1 v.2) x (frameField B s w.1 w.2 x) =
      fderiv ℝ (frameField B s w.1 w.2) x (frameField B s v.1 v.2 x) := by
  have hV := hF.isOpen.mem_nhds hx
  have hB := hF.nonzero x hx
  have hBn := hF.tangent x hx
  have hBd : DifferentiableAt ℝ B x := (hF.contDiffAt_field hx).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (gradient s) x :=
    (contDiffAt_gradient (n := 1) ((hF.contDiffAt_label hx).of_le
      (WithTop.coe_le_coe.2 le_top))).differentiableAt one_ne_zero
  have hWd : ∀ v : ℝ × ℝ, DifferentiableAt ℝ (frameField B s v.1 v.2) x := fun v =>
    (hF.contDiffAt_frameField hx v.1 v.2).differentiableAt one_ne_zero
  have hsym := gradient_symmetric (hF.contDiffAt_label hx) hgd
  have d1 (v : ℝ × ℝ) := derivative_inner_const hgd (hWd v) (c := 0)
    (by filter_upwards [hV] with y hy using inner_gradient_frameField (hF.tangent y hy) _ _)
  have d2 (v : ℝ × ℝ) := derivative_inner_const hBd (hWd v) (c := v.1)
    (by filter_upwards [hV] with y hy using inner_frameField (hF.nonzero y hy) _ _)
  have d3 := derivative_inner_const hBd hgd (c := 0)
    (by filter_upwards [hV] with y hy using hF.tangent y hy)
  have d4 : ∀ v : ℝ × ℝ, ∀ h, cross (B x) (fderiv ℝ (frameField B s v.1 v.2) x h) +
      cross (fderiv ℝ B x h) (frameField B s v.1 v.2 x) = v.2 • fderiv ℝ (gradient s) x h := by
    intro v h
    have h2 : (fun y => cross (B y) (frameField B s v.1 v.2 y)) =ᶠ[nhds x]
        fun y => v.2 • gradient s y := by
      filter_upwards [hV] with y hy using cross_frameField (hF.nonzero y hy) (hF.tangent y hy) _ _
    rw [add_comm, ← ZeroMoment.fderiv_cross_apply hBd (hWd v), h2.fderiv_eq, fderiv_fun_const_smul hgd]
    rfl
  -- the bracket has no component along the gradient, along `B`, or along `∇s × B`
  set n := gradient s x
  set c := fderiv ℝ (frameField B s v.1 v.2) x (frameField B s w.1 w.2 x) -
    fderiv ℝ (frameField B s w.1 w.2) x (frameField B s v.1 v.2 x) with hc
  have hcr := cross_frameField_frameField hB hBn v w
  have c1 : inner ℝ n c = 0 := by
    rw [hc, inner_sub_right]
    linarith [d1 v (frameField B s w.1 w.2 x), d1 w (frameField B s v.1 v.2 x),
      hsym (frameField B s w.1 w.2 x) (frameField B s v.1 v.2 x)]
  have c2 : inner ℝ (B x) c = 0 := by
    have hk := inner_sub_inner_eq_curl B x (frameField B s v.1 v.2 x) (frameField B s w.1 w.2 x)
    rw [hcr, inner_smul_right, hJ, mul_zero] at hk
    rw [hc, inner_sub_right]
    linarith [d2 v (frameField B s w.1 w.2 x), d2 w (frameField B s v.1 v.2 x)]
  have c3 : inner ℝ n (cross (B x) c) = 0 := by
    have ht := trace_identity B x n (frameField B s v.1 v.2 x) (frameField B s w.1 w.2 x)
    rw [hdiv, zero_mul, hcr, inner_smul_right] at ht
    have e1 := congrArg (inner ℝ n) (d4 v (frameField B s w.1 w.2 x))
    have e2 := congrArg (inner ℝ n) (d4 w (frameField B s v.1 v.2 x))
    rw [inner_add_right, inner_smul_right] at e1 e2
    have hs : cross (B x) c = cross (B x) (fderiv ℝ (frameField B s v.1 v.2) x (frameField B s w.1 w.2 x)) -
        cross (B x) (fderiv ℝ (frameField B s w.1 w.2) x (frameField B s v.1 v.2 x)) := by
      apply ext3 <;> simp only [hc, cross_apply0, cross_apply1, cross_apply2, PiLp.sub_apply] <;> ring
    have hanti : ∀ a b : E3, inner ℝ n (cross a b) = -inner ℝ n (cross b a) := by
      intro a b; simp only [inner_eq3, cross_apply0, cross_apply1, cross_apply2]; ring
    have hcomb : v.2 • frameField B s w.1 w.2 x - w.2 • frameField B s v.1 v.2 x =
        ((v.2 * w.1 - w.2 * v.1) / ‖B x‖ ^ 2) • B x := by
      unfold frameField
      apply ext3 <;> simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
    have e3 : v.2 * inner ℝ n (fderiv ℝ (gradient s) x (frameField B s w.1 w.2 x)) -
        w.2 * inner ℝ n (fderiv ℝ (gradient s) x (frameField B s v.1 v.2 x)) =
        (v.2 * w.1 - w.2 * v.1) / ‖B x‖ ^ 2 * inner ℝ n (fderiv ℝ (gradient s) x (B x)) := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_sub_right, ← map_smul, ← map_smul, ← map_sub,
        hcomb, map_smul, inner_smul_right]
    have e4 : inner ℝ n (fderiv ℝ (gradient s) x (B x)) = -inner ℝ (fderiv ℝ B x n) n := by
      have := d3 n
      rw [real_inner_comm, hsym, real_inner_comm]
      linarith
    rw [hs, inner_sub_right]
    have h1 := hanti (fderiv ℝ B x (frameField B s w.1 w.2 x)) (frameField B s v.1 v.2 x)
    rw [e4] at e3
    linear_combination e1 - e2 + e3 + ht - h1
  have hz := eq_frameField hB hBn (hF.regular x hx) c1
  rw [c2, show cForm B s x c = 0 by
        unfold cForm
        rw [show inner ℝ (gradient s x) (cross (B x) c) = 0 from c3, zero_div],
    frameField_zero] at hz
  exact sub_eq_zero.1 hz

/-- Step A6 on an open set. -/
theorem frame_comm {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} (hF : FrameHyp V B s)
    (hdiv : ∀ x ∈ V, divergence B x = 0)
    (hJ : ∀ x ∈ V, inner ℝ (curl B x) (gradient s x) = 0) {x : E3} (hx : x ∈ V) (v w : ℝ × ℝ) :
    fderiv ℝ (frameField B s v.1 v.2) x (frameField B s w.1 w.2 x) =
      fderiv ℝ (frameField B s w.1 w.2) x (frameField B s v.1 v.2 x) :=
  frame_comm_at hF hx (hdiv x hx) (hJ x hx) v w

end QS.Analytic
