module

public import QS.Proofs.ZeroJoinMeridianStrain
public import QS.Proofs.FlatFrontierFrame
public import QS.Proofs.FlatFrontierSmallDerivative
import QS.Proofs.FlatFrontierSlopeProfile
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.TranslationDefect
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

/-! The strain of the reference meridian differs from the linear sigma forcing by a quadratic
covector. Interpolate only once, after estimating the value of the remainder in physical
coordinates. -/

@[expose] public section

namespace QS.FlatFixed

open Set FlatCollar Meridian
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {x : E3}

theorem reg_sub (hv : d.Valid) : d.regularSet ⊆ d.V := fun _ h => hv.sub h.1

include hv

theorem smooth_v : ContDiffOn ℝ ∞ d.departure d.regularSet :=
  (d.departure_smooth hv).mono (reg_sub hv)

theorem at_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E}
    (hf : ContDiffOn ℝ ∞ f d.regularSet) (x : E3) (hx : x ∈ d.slab d.ε) :
    ContDiffAt ℝ ∞ f x := hf.contDiffAt (hv.regular.isOpen.mem_nhds (hv.regular_slab le_rfl hx))

theorem defect_true (hx : x ∈ d.V) :
    divergence d.departure x = -d.sigmaA x ∧ ∀ w : E3,
      inner ℝ (fderiv ℝ d.departure x (d.B x)) w +
      inner ℝ (d.B x) (fderiv ℝ d.departure x w) =
        -(d.source x * fderiv ℝ d.Ψ x w) - d.sigmaA x * inner ℝ (d.B x) w := by
  obtain ⟨-,l,-,hf,-,-,hr⟩ := TranslationDefect.proof _ _ _ _ _
    hv.frontier.band _ _ _ _ _ hv.frontier.translation
  have he := hr d.o d.e x hx
  refine ⟨he.1,fun w => (he.2 w).trans ?_⟩
  have hl : l x = d.l x := by
    have ht := hf x hx (gradient d.s x)
    rw [hv.form x hx, real_inner_self_eq_norm_sq] at ht
    exact (mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (hv.frontier.band.label.regular _ hx))) ht).symm
  have hI : d.s x ∈ d.I := hv.frontier.band.label.image_eq ▸ mem_image_of_mem d.s hx
  have hw := (hv.positive _ hI).ne'
  rw [hl,FrontierMarked.radial_diff hv hx,fderiv_eq_inner_gradient,source,sigmaA,
    ← mul_assoc,div_mul_cancel₀ _ hw,neg_mul,neg_neg]

/-- A directional derivative of a linear vector error in a small direction
is quadratic. Apply the operator norm bound to each component. -/
theorem small_dv (hv' : d.VectorBound 1 d.departure) {z : E3 → E3} (hz : d.Small 1 z) :
    d.Small 2 (fun x => fderiv ℝ d.departure x (z x)) := by
  apply small_vector hv
  intro i
  let L : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi := (hv' i).small_deriv hv hv.width (fun x hx =>
    L.contDiff.contDiffAt.comp x (at_slab hv (smooth_v hv) x hx))
  have ha := hi.bilinear (z := fun x => fderiv ℝ (fun y => d.departure y i) x (z x))
    hv hz (fun _ => ContinuousLinearMap.le_opNorm _ _)
  refine ha.congr hv.width ?_
  intro x hx
  have hd := (at_slab hv (smooth_v hv) x hx).differentiableAt (by simp)
  have he : fderiv ℝ (fun y => d.departure y i) x = L.comp (fderiv ℝ d.departure x) :=
    (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he]
  rfl

noncomputable def defect (d : FlatCollar) (W : E3 → E3) (x : E3) : ℝ :=
  d.frame.strain d.departure d.source x (W x) + d.sigmaA x * inner ℝ (d.frame.star x) (W x)

theorem smooth_defect {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W d.regularSet) :
    ContDiffOn ℝ ∞ (defect d W) d.regularSet :=
  ((hv.regular.smooth_strain (smooth_v hv)
    (hv.source_smooth.mono (reg_sub hv))).clm_apply hW).add
      ((hv.sigma_smooth.mono (reg_sub hv)).mul (hv.regular.smooth_star.inner ℝ hW))

theorem defect_eq (hx : x ∈ d.regularSet) (W : E3 → E3) :
    defect d W x = -(inner ℝ (W x) (fderiv ℝ d.departure x ((d.B - d.star) x)) +
      inner ℝ ((d.B - d.star) x) (fderiv ℝ d.departure x (W x)) +
      d.source x * fderiv ℝ (d.Ψ - d.mean) x (W x) +
      d.sigmaA x * inner ℝ (W x) ((d.B - d.star) x)) := by
  have hp := hv.regular.diff (hv.primitive.smooth.mono (reg_sub hv)) hx
  have hm : DifferentiableAt ℝ d.mean x := hv.regular.diff hv.regular.smooth hx
  rw [defect,strain_apply,hv.frame_star hx,Pi.sub_apply,map_sub,inner_sub_right,inner_sub_left,
    inner_sub_right,← real_inner_comm (W x) (fderiv ℝ d.departure x (d.B x)),
    ← real_inner_comm (W x) (fderiv ℝ d.departure x (d.star x)),← real_inner_comm (W x) (d.B x),
    ← real_inner_comm (W x) (d.star x),fderiv_sub hp hm,sub_apply]
  change _ + d.source x * fderiv ℝ d.mean x (W x) + _ = _
  linear_combination (defect_true hv (reg_sub hv hx)).2 (W x)

theorem defect_small (hC : FlatFrontierEstimates)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W d.regularSet) :
    d.Small 2 (defect d W) := by
  obtain ⟨-,hv',hΨ,hB,hσ,hh,-⟩ := hC d hv hjet
  have hB' := hB.small hv
  have hw := fun x hx => (at_slab hv hW x hx).continuousAt
  have h₁ := (small_dv hv hv' hB').scale
    (h := fun x => inner ℝ (W x) (fderiv ℝ d.departure x ((d.B - d.star) x)))
    hv hv.width le_rfl hw (fun _ _ => norm_inner_le_norm _ _)
  have h₂ := hB'.bilinear
    (z := fun x => inner ℝ ((d.B - d.star) x) (fderiv ℝ d.departure x (W x)))
    hv (hv'.direction hv hv.width le_rfl (at_slab hv (smooth_v hv)) hw)
    (fun _ => norm_inner_le_norm _ _)
  have hc : ContDiffOn ℝ ∞ (d.Ψ - d.mean) d.regularSet :=
    (hv.primitive.smooth.mono (reg_sub hv)).sub hv.regular.smooth
  have h₃ := hh.small.bilinear
    (z := fun x => d.source x * fderiv ℝ (d.Ψ - d.mean) x (W x))
    hv (hΨ.direction hv hv.width le_rfl (at_slab hv hc) hw) (fun _ => (norm_mul _ _).le)
  have h₄ := hσ.small.bilinear (z := fun x => d.sigmaA x * inner ℝ (W x) ((d.B - d.star) x))
    hv (hB'.scale (h := fun x => inner ℝ (W x) ((d.B - d.star) x)) hv hv.width le_rfl
      hw (fun _ _ => norm_inner_le_norm _ _)) (fun _ => (norm_mul _ _).le)
  refine (((h₁.add h₂).add h₃).add h₄).compare hv.width zero_le_one fun x hx => ?_
  rw [defect_eq hv (hv.regular_slab le_rfl hx), norm_neg, one_mul]

end QS.FlatFixed
