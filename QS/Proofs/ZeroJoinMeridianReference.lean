module

public import QS.Proofs.ZeroJoinMeridianCollar
public import QS.Proofs.ZeroJoinStrain
import QS.Proofs.AngularDefectBand
import QS.Proofs.ZeroJoinFacts
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The pointwise comparison with the reconstructed reference field.
On a compact subcollar use one Lipschitz constant for reconstruction on the
union of the two compact sets of inputs. It never requires a lower bound on A. -/

@[expose] public section

namespace QS

open Set
open scoped ContDiff

namespace Meridian

/-- Reconstruction as a function of generator, primitive gradient and primitive value. -/
noncomputable def rebuild (α : ℝ → ℝ) (z : E3 × E3 × ℝ) : E3 :=
  (‖z.1‖ ^ 2)⁻¹ • (cross z.1 z.2.1 + α z.2.2 • z.1)

theorem smooth_rebuild {α : ℝ → ℝ} {z : E3 × E3 × ℝ}
    (hz : z.1 ≠ 0) (ha : ContDiffAt ℝ ∞ α z.2.2) :
    ContDiffAt ℝ 1 (rebuild α) z := by
  have hx : ContDiff ℝ 1 (fun t : E3 × E3 × ℝ => cross t.1 t.2.1) :=
    contDiffOn_univ.mp (contDiffOn_cross contDiff_fst.contDiffOn
      (contDiff_fst.comp contDiff_snd).contDiffOn)
  have hα : ContDiffAt ℝ 1 (fun t : E3 × E3 × ℝ => α t.2.2) z :=
    (ha.of_le (by simp)).comp z (contDiff_snd.comp contDiff_snd).contDiffAt
  exact ((contDiff_fst.norm_sq ℝ).contDiffAt.inv
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).smul
    (hx.contDiffAt.add (hα.smul contDiff_fst.contDiffAt))

theorem Regular.star_eq_rebuild {f : Meridian} {U : Set E3} (h : f.Regular U)
    {x : E3} (hx : x ∈ U) :
    f.star x = rebuild f.pair (f.R x, gradient f.ψ x, f.ψ x) := by
  change f.star x = (f.ρ x ^ 2)⁻¹ • (cross (f.R x) (gradient f.ψ x) + f.A x • f.R x)
  rw [← h.star_reconstruction hx, inv_smul_smul₀ (pow_ne_zero _ (h.rho_pos hx).ne')]

/-- The full strain residual as a covector. -/
noncomputable def strain (f : Meridian) (v : E3 → E3) (H : E3 → ℝ) (x : E3) : E3 →L[ℝ] ℝ :=
  innerSL ℝ (fderiv ℝ v x (f.star x)) + (innerSL ℝ (f.star x)).comp (fderiv ℝ v x) +
    H x • fderiv ℝ f.ψ x

noncomputable def transport (f : Meridian) (H : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ H x (f.star x)

theorem strain_apply (f : Meridian) (v : E3 → E3) (H : E3 → ℝ) (x w : E3) :
    f.strain v H x w = inner ℝ (fderiv ℝ v x (f.star x)) w +
      inner ℝ (f.star x) (fderiv ℝ v x w) + H x * fderiv ℝ f.ψ x w := by
  simp [strain]

theorem Regular.smooth_strain {f : Meridian} {U : Set E3} (h : f.Regular U)
    {v : E3 → E3} {H : E3 → ℝ} (hv : ContDiffOn ℝ ∞ v U) (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (f.strain v H) U := by
  have hd := hv.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)
  have hi : ContDiff ℝ ∞ (innerSL ℝ (E := E3)) := (innerSL ℝ).contDiff
  exact ((hi.comp_contDiffOn (hd.clm_apply h.smooth_star)).add
    ((hi.comp_contDiffOn h.smooth_star).clm_comp hd)).add
      (hH.smul (h.smooth.fderiv_of_isOpen h.isOpen (by simp)))

theorem Regular.smooth_transport {f : Meridian} {U : Set E3} (h : f.Regular U)
    {H : E3 → ℝ} (hH : ContDiffOn ℝ ∞ H U) : ContDiffOn ℝ ∞ (f.transport H) U :=
  (hH.fderiv_of_isOpen h.isOpen (by simp)).clm_apply h.smooth_star

end Meridian

namespace JoinSetting

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}
  {U W : Set E3} {α : ℝ → ℝ}
  (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)

include h

theorem smooth_defect : ContDiffOn ℝ ∞ (currentDefect B Φ) V :=
  contDiffOn_currentDefect h.band.equilibrium h.action.action

theorem field_eq_rebuild {x : E3} (hx : x ∈ V) (ha : α (Ψ x) = A (s x)) :
    B x = Meridian.rebuild α (K x, gradient Ψ x, Ψ x) := by
  simp only [Meridian.rebuild, ha, ← h.field_reconstruction x hx]
  rw [inv_smul_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (h.action.action.nonzero x hx)))]

/-- A uniform bound on any compact subcollar, in a form adapted to the product norm. -/
theorem reference_bound (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
    (hw : IsCompact W) (hwU : W ⊆ U) :
    ∃ C ≥ 0, ∀ x ∈ W, ‖B x - (Meridian.reference o e Ψ α).star x‖ ≤
      C * max ‖(K - rotationField o e) x‖
        (max ‖gradient Ψ x - gradient (orbitMean o e Ψ) x‖ ‖Ψ x - orbitMean o e Ψ x‖) := by
  let f := Meridian.reference o e Ψ α
  let g := fun x => (K x, gradient Ψ x, Ψ x)
  let j := fun x => (f.R x, gradient f.ψ x, f.ψ x)
  have hg : ContinuousOn g W :=
    (h.action.action.generator_smooth.continuousOn.prodMk
      ((contDiffOn_gradient h.action.primitive.smooth h.band.label.isOpen).continuousOn.prodMk
        h.action.primitive.smooth.continuousOn)).mono (hwU.trans ha.subset)
  have hj : ContinuousOn j W :=
    (f.smooth_R.continuous.continuousOn.prodMk
      (ha.regular.smooth_grad.continuousOn.prodMk ha.regular.smooth.continuousOn)).mono hwU
  have hc := (hw.image_of_continuousOn hg).union (hw.image_of_continuousOn hj)
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L (Meridian.rebuild α) (g '' W ∪ j '' W) := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc fun z hz => ?_
    have hd : ContDiffAt ℝ 1 (Meridian.rebuild α) z := by
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Meridian.smooth_rebuild (h.action.action.nonzero _ (ha.subset (hwU hx)))
          (ha.actualSmooth _ (hwU hx))
      · exact Meridian.smooth_rebuild (ha.regular.axis _ (hwU hx)) (ha.regular.profile _ (hwU hx))
    obtain ⟨L', t, ht, hlip⟩ := hd.exists_lipschitzOnWith
    exact ⟨L', t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  refine ⟨L, L.2, fun x hx => ?_⟩
  have he := hL.dist_le_mul (x := g x) (y := j x)
    (Or.inl ⟨x, hx, rfl⟩) (Or.inr ⟨x, hx, rfl⟩)
  rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm] at he
  rw [h.field_eq_rebuild (ha.subset (hwU hx)) (ha.actual _ (hwU hx)),
    ha.regular.star_eq_rebuild (hwU hx)]
  exact he

theorem defect_bound (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
    (hw : IsCompact W) (hwU : W ⊆ U) :
    ∃ C ≥ 0, ∀ x ∈ W, |currentDefect B Φ x| ≤ C * ‖fderiv ℝ (K - rotationField o e) x‖ := by
  have hwV := hwU.trans ha.subset
  have hc : ContinuousOn (fun x => 2 * ‖B x‖ / ‖gradient Ψ x‖) W :=
    (continuousOn_const.mul (h.band.equilibrium.field_smooth.continuousOn.mono hwV).norm).div
      ((contDiffOn_gradient h.action.primitive.smooth h.band.label.isOpen).continuousOn.mono hwV).norm
      fun _ hx => norm_ne_zero_iff.mpr (ha.nonzero _ (hwU hx))
  obtain ⟨C, hC⟩ := hw.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hg := norm_pos_iff.mpr (ha.nonzero _ (hwU hx))
  have hb := h.abs_defect_mul_le x (hwV hx)
  have hC' := hC x hx
  rw [Real.norm_eq_abs] at hC'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hC'.trans (le_max_left _ _))) (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hg]
  rw [sq, ← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb hg

variable {f : Meridian}

theorem strain_bound {x : E3} (hx : x ∈ V) :
    ‖f.strain (K - rotationField o e) (currentDefect B Φ) x‖ ≤
      2 * ‖fderiv ℝ (K - rotationField o e) x‖ * ‖B x - f.star x‖ +
        |currentDefect B Φ x| * ‖gradient Ψ x - gradient f.ψ x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [Real.norm_eq_abs, Meridian.strain_apply]
  exact h.strain_reference_error x hx w

theorem transport_bound {x : E3} (hx : x ∈ V) (hg : gradient Ψ x ≠ 0) :
    ‖f.transport (currentDefect B Φ) x‖ ≤
      ‖fderiv ℝ (currentDefect B Φ) x‖ * ‖B x - f.star x‖ := by
  have he := (fderiv ℝ (currentDefect B Φ) x).le_opNorm (B x - f.star x)
  rw [map_sub, h.defect_transport hx hg, zero_sub, norm_neg] at he
  exact he

end JoinSetting
end QS
