module

public import QS.Proofs.FlatFrontierPush
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! The pressure derivative is taken with respect to the actual flux.
The source transport error is exactly the pairing of the derivative of the
source with the discrepancy of the two vector fields under G. -/

public section

namespace QS.FrontierMarked

open Set Filter Topology Translation FlatCollar FrontierJets FlatFrontierComponents
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem source_transport {x} (hx : x ∈ d.V) :
    fderiv ℝ d.source x (d.B x) =
      deriv (presProf d.p d.X) (d.s x) / d.w (d.s x) * d.sigmaA x := by
  have hb := hv.frontier.band
  have hu := hb.label.isOpen.mem_nhds hx
  have ht := mem_I hb hx
  have hw := (hv.positive _ ht).ne'
  have ha := ((hv.speed.contDiffAt (hb.label.interval_open.mem_nhds ht)).differentiableAt
    (by simp)).hasDerivAt.comp_hasFDerivAt x
      ((hb.label.smooth.contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
  have he : (fun y => d.source y * (d.w ∘ d.s) y) =ᶠ[𝓝 x] -d.l := by
    filter_upwards [hu] with y hy
    exact div_mul_cancel₀ _ (hv.positive _ (mem_I hb hy)).ne'
  have H := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (d.B x)
  rw [fderiv_fun_mul ((hv.source_smooth.contDiffAt hu).differentiableAt (by simp))
    ha.differentiableAt,ha.fderiv,add_apply,smul_apply,smul_apply,smul_apply,
    fderiv_eq_inner_gradient,real_inner_comm,hb.label.tangent _ hx,smul_zero,smul_zero,zero_add,
    fderiv_neg,neg_apply,l_deriv hv hx] at H
  simp only [Function.comp_apply,smul_eq_mul] at H
  rw [div_mul_eq_mul_div,eq_div_iff hw]
  rw [mul_comm, H]
  ring

variable {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
include hG

theorem pPrime_eq {ψ} (hψ : ψ ∈ Ioo 0 ε) (m φ : ℝ) :
    d.pPrime G (ψ,m) =
      deriv (presProf d.p d.X) (d.s (G (d.χ (ψ,m,φ)))) / d.w (d.s (G (d.χ (ψ,m,φ)))) := by
  let f (z : ℝ) := G (d.base (z,m))
  have hs : ψ ∈ Icc 0 ε := ⟨hψ.1.le,hψ.2.le⟩
  have hm : d.base (ψ,m) ∈ d.slab ε := ⟨(ψ,m,0),⟨hs,trivial⟩,rfl⟩
  have hx : f ψ ∈ d.V := hG.maps _ hm
  have hb := hv.frontier.band
  have hu := hb.label.isOpen.mem_nhds hx
  have hf : DifferentiableAt ℝ f ψ :=
    ((hG.smoothAt hm).differentiableAt (by simp)).comp ψ (f := fun z => d.χ (z,m,0))
      (hv.radial_deriv (in_box hv hG hs)).differentiableAt
  have ht := ((hv.primitive.smooth.contDiffAt hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    ψ hf.hasDerivAt
  have h1 : fderiv ℝ d.Ψ (f ψ) (deriv f ψ) = 1 := by
    refine ht.unique ((hasDerivAt_id' ψ).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hψ] with z hz
    exact (level_at hv hG (ψ := z) ⟨hz.1.le,hz.2.le⟩ m).2.1
  have h2 := ((hb.equilibrium.pressure_smooth.contDiffAt hu).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt ψ hf.hasDerivAt
  have h3 : d.s (G (d.χ (ψ,m,φ))) = d.s (f ψ) := by
    rw [(level_at hv hG hs m).2.2]
    exact (act_mem hb hv.frontier.translation hx φ).2
  rw [radial_diff hv hx] at h1
  change deriv (d.p ∘ f) ψ = _
  rw [h2.deriv,h3,fderiv_eq_inner_gradient,gradient_pressure hv hx,real_inner_smul_left,
    ← fderiv_eq_inner_gradient,eq_div_iff (hv.positive _ (mem_I hb hx)).ne',mul_assoc,
    mul_comm (fderiv ℝ d.s _ _),h1,mul_one]

theorem error_at {k : ℤ × ℤ} {θ γ : ℝ × ℝ → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {r : ℝ} {J} (hJ : d.IsSlopeComponent ε k J r) {ψ} (hψ : ψ ∈ J) (m φ : ℝ) :
    d.sourceError G (d.χ (ψ,m,φ)) =
      d.phaseCoeff θ γ r (ψ,m) *
        fderiv ℝ d.source (G (d.χ (ψ,m,φ))) (d.Z (G (d.χ (ψ,m,φ)))) +
      d.pPrime G (ψ,m) / d.bRef (ψ,m) * d.sigmaA (G (d.χ (ψ,m,φ))) := by
  have hs := hJ.mem_strip hψ
  have hx : d.χ (ψ,m,φ) ∈ d.slab ε := ⟨(ψ,m,φ),⟨hs,trivial⟩,rfl⟩
  have hz : d.Ψ (G (d.χ (ψ,m,φ))) ∈ J := by
    rw [hG.level _ hx,(hv.chart (ψ,m,φ) ⟨in_box hv hG hs,trivial⟩).2.2.2.1]
    exact hψ
  have hn : d.bRef (ψ,m) ≠ 0 :=
    (hv.regular.b_pos (hv.regular_slab hG.le_width
      (show d.base (ψ,m) ∈ d.slab ε from ⟨(ψ,m,0),⟨hs,trivial⟩,rfl⟩))).ne'
  have hd := hG.maps _ hx
  rw [sourceError,defect,push_star hv hG hθ hs,inv_b hv hG hs,map_sub,map_smul,map_add,
    map_smul,map_smul,slope_diff hv hd hv.source_smooth hJ.source hz,source_transport hv hd,
    pPrime_eq hv hG (hJ.sub hψ).2 m φ,phaseCoeff,
    FrontierStrip.T_linear d r ((hθ.smooth_θ (ψ,m) hs).differentiableAt (by simp))
      ((hθ.smooth_γ (ψ,m) hs).differentiableAt (by simp))]
  simp only [smul_eq_mul]
  field_simp
  ring

end QS.FrontierMarked
