module

public import QS.Proofs.FlatFrontierDual
public import QS.Proofs.FlatFrontierPush
public import QS.Proofs.FlatFrontierSlopeFamily
import QS.Proofs.FlatFrontierTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The phase coefficient differs from the field-line prediction by
the projection of a first-order error. The whole transverse jet therefore agrees. -/

public section

namespace QS.FrontierMarked

open Set FlatCollar Translation FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : ℝ × ℝ → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hG

theorem error_eq {x} (hx : x ∈ d.slab ε) :
    fieldError d G x = fderiv ℝ G x (d.frame.star x) - ‖d.frame.star x‖ ^ 2 • Y d (G x) := by
  have hn : strengthSq d.B (G x) ≠ 0 := pow_ne_zero 2
    (norm_ne_zero_iff.mpr (hv.frontier.band.equilibrium.nonzero _ (hG.maps _ hx)))
  have he : strengthSq d.B (G x) • Y d (G x) = d.B (G x) := smul_inv_smul₀ hn _
  rw [fieldError,defect,deltaStrength,sub_smul,he]
  abel

include hk hθ

theorem pitch_compare (r : ℝ) (m : ℝ) {ψ} (hψ : ψ ∈ Icc 0 ε) :
    d.phaseCoeff θ γ r (ψ,m) - ‖d.frame.star (d.base (ψ,m))‖ ^ 2 / d.bRef (ψ,m) *
      pitchA d (d.s (G (d.base (ψ,m)))) * (r - pitchQ d k (d.s (G (d.base (ψ,m))))) =
      pitchError d G k r (d.base (ψ,m)) := by
  let x := d.base (ψ,m)
  have hx : x ∈ d.slab ε := ⟨(ψ,m,0),⟨hψ,trivial⟩,rfl⟩
  have h := hG.maps _ hx
  have hb : d.bRef (ψ,m) ≠ 0 := (hv.regular.b_pos (hv.regular_slab hG.le_width hx)).ne'
  have he : fderiv ℝ G x (d.frame.star x) =
      d.bRef (ψ,m) • (d.chartT θ (ψ,m) • axis d k (G x) +
        (d.chartT γ (ψ,m)+d.omega (ψ,m)) • d.Z (G x)) :=
    push_star hv hG hθ hψ m 0
  rw [pitchError,error_eq hv hG hx,he,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    dual_axis hv hk r h,dual_Z hv hk r h,dual_Y hv hk r h,phaseCoeff,
    T_linear d r ((hθ.smooth_θ (ψ,m) hψ).differentiableAt (by simp))
      ((hθ.smooth_γ (ψ,m) hψ).differentiableAt (by simp))]
  change _ = _ / d.bRef (ψ,m)
  dsimp only [x]
  field_simp
  ring

theorem pitch_jet (r : ℝ) (m : ℝ) (i : ℕ) :
    iteratedDeriv i (fun z => d.phaseCoeff θ γ r (z,m)) 0 =
      iteratedDeriv i (fun z => ‖d.frame.star (d.base (z,m))‖ ^ 2 / d.bRef (z,m) *
        pitchA d (d.s (G (d.base (z,m)))) * (r - pitchQ d k (d.s (G (d.base (z,m)))))) 0 := by
  refine trace_eq hv (pitchError_bound hv hG hk r) m ?_ ?_ hG.width
    (fun z hz => pitch_compare hv hG hk hθ r m hz) i
  · obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
    have H := (ht.phase_lift hg r).T hv hG.width hG.le_width
    have hω : SmoothPeriod ε d.L d.omega := over_base hv hG.le_width hv.regular.smooth_omega
    have hm : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
    exact ((H.smooth (0,m) hm).sub (hω.smooth (0,m) hm)).comp (f := fun z => (z,m)) 0
      (contDiffAt_id.prodMk contDiffAt_const)
  · let x := d.base (0,m)
    have hx : x ∈ d.slab ε := ⟨(0,m,0),⟨⟨le_rfl,hG.width.le⟩,trivial⟩,rfl⟩
    have ht := mem_I hv.frontier.band (hG.maps _ hx)
    have hr := hv.regular_slab hG.le_width hx
    have hb := hv.regular.smooth_b.contDiffAt (hv.regular.isOpen.mem_nhds hr)
    have hs := hv.frontier.band.label.smooth.contDiffAt
      (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx))
    have hq : ContDiffAt ℝ ∞ (pitchQ d k) (d.s (G x)) :=
      (pitchB_smooth hv k ht).div (pitchA_smooth hv ht) (pitchA_ne hv hk ht)
    have hu : ContDiffAt ℝ ∞ (fun z => d.base (z,m)) 0 :=
      (hv.base_smooth (y := (0,m)) (in_box hv hG ⟨le_rfl,hG.width.le⟩)).comp (f := fun z => (z,m)) 0
        (contDiffAt_id.prodMk contDiffAt_const)
    have hsg := (hs.comp x (hG.smoothAt hx)).comp 0 hu
    exact (((((hG.star_smooth hv hx).norm_sq ℝ).div hb (hv.regular.b_pos hr).ne').comp 0 hu).mul
      ((pitchA_smooth hv ht).comp 0 hsg)).mul (contDiffAt_const.sub (hq.comp 0 hsg))

end QS.FrontierMarked
