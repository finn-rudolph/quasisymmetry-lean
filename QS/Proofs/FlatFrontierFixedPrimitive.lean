module

public import QS.Proofs.FlatFrontierFixedCommutation
public import QS.Proofs.FlatFrontierFixedSlope
import QS.Proofs.FlatFrontierEstimatesChart
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The transverse derivative of a lifted phase is periodic. Its meridional derivative is obtained
by differentiating scaleT times the normalized T derivative. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped ContDiff

noncomputable def signal (θ γ : Plane → ℝ) (p : Plane) (m : ℝ) :=
  p.1 * chartX θ (0,m) - p.2 * chartX γ (0,m)

theorem lift_partials {L ε : ℝ} (hε : 0 < ε) {f : Plane → ℝ} (h : Lift ε L f) (m : ℝ) :
    HasDerivAt (fun z => dm f (z,m)) (dm (chartX f) (0,m)) 0 ∧
    HasDerivAt (fun z => chartX f (0,z)) (dm (chartX f) (0,m)) m := by
  have hm : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hε.le⟩
  refine ⟨?_,((((h.X hε).smooth (0,m) hm).comp m (f := fun z => ((0:ℝ),z))
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt⟩
  rw [← commute_chart (h.smooth (0,m) hm)]
  exact ((((h.partialM hε).smooth (0,m) hm).comp 0 (f := fun z => (z,m))
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt

variable {d : FlatCollar} (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hG hk hθ

theorem signal_periodic (p : Plane) : Function.Periodic (signal θ γ p) d.L := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  intro m
  have hm : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have H (f : Plane → ℝ) (hf : Lift ε d.L f) :
      chartX f (0,m+d.L) = chartX f (0,m) := by
    simpa only [Prod.mk_add_mk,add_zero] using (hf.X hG.width).step (0,m) hm
  rw [signal,signal,H _ ht,H _ hg]

theorem signal_deriv (m : ℝ) (p : Plane) {r : ℝ}
    (hr : HasDerivAt (fun z => slopeT d θ γ p (z,m)) r 0) :
    HasDerivAt (signal θ γ p) (d.scaleT (0,m) *
      (r - d.frame.ℓ (center d m)*d.frame.k (center d m)*slopeT d θ γ p (0,m))) m := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  obtain ⟨htx,htm⟩ := lift_partials hG.width ht m
  obtain ⟨hgx,hgm⟩ := lift_partials hG.width hg m
  have hs : HasDerivAt (fun r => d.scaleT (r,m)) (chartX d.scaleT (0,m)) 0 :=
    ((((scale_period hv hv.width le_rfl).smooth (0,m) ⟨le_rfl,hv.width.le⟩).comp 0
      (f := fun r => (r,m)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp)).hasDerivAt
  have h := (htx.const_mul p.1).sub (hgx.const_mul p.2)
  have he := deriv_join hG.width h (hs.mul hr) (by
    intro z hz
    have hn := hv.scaleT_ne (y := (z,m)) (in_box hv hG hz)
    change p.1 * dm θ (z,m) - p.2 * dm γ (z,m) =
      d.scaleT (z,m) * (p.1 * ((d.scaleT (z,m))⁻¹ * dm θ (z,m)) -
        p.2 * ((d.scaleT (z,m))⁻¹ * dm γ (z,m)))
    field_simp)
  refine ((htm.const_mul p.1).sub (hgm.const_mul p.2)).congr_deriv ?_
  rw [he,scaleX hv m]
  ring

end QS.FlatFixed
