module

public import QS.Proofs.FlatFrontierDirections
import QS.Proofs.FlatFrontierEstimatesStar
import QS.Proofs.FlatFrontierMean
import QS.Proofs.ZeroJoinTorus
import QS.Lib.Vector3
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.ZeroJoinMeridianPitch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Regularity of the reference meridian on an open neighbourhood of the closed collar. -/

@[expose] public section

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff

noncomputable def regularSet (d : FlatCollar) := {x ∈ d.W | gradient d.mean x ≠ 0}

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem Valid.open_flux : IsOpen (d.Ψ '' d.V) := by
  obtain ⟨p,hp,hd,he⟩ := hv.radial
  have hl := hv.frontier.band.label
  rw [show d.Ψ '' d.V = p '' d.I by
    conv_rhs => rw [← hl.image_eq, image_image]
    exact Set.image_congr he]
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have ht := (hp.contDiffAt (hl.interval_open.mem_nhds hz)).hasStrictDerivAt
    (hd z hz) (by simp)
  rw [← ht.map_nhds_eq (hv.positive z hz).ne']
  exact image_mem_map (hl.interval_open.mem_nhds hz)

theorem Valid.regular : d.frame.Regular d.regularSet := by
  have hs := d.mean_smooth hv
  have he := hv.frontier.unit
  refine ⟨?_,he,?_,?_,hs.mono (fun _ hx => hx.1),?_,fun x hx => hv.off_axis x hx.1,
    fun _ hx => hx.2⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    have hg := (contDiffOn_gradient hs hv.op).continuousOn.continuousAt (hv.op.mem_nhds hx.1)
    exact inter_mem (hv.op.mem_nhds hx.1) (hg.eventually_ne hx.2)
  · intro x hx φ
    refine ⟨hv.stable x hx.1 φ, norm_pos_iff.mp ?_⟩
    change 0 < ‖gradient d.mean (rotatePoint d.o d.e φ x)‖
    have h := FlatFrontierMean.gradient_mean_equivariant he hv.op hv.stable hs x hx.1 φ
    change gradient d.mean _ = rotateVector d.e φ (gradient d.mean x) at h
    rw [h, norm_rotateVector he]
    exact norm_pos_iff.mpr hx.2
  · intro x φ
    change d.mean (rotatePoint d.o d.e φ x) = d.mean x
    rw [mean, FlatFrontierMean.actionMean_eq_orbitMean]
    exact orbitMean_rotatePoint he d.o d.Ψ x φ
  · intro x hx
    obtain ⟨v,-,hv'⟩ := d.mean_mem_orbit hv hx.1
    exact hv.profile.contDiffAt (hv.open_flux.mem_nhds ⟨_,hv.sub (hv.stable x hx.1 v),hv'⟩)

theorem Valid.regular_chart {y} (hy : y ∈ d.box) : d.χ y ∈ d.regularSet :=
  ⟨(hv.chart y hy).2.2.1,(hv.chart y hy).2.2.2.2⟩

theorem Valid.regular_slab {a} (ha : a ≤ d.ε) : d.slab a ⊆ d.regularSet := by
  rintro _ ⟨y,hy,rfl⟩
  exact hv.regular_chart (d.mem_box_of_strip hv ha hy)

theorem Valid.frame_star {x} (hx : x ∈ d.regularSet) : d.frame.star x = d.star x := by
  have h := hv.regular
  have hr := pow_ne_zero 2 (h.rho_pos hx).ne'
  calc
    d.frame.star x = (d.frame.ρ x ^ 2)⁻¹ • (d.frame.ρ x ^ 2 • d.frame.star x) :=
      (inv_smul_smul₀ hr _).symm
    _ = _ := by rw [h.star_reconstruction hx]; rfl

theorem Valid.flow_eq {y} (hy : y ∈ d.box) :
    fderiv ℝ d.χ y (1,0,0) = d.frame.X (d.χ y) := by
  rw [hv.flow _ hy, Meridian.X, Meridian.N, smul_smul, Meridian.ℓ, ← pow_two, inv_pow]
  rfl

theorem Valid.radial_deriv {r m φ : ℝ} (hr : r ∈ Icc (-d.ε) d.ε) :
    HasDerivAt (fun z => d.χ (z,m,φ)) (d.frame.X (d.χ (r,m,φ))) r := by
  have hy : (r,m,φ) ∈ d.box := ⟨hr,trivial⟩
  rw [← hv.flow_eq hy]
  exact ((hv.chart _ hy).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ (m,φ)))

theorem Valid.meridian_deriv {r m φ : ℝ} (hr : r ∈ Icc (-d.ε) d.ε) :
    HasDerivAt (fun z => d.χ (r,z,φ)) (fderiv ℝ d.χ (r,m,φ) (0,1,0)) m := by
  have hy : (r,m,φ) ∈ d.box := ⟨hr,trivial⟩
  exact ((hv.chart _ hy).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt m
    ((hasDerivAt_const m r).prodMk ((hasDerivAt_id' m).prodMk (hasDerivAt_const m φ)))

theorem Valid.base_smooth {y : ℝ × ℝ} (hy : y.1 ∈ Icc (-d.ε) d.ε) :
    ContDiffAt ℝ ∞ d.base y :=
  (hv.chart (y.1,y.2,0) ⟨hy,trivial⟩).1.comp y
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

end QS.FlatCollar
