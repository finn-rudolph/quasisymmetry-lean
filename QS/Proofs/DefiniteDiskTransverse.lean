module

public import QS.Proofs.DefiniteDiskLocal
public import QS.Proofs.DefiniteDiskLevels
import QS.Proofs.DefiniteDiskScale
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! The speed has no zero near the axis (`PrimitiveRanks`, definite case).

`speed_zero_sign`: `ε w(0) > 0`. Along the ray `γ(t) = X(0, t, 0)` the primitive identity gives
`⟨∇Ψ(γ(t)), X_u(γ(t))⟩ = t w(t²/2)`, and `∇Ψ = 0` on the core, so dividing by `t` and letting
`t → 0` gives `w(0) = ⟨X_u, H X_u⟩` with `H = D∇Ψ` at `X(0, 0)`. Since `H K = 0` and `H` is
symmetric, `⟨X_u, H X_u⟩ = ⟨v, H v⟩` for the part `v ⊥ K` of `X_u`, and `v ≠ 0` because `S ≠ 0`.
The definite signature of `PrimitiveRanks` gives `ε⟨v, H v⟩ > 0`.

`exists_local_chart`: on a smaller flux interval `w` has no zero. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk Filter
open scoped ContDiff Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε δ' : ℝ} {d : BoozerDisk}

theorem orientedChart_withFlux (h : IsOrientedChart U Γ B p Φ d) (hδ0 : 0 < δ') (hδ : δ' ≤ d.δ) :
    IsOrientedChart U Γ B p Φ (withFlux d δ') where
  flux_pos := hδ0
  g_pos := h.g_pos
  smooth := h.smooth.mono (domain_withFlux_subset hδ)
  image := (Set.image_mono (domain_withFlux_subset hδ)).trans h.image
  fibers y hy y' hy' := h.fibers y (domain_withFlux_subset hδ hy) y' (domain_withFlux_subset hδ hy')
  positive y hy := h.positive y (domain_withFlux_subset hδ hy)
  base := h.base
  action z hz := h.action z (disk_withFlux_subset hδ hz)
  smooth_radial := h.smooth_radial.mono (domain_withFlux_subset hδ)
  smooth_G := h.smooth_G.mono (fluxes_withFlux_subset hδ)
  smooth_J := h.smooth_J.mono (fluxes_withFlux_subset hδ)
  smooth_speed := h.smooth_speed.mono (fluxes_withFlux_subset hδ)
  smooth_pressure := h.smooth_pressure.mono (fluxes_withFlux_subset hδ)
  pressure y hy := h.pressure y (domain_withFlux_subset hδ hy)
  contravariant y hy := h.contravariant y (domain_withFlux_subset hδ hy)
  longitudinal y hy := h.longitudinal y (domain_withFlux_subset hδ hy)
  covariant_u y hy := h.covariant_u y (domain_withFlux_subset hδ hy)
  covariant_v y hy := h.covariant_v y (domain_withFlux_subset hδ hy)

/-- `ε w(0) > 0`, from the definite Hessian of the primitive on the core. -/
theorem speed_zero_sign (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hsig : HasPrimitiveSignature Γ K Ψ 2 ε)
    (h : IsOrientedChart U Γ B p Φ d) : 0 < ε * d.w 0 := by
  have hE := hF.equilibrium
  have hδ := h.flux_pos
  have hm0 : ((0, 0) : ℝ × ℝ × ℝ) ∈ d.domain := axis_mem_domain hδ 0
  set x₀ := d.X (0, 0) with hx₀
  have hxU : x₀ ∈ U := h.image ⟨_, hm0, rfl⟩
  have hxΓ : x₀ ∈ Γ := h.base
  have hgen : ∀ y ∈ d.domain, d.g • d.Xl y = K (d.X y) := fun y hy =>
    generator_of h.smooth hC.extended.action h.image h.action hy
  have hprim : ∀ y ∈ d.domain, ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ (Ψ ∘ d.X) y v = d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2) := fun y hy v =>
    primitive_of hC.extended.primitive hE.isOpen h.smooth h.image hgen h.contravariant
      h.positive hy v
  have hΨs := hC.extended.primitive.smooth
  have hXd : ∀ y ∈ d.domain, DifferentiableAt ℝ d.X y := fun y hy =>
    (h.smooth.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hy)
  -- the ray `t ↦ (0, t, 0)`
  set r : ℝ → ℝ × ℝ × ℝ := fun t => ((0 : ℝ), ((t, 0) : ℝ × ℝ)) with hr
  have hr0 : r 0 = ((0, 0) : ℝ × ℝ × ℝ) := rfl
  have hrc : Continuous r := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hrd : HasDerivAt r ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ d.domain :=
    hrc.continuousAt.preimage_mem_nhds ((isOpen_domain d).mem_nhds (by rw [hr0]; exact hm0))
  -- `∇Ψ = 0` at the core point
  have hgrad0 : gradient Ψ x₀ = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [← fderiv_eq_inner_gradient, hC.critical _ hxΓ, inner_zero_left]
    rfl
  have hgd : DifferentiableAt ℝ (gradient Ψ) x₀ :=
    ((contDiffOn_gradient hΨs hE.isOpen).differentiableOn (by simp)).differentiableAt
      (hE.isOpen.mem_nhds hxU)
  set H := fderiv ℝ (gradient Ψ) x₀ with hH
  set Xu₀ := d.Xu (0, 0) with hXu₀
  -- `t⁻¹ ∇Ψ(γ(t)) → H X_u`
  have hcomp : HasDerivAt (fun t => gradient Ψ (d.X (r t))) (H Xu₀) 0 := by
    have h1 : HasDerivAt (fun t => d.X (r t)) Xu₀ 0 :=
      (hXd _ hm0).hasFDerivAt.comp_hasDerivAt 0 hrd
    exact hgd.hasFDerivAt.comp_hasDerivAt 0 h1
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • gradient Ψ (d.X (r t))) (𝓝[≠] 0) (𝓝 (H Xu₀)) := by
    have := hasDerivAt_iff_tendsto_slope.1 hcomp
    refine this.congr' (Eventually.of_forall fun t => ?_)
    rw [slope_def_module]
    simp only [sub_zero]
    rw [show d.X (r 0) = x₀ from rfl, hgrad0, sub_zero]
  -- `X_u(γ(t)) → X_u`
  have hXuc : Tendsto (fun t => d.Xu (r t)) (𝓝[≠] 0) (𝓝 Xu₀) := by
    have hc := h.smooth.continuousOn_fderiv_of_isOpen (isOpen_domain d) (by simp)
    have hca : ContinuousAt (fun y => fderiv ℝ d.X y) (r 0) :=
      hc.continuousAt ((isOpen_domain d).mem_nhds (by rw [hr0]; exact hm0))
    have h2 : ContinuousAt (fun t => d.Xu (r t)) 0 :=
      (hca.comp hrc.continuousAt).clm_apply continuousAt_const
    exact h2.tendsto.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto (fun t : ℝ => inner ℝ (t⁻¹ • gradient Ψ (d.X (r t))) (d.Xu (r t)))
      (𝓝[≠] 0) (𝓝 (inner ℝ (H Xu₀) Xu₀)) := hslope.inner hXuc
  -- the same quantity is `w(t²/2)`
  have hval : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      inner ℝ (t⁻¹ • gradient Ψ (d.X (r t))) (d.Xu (r t)) = d.w (t ^ 2 / 2) := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have hXU : d.X (r t) ∈ U := h.image ⟨_, ht, rfl⟩
    have hΨd : DifferentiableAt ℝ Ψ (d.X (r t)) :=
      (hΨs.differentiableOn (by simp)).differentiableAt (hE.isOpen.mem_nhds hXU)
    have e1 := hprim (r t) ht ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
    rw [fderiv_comp _ hΨd (hXd _ ht), ContinuousLinearMap.comp_apply,
      fderiv_eq_inner_gradient] at e1
    rw [real_inner_smul_left]
    change t⁻¹ * inner ℝ (gradient Ψ (d.X (r t))) (fderiv ℝ d.X (r t) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))))
      = _
    rw [e1]
    have hψ : ψ (r t).2 = t ^ 2 / 2 := by simp [hr, ψ, q]
    rw [hψ]
    simp only [hr]
    field_simp
    ring
  -- `w(t²/2) → w(0)`
  have hlimL : Tendsto (fun t : ℝ => d.w (t ^ 2 / 2)) (𝓝[≠] 0) (𝓝 (d.w 0)) := by
    have hωc : ContinuousWithinAt d.omega d.fluxes 0 :=
      h.smooth_speed.continuousOn.continuousWithinAt ⟨le_rfl, hδ⟩
    have hsq : Tendsto (fun t : ℝ => t ^ 2 / 2) (𝓝[≠] 0) (𝓝[d.fluxes] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((continuous_pow 2).div_const (2 : ℝ)).tendsto (0 : ℝ)
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds hev] with t ht
        refine ⟨by positivity, ?_⟩
        have h2 : ψ ((t, 0) : ℝ × ℝ) < d.δ := ht.2
        have h3 : ψ ((t, 0) : ℝ × ℝ) = t ^ 2 / 2 := by simp [ψ, q]
        rw [h3] at h2
        exact h2
    exact (hωc.tendsto.comp hsq).const_mul d.g
  have hw0 : d.w 0 = inner ℝ (H Xu₀) Xu₀ :=
    tendsto_nhds_unique hlimL (hlimR.congr' hval)
  -- the definite Hessian
  have hP : primitiveHessian Ψ x₀ = H := rfl
  have hHk : H (K x₀) = 0 := by rw [← hP]; exact hsig.tangent _ hxΓ
  have hsym : ∀ u v : E3, inner ℝ u (H v) = inner ℝ v (H u) := by
    rw [← hP]; exact hsig.symmetric _ hxΓ
  set k := K x₀ with hk
  set c := inner ℝ Xu₀ k / inner ℝ k k with hc
  set v := Xu₀ - c • k with hv
  have hvk : inner ℝ v k = 0 := by
    rw [hv, inner_sub_left, real_inner_smul_left]
    by_cases hk0 : inner ℝ k k = 0
    · rw [hk0, mul_zero, sub_zero]
      have : k = 0 := inner_self_eq_zero.1 hk0
      rw [this, inner_zero_right]
    · rw [hc]
      field_simp
      ring
  have hv0 : v ≠ 0 := by
    intro hv0
    have hXu : Xu₀ = (c * d.g) • d.Xl (0, 0) := by
      rw [hv, sub_eq_zero] at hv0
      rw [hv0, hk, ← hgen _ hm0, smul_smul]
    have hS := h.positive _ hm0
    have h0 : inner ℝ (d.Xl (0, 0)) (cross (d.Xv (0, 0)) (d.Xl (0, 0))) = 0 := by
      rw [real_inner_comm]; exact inner_cross_self_right _ _
    have : d.S (0, 0) = inner ℝ Xu₀ (cross (d.Xv (0, 0)) (d.Xl (0, 0))) := rfl
    rw [this, hXu, real_inner_smul_left, h0, mul_zero] at hS
    exact lt_irrefl _ hS
  have hvHv : inner ℝ v (H v) = inner ℝ Xu₀ (H Xu₀) := by
    have hkH : inner ℝ k (H Xu₀) = 0 := by rw [hsym, hHk, inner_zero_right]
    rw [hv, map_sub, map_smul, hHk, smul_zero, sub_zero, inner_sub_left, real_inner_smul_left,
      hkH, mul_zero, sub_zero]
  have hdef := hsig.definite rfl _ hxΓ v hvk hv0
  rw [hP, hvHv] at hdef
  rw [hw0, real_inner_comm]
  exact hdef

/-- On a smaller flux interval the speed has no zero. -/
theorem exists_local_chart (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (hsig : HasPrimitiveSignature Γ K Ψ 2 ε)
    (h : IsOrientedChart U Γ B p Φ d) : ∃ d' : BoozerDisk, IsLocalChart U Γ B p Φ d' := by
  have h0 := speed_zero_sign hF hC hsig h
  have hc : ContinuousWithinAt (fun x => ε * d.w x) d.fluxes 0 :=
    (continuousOn_const.mul (continuousOn_const.mul h.smooth_speed.continuousOn)) 0
      ⟨le_rfl, h.flux_pos⟩
  have hev : ∀ᶠ x in 𝓝[d.fluxes] (0 : ℝ), 0 < ε * d.w x := hc.tendsto.eventually (lt_mem_nhds h0)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hδ' : 0 < min η d.δ := lt_min hη h.flux_pos
  refine ⟨withFlux d (min η d.δ),
    { toIsOrientedChart := orientedChart_withFlux h hδ' (min_le_right _ _), transverse := ?_ }⟩
  intro x hx hw
  have hxb : x ∈ Metric.ball (0 : ℝ) η ∩ d.fluxes := by
    refine ⟨?_, hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hpos : 0 < ε * d.w x := hball hxb
  change d.w x = 0 at hw
  rw [hw, mul_zero] at hpos
  exact lt_irrefl _ hpos

end QS.DefiniteDisk
