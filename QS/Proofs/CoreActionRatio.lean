module

public import QS.Defs.AngularAction
import QS.Lib.Vector3
import QS.Lib.SmoothFlowBasic
import QS.Lib.SmoothFlowGlobal
import QS.Lib.SmoothFlowProps
import QS.Lib.ParametricIntegral
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AxialStrengthCurve
import QS.Proofs.AxialStrengthCore
import QS.Proofs.AxialStrengthFlow
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionPrimitive
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The ratio primitive `ρ` across the core.

* `exists_time_not_mem`: a curve leaving a point of the axis in a direction outside the tangent
  cone of the axis leaves the axis at arbitrarily small positive times.
* `dense_compl_image_plane`: the `C¹` image of an open set of `ℝ²` has dense complement in `E3`.
* `exists_local_extension_of_drift`: near an axis point where a field `Z` is transverse to the
  axis, a function `g` off the axis with `dg(Z) = -G` (`G` smooth) extends smoothly:
  `g(z) = g(P_t z) + ∫₀ᵗ G(P_τ z) dτ` along the flow of `Z`, first for flow segments avoiding the
  axis, then by density (the others start on a two-dimensional sweep).
* `exists_local_extension_transport`: a local smooth extension of a function of an invariant
  label is carried around the axis by the flow of `B`.
* `exists_core_ratio_primitive`: Apply both extensions at a curved axis point with
  `Z = Z_F = B × ∇F`, `G = BF` and the potential identity `G = -(a/A)(s) Z_F s`
  (`Axial.action_potential`). -/

public section

namespace QS.CoreAction

open Set Filter Topology Metric
open scoped ContDiff

/-! ### Elementary pieces -/

theorem inner_self_cross (a b : E3) : inner ℝ a (cross a b) = 0 := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- A smooth reparametrization of `[0, 1]` onto `[0, T]` with values in `[0, T]` everywhere. -/
theorem exists_time_reparam {T : ℝ} (hT : 0 ≤ T) :
    ∃ θ θ' : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ' ∧ (∀ τ, HasDerivAt θ (θ' τ) τ) ∧
      θ 0 = 0 ∧ θ 1 = T ∧ ∀ τ, θ τ ∈ Icc 0 T := by
  refine ⟨fun τ => T * Real.sin (Real.pi * τ / 2) ^ 2,
    fun τ => T * (2 * Real.sin (Real.pi * τ / 2) * (Real.cos (Real.pi * τ / 2) * (Real.pi / 2))),
    by fun_prop, by fun_prop, fun τ => ?_, by simp, by simp, fun τ => ⟨by positivity, ?_⟩⟩
  · have h1 : HasDerivAt (fun τ : ℝ => Real.pi * τ / 2) (Real.pi / 2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul Real.pi).div_const 2
    have h2 := (((Real.hasDerivAt_sin _).comp τ h1).pow 2).const_mul T
    convert h2 using 1
    · norm_num [Function.comp_def]
    · show T * (2 * Real.sin (Real.pi * τ / 2) * (Real.cos (Real.pi * τ / 2) * (Real.pi / 2))) =
        T * (((2 : ℕ) : ℝ) * Real.sin (Real.pi * τ / 2) ^ (2 - 1) *
          (Real.cos (Real.pi * τ / 2) * (Real.pi / 2)))
      norm_num
  · calc T * Real.sin (Real.pi * τ / 2) ^ 2 ≤ T * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) hT
      _ = T := mul_one T

/-- A curve leaving `x₀` with velocity `v ≠ 0`, where `v` lies outside the tangent cone of `Γ` at
`x₀`, is off `Γ` at arbitrarily small positive times. -/
theorem exists_time_not_mem {Γ : Set E3} {x₀ v : E3} {f : ℝ → E3} (hf : HasDerivAt f v 0)
    (hf0 : f 0 = x₀) (hv : v ≠ 0)
    (hcone : ∀ ε > 0, ∃ r > 0, ∀ y ∈ Γ, ‖y - x₀‖ < r → |inner ℝ (y - x₀) v| ≤ ε * ‖y - x₀‖) :
    ∀ η > 0, ∃ t ∈ Ioo 0 η, f t ∉ Γ := by
  intro η hη
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set c := ‖v‖ / 4 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨r, hr, hcone'⟩ := hcone c hc0
  have hfc := hf.continuousAt
  rw [hasDerivAt_iff_isLittleO] at hf
  have h2 := hf.def hc0
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (f t) (f 0) < r := Metric.tendsto_nhds.1 hfc.tendsto r hr
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  set t := min δ η / 2 with ht
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by
    have := min_le_left δ η
    linarith
  have htη : t < η := by
    have := min_le_right δ η
    linarith
  refine ⟨t, ⟨ht0, htη⟩, fun hmem => ?_⟩
  obtain ⟨h2t, h3t⟩ := hball (show dist t 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
  rw [hf0] at h2t h3t
  rw [dist_eq_norm] at h3t
  have hk := hcone' (f t) hmem h3t
  set w := f t - x₀ - (t - 0) • v with hw
  have hwn : ‖w‖ ≤ c * t := by
    have := h2t
    rwa [sub_zero, Real.norm_eq_abs, abs_of_pos ht0] at this
  have hsplit : f t - x₀ = t • v + w := by rw [hw, sub_zero]; abel
  have e1 : inner ℝ (f t - x₀) v = t * ‖v‖ ^ 2 + inner ℝ w v := by
    rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have e2 : |inner ℝ w v| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
  have e3 : ‖f t - x₀‖ ≤ t * ‖v‖ + ‖w‖ := by
    rw [hsplit]
    calc ‖t • v + w‖ ≤ ‖t • v‖ + ‖w‖ := norm_add_le _ _
      _ = t * ‖v‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have e4 : t * ‖v‖ ^ 2 - ‖w‖ * ‖v‖ ≤ c * ‖f t - x₀‖ := by
    have := neg_abs_le (inner ℝ w v)
    have := le_abs_self (inner ℝ (f t - x₀) v)
    linarith
  have e5 : c * ‖f t - x₀‖ ≤ c * (t * ‖v‖ + c * t) :=
    mul_le_mul_of_nonneg_left (e3.trans (by linarith)) hc0.le
  have e6 : ‖w‖ * ‖v‖ ≤ c * t * ‖v‖ := mul_le_mul_of_nonneg_right hwn hn.le
  have key : t * ‖v‖ ^ 2 ≤ c * t * ‖v‖ + c * (t * ‖v‖ + c * t) := by linarith
  rw [hc] at key
  nlinarith [mul_pos ht0 (pow_pos hn 2)]

/-- The `C¹` image of an open subset of the plane has dense complement in `E3`. -/
theorem dense_compl_image_plane {Q : ℝ × ℝ → E3} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hQ : ContDiffOn ℝ 1 Q D) : Dense (Q '' D)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  have h2 : dimH (univ : Set (ℝ × ℝ)) = 2 := by
    rw [Real.dimH_univ_eq_finrank]
    simp
  calc dimH (Q '' D) ≤ dimH D := dimH_image_le_of_locally_lipschitzOn fun q hq => by
        obtain ⟨C, t, ht, hL⟩ := (hQ.contDiffAt (hD.mem_nhds hq)).exists_lipschitzOnWith
        exact ⟨C, t, nhdsWithin_le_nhds ht, hL⟩
    _ ≤ dimH (univ : Set (ℝ × ℝ)) := dimH_mono (subset_univ _)
    _ < (Module.finrank ℝ E3 : ENNReal) := by
        rw [h2, finrank_euclideanSpace, Fintype.card_fin]
        norm_num

/-! ### Extension near a transverse point -/

/-- **Local extension along a transverse drift.** Let `Z` and `G` be smooth on an open `Ω`, and
let `g` be smooth on an open `O ⊆ Ω` with `dg(Z) = -G` there. If `ball x₀ r₀ \ Γ ⊆ O` for a point
`x₀` of a `C¹` closed curve `Γ`, and `Z x₀ ≠ 0` lies outside the tangent cone of `Γ` at `x₀`, then
`g` extends smoothly to a neighbourhood of `x₀`. -/
theorem exists_local_extension_of_drift {Ω O Γ : Set E3} (hΩ : IsOpen Ω) {Z : E3 → E3}
    (hZ : ContDiffOn ℝ ∞ Z Ω) {G g : E3 → ℝ} (hG : ContDiffOn ℝ ∞ G Ω) (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hgZ : ∀ y ∈ O, fderiv ℝ g y (Z y) = -G y)
    {γ : ℝ → E3} (hγ : ContDiff ℝ 1 γ) (hΓ : range γ = Γ) (hΓc : IsClosed Γ)
    {x₀ : E3} (hx₀Ω : x₀ ∈ Ω) {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball x₀ r₀ \ Γ ⊆ O)
    (hZ0 : Z x₀ ≠ 0)
    (hcone : ∀ ε > 0, ∃ r > 0, ∀ y ∈ Γ, ‖y - x₀‖ < r → |inner ℝ (y - x₀) (Z x₀)| ≤ ε * ‖y - x₀‖) :
    ∃ W : Set E3, IsOpen W ∧ x₀ ∈ W ∧ ∃ f : E3 → ℝ, ContDiffOn ℝ ∞ f W ∧ EqOn f g (W \ Γ) := by
  have hZ1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 Z x := fun x hx =>
    (hZ.contDiffAt (hΩ.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨ε, hε, r, hr, ψ, hψ, -⟩ := SmoothFlow.exists_local_flow hΩ hx₀Ω (hZ1 x₀ hx₀Ω)
  have hψs : ContDiffOn ℝ ∞ ψ (Ioo (-ε) ε ×ˢ ball x₀ r) :=
    SmoothFlow.contDiffOn_infty_of_isFlow hΩ hZ isOpen_ball ⟨by linarith, hε⟩ hψ
  have hdom : IsOpen (Ioo (-ε) ε ×ˢ ball x₀ r) := isOpen_Ioo.prod isOpen_ball
  have hψ0 : ψ (0, x₀) = x₀ := (hψ x₀ (mem_ball_self hr)).1
  set r₀' := min r₀ r with hr₀'
  have hr₀'0 : 0 < r₀' := lt_min hr₀ hr
  have hψc : ContinuousAt ψ (0, x₀) :=
    hψs.continuousOn.continuousAt (hdom.mem_nhds ⟨⟨by linarith, hε⟩, mem_ball_self hr⟩)
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hψc r₀' hr₀'0
  set η := min δ ε with hη
  set r₁ := min δ r₀' with hr₁
  have hη0 : 0 < η := lt_min hδ hε
  have hr₁0 : 0 < r₁ := lt_min hδ hr₀'0
  have hsmall : ∀ t z, |t| < η → z ∈ ball x₀ r₁ → ψ (t, z) ∈ ball x₀ r₀' := by
    intro t z ht hz
    have h1 : dist (t, z) (0, x₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (lt_of_lt_of_le ht (min_le_left _ _))
        (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _))
    have := hδψ h1
    rwa [hψ0] at this
  have hball' : ∀ y ∈ ball x₀ r₀', y ∉ Γ → y ∈ O := fun y hy hyΓ =>
    hball ⟨ball_subset_ball (min_le_left _ _) hy, hyΓ⟩
  have hr₁r₀' : ball x₀ r₁ ⊆ ball x₀ r₀' := ball_subset_ball (min_le_right _ _)
  have hr₁r : ball x₀ r₁ ⊆ ball x₀ r :=
    hr₁r₀'.trans (ball_subset_ball (min_le_right _ _))
  have hr₀'r : ball x₀ r₀' ⊆ ball x₀ r := ball_subset_ball (min_le_right _ _)
  -- a time at which the flow line of `x₀` is off the curve
  have hd0 : HasDerivAt (fun t => ψ (t, x₀)) (Z x₀) 0 := by
    have := ((hψ x₀ (mem_ball_self hr)).2 0 ⟨by linarith, hε⟩).2
    rwa [hψ0] at this
  obtain ⟨t', ⟨ht'0, ht'η⟩, hnot⟩ := exists_time_not_mem hd0 hψ0 hZ0 hcone η hη0
  have ht'ε : t' < ε := lt_of_lt_of_le ht'η (min_le_right _ _)
  have ht'I : t' ∈ Ioo (-ε) ε := ⟨by linarith, ht'ε⟩
  have hc' : ContinuousAt (fun z => ψ (t', z)) x₀ :=
    (hψs.continuousOn.continuousAt (hdom.mem_nhds ⟨ht'I, mem_ball_self hr⟩)).comp
      (f := fun z => (t', z)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.1 (hc'.preimage_mem_nhds
    (hΓc.isOpen_compl.mem_nhds hnot))
  set r₃ := min r₂ r₁ with hr₃
  have hr₃0 : 0 < r₃ := lt_min hr₂ hr₁0
  set W := ball x₀ r₃ with hW
  have hW₁ : ∀ z ∈ W, z ∈ ball x₀ r₁ := fun z hz => ball_subset_ball (min_le_right _ _) hz
  have hW₂ : ∀ z ∈ W, ψ (t', z) ∉ Γ := fun z hz => hr₂sub (ball_subset_ball (min_le_left _ _) hz)
  -- the time reparametrization
  obtain ⟨θ, θ', hθs, hθ's, hθd, hθ0, hθ1, hθr⟩ := exists_time_reparam ht'0.le
  have habs : ∀ τ, |θ τ| < η := fun τ => by
    rw [abs_of_nonneg (hθr τ).1]
    exact lt_of_le_of_lt (hθr τ).2 ht'η
  have hθI : ∀ τ, θ τ ∈ Ioo (-ε) ε := fun τ =>
    ⟨by linarith [(hθr τ).1], lt_of_le_of_lt (hθr τ).2 ht'ε⟩
  -- the extension
  set k : E3 × ℝ → ℝ := fun q => θ' q.2 * G (ψ (θ q.2, q.1)) with hk
  have hks : ContDiffOn ℝ ∞ k (W ×ˢ univ) := by
    have hm1 : MapsTo (fun q : E3 × ℝ => (θ q.2, q.1)) (W ×ˢ univ) (Ioo (-ε) ε ×ˢ ball x₀ r) :=
      fun q hq => ⟨hθI q.2, hr₁r (hW₁ q.1 hq.1)⟩
    have hm2 : MapsTo (fun q : E3 × ℝ => ψ (θ q.2, q.1)) (W ×ˢ univ) Ω := fun q hq =>
      ((hψ q.1 (hr₁r (hW₁ q.1 hq.1))).2 (θ q.2) (hθI q.2)).1
    exact (hθ's.comp contDiff_snd).contDiffOn.mul
      (hG.comp (hψs.comp ((hθs.comp contDiff_snd).prodMk contDiff_fst).contDiffOn hm1) hm2)
  set f : E3 → ℝ := fun z => g (ψ (t', z)) + ∫ τ in (0 : ℝ)..1, k (z, τ) with hf
  have hfs : ContDiffOn ℝ ∞ f W := by
    have hm : MapsTo (fun z => ψ (t', z)) W O := fun z hz =>
      hball' _ (hsmall t' z (by rw [abs_of_pos ht'0]; exact ht'η) (hW₁ z hz)) (hW₂ z hz)
    exact (hg.comp (hψs.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun z hz => ⟨ht'I, hr₁r (hW₁ z hz)⟩) hm).add
      (contDiffOn_paramIntegral_infty isOpen_ball hks)
  refine ⟨W, isOpen_ball, mem_ball_self hr₃0, f, hfs, ?_⟩
  -- the formula on flow segments avoiding the curve
  have hgood : ∀ z ∈ W, (∀ t ∈ Icc 0 t', ψ (t, z) ∉ Γ) → f z = g z := by
    intro z hz hS
    have hzr : z ∈ ball x₀ r := hr₁r (hW₁ z hz)
    have hmem : ∀ τ, ψ (θ τ, z) ∈ O := fun τ =>
      hball' _ (hsmall _ _ (habs τ) (hW₁ z hz)) (hS _ (hθr τ))
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => g (ψ (θ τ, z))) (-k (z, τ)) τ := by
      intro τ _
      have hp : HasDerivAt (fun τ => ψ (θ τ, z)) (θ' τ • Z (ψ (θ τ, z))) τ :=
        ((hψ z hzr).2 (θ τ) (hθI τ)).2.scomp τ (hθd τ)
      have hgd : HasFDerivAt g (fderiv ℝ g (ψ (θ τ, z))) (ψ (θ τ, z)) :=
        ((hg.contDiffAt (hO.mem_nhds (hmem τ))).differentiableAt (by simp)).hasFDerivAt
      have := hgd.comp_hasDerivAt τ hp
      refine this.congr_deriv ?_
      rw [map_smul, smul_eq_mul, hgZ _ (hmem τ)]
      simp only [hk]
      ring
    have hcont : Continuous (fun τ => -k (z, τ)) :=
      (hks.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun τ => ⟨hz, mem_univ _⟩).neg
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_neg] at hint
    simp only [hθ0, hθ1, (hψ z hzr).1] at hint
    show g (ψ (t', z)) + ∫ τ in (0 : ℝ)..1, k (z, τ) = g z
    linarith
  -- the other starting points lie on a two-dimensional sweep of the curve
  set D : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (-ε) ε ∧ γ q.2 ∈ ball x₀ r} with hD
  set Q : ℝ × ℝ → E3 := fun q => ψ (-q.1, γ q.2) with hQ
  have hDo : IsOpen D :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_ball.preimage (hγ.continuous.comp continuous_snd))
  have hQs : ContDiffOn ℝ 1 Q D :=
    (hψs.of_le (WithTop.coe_le_coe.2 le_top)).comp
      ((contDiff_fst.neg.prodMk (hγ.comp contDiff_snd)).contDiffOn)
      fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have hbad : ∀ z ∈ W, z ∉ Q '' D → ∀ t ∈ Icc 0 t', ψ (t, z) ∉ Γ := by
    intro z hz hzQ t ht hΓt
    apply hzQ
    have hzr : z ∈ ball x₀ r := hr₁r (hW₁ z hz)
    rw [← hΓ] at hΓt
    obtain ⟨u, hu⟩ := hΓt
    have htI : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 ht'ε⟩
    have hψt : ψ (t, z) ∈ ball x₀ r := hr₀'r (hsmall t z
      (by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 ht'η) (hW₁ z hz))
    refine ⟨(t, u), ⟨htI, hu ▸ hψt⟩, ?_⟩
    show ψ (-t, γ u) = z
    rw [hu, ← SmoothFlow.IsFlow.add_time hZ1 ⟨by linarith, hε⟩ hψ hzr htI hψt
      ⟨by linarith [htI.2], by linarith [htI.1]⟩ (by rw [neg_add_cancel]; exact ⟨by linarith, hε⟩),
      neg_add_cancel, (hψ z hzr).1]
  have hdense := dense_compl_image_plane hDo hQs
  have hWo : IsOpen (W \ Γ) := isOpen_ball.sdiff hΓc
  have hWO : W \ Γ ⊆ O := fun z hz => hball' _ (hr₁r₀' (hW₁ z hz.1)) hz.2
  refine Set.EqOn.of_subset_closure (s := (W \ Γ) ∩ (Q '' D)ᶜ) ?_
    (hfs.continuousOn.mono sdiff_subset) (hg.continuousOn.mono hWO) inter_subset_left
    (hdense.open_subset_closure_inter hWo)
  rintro z ⟨⟨hzW, -⟩, hzQ⟩
  exact hgood z hzW (hbad z hzW hzQ)

/-! ### Transport around the axis -/

/-- **Transport by the field.** If a function `R ∘ s` of a label invariant under `B` off the
axis has a smooth extension near one point of the axis (a periodic orbit of `B`), it has one near
every point of the axis: compose with the flow of `-B` back to the first point. -/
theorem exists_local_extension_transport {Ω Γ : Set E3} (hΩ : IsOpen Ω) {B : E3 → E3}
    (hB : ContDiffOn ℝ ∞ B Ω) {γ : ℝ → E3} {L : ℝ} (hγ : IsClosedCurve γ L) (hΓ : range γ = Γ)
    (hΓΩ : Γ ⊆ Ω) (hder : ∀ t, HasDerivAt γ (B (γ t)) t) {s : E3 → ℝ}
    (hs : ∀ y ∈ Ω \ Γ, HasFDerivAt s (fderiv ℝ s y) y)
    (hsB : ∀ y ∈ Ω \ Γ, fderiv ℝ s y (B y) = 0) {R : ℝ → ℝ} {x₀ : E3} {W : Set E3}
    (hW : IsOpen W) (hx₀W : x₀ ∈ W) (hx₀ : x₀ ∈ Γ) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f W)
    (hfW : ∀ z ∈ W \ Γ, f z = R (s z)) {x : E3} (hx : x ∈ Γ) :
    ∃ W' : Set E3, IsOpen W' ∧ x ∈ W' ∧ ∃ f' : E3 → ℝ, ContDiffOn ℝ ∞ f' W' ∧
      ∀ z ∈ W' \ Γ, f' z = R (s z) := by
  rw [← hΓ] at hx₀ hx
  obtain ⟨τ₀, rfl⟩ := hx₀
  obtain ⟨σ, rfl⟩ := hx
  obtain ⟨n, hn⟩ := exists_nat_ge ((τ₀ - σ) / L)
  have hγσ' : γ (σ + n * L) = γ σ := hγ.periodic.nat_mul n σ
  have hT : 0 ≤ σ + n * L - τ₀ := by
    have := (div_le_iff₀ hγ.period_pos).1 hn
    linarith
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = σ + n * L := ⟨_, rfl⟩
  rw [← hσ'] at hγσ' hT
  obtain ⟨T, hTdef⟩ : ∃ T, T = σ' - τ₀ := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hVs : ContDiffOn ℝ ∞ (fun y => -B y) Ω := hB.neg
  have hV1 : ∀ y ∈ Ω, ContDiffAt ℝ 1 (fun y => -B y) y := fun y hy =>
    (hVs.contDiffAt (hΩ.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hmemΓ : ∀ u, γ u ∈ Ω := fun u => hΓΩ (hΓ ▸ mem_range_self u)
  have hback : ∀ c : ℝ, ∀ t, HasDerivAt (fun t => γ (c - t)) (-B (γ (c - t))) t := by
    intro c t
    have h := (hder (c - t)).scomp t ((hasDerivAt_id' t).const_sub c)
    rw [neg_one_smul] at h
    exact h
  obtain ⟨N', hN', hxN', δ, hδ, φ, hφ, -⟩ := SmoothFlow.exists_flow_along 0 hΩ hVs hT
    (x₀ := γ σ) (γ := fun t => γ (σ' - t))
    (fun τ _ => ⟨(hback σ' τ).hasDerivWithinAt, hmemΓ _⟩) (by simp only [sub_zero, hγσ'])
  have hφs : ContDiffOn ℝ ∞ φ (Ioo (-δ) (T + δ) ×ˢ N') :=
    SmoothFlow.contDiffOn_infty_of_isFlow hΩ hVs hN' ⟨by linarith, by linarith⟩ hφ
  have hTI : T ∈ Ioo (-δ) (T + δ) := ⟨by linarith, by linarith⟩
  have h0I : (0 : ℝ) ∈ Ioo (-δ) (T + δ) := ⟨by linarith, by linarith⟩
  have hφx : φ (T, γ σ) = γ τ₀ := by
    have := SmoothFlow.eqOn_Ioo_of_ode hV1 h0I (f := fun t => φ (t, γ σ))
      (g := fun t => γ (σ' - t))
      (fun t ht => ⟨((hφ _ hxN').2 t ht).2, ((hφ _ hxN').2 t ht).1⟩)
      (fun t _ => ⟨hback σ' t, hmemΓ _⟩) (by simp only [(hφ _ hxN').1, sub_zero, hγσ']) hTI
    simp only at this
    rw [this, hTdef, sub_sub_cancel]
  have hoff : ∀ z ∈ N', z ∉ range γ → ∀ t ∈ Ioo (-δ) (T + δ), φ (t, z) ∉ range γ := by
    rintro z hz hzΓ t ht ⟨u, hu⟩
    have := SmoothFlow.eqOn_Ioo_of_ode hV1 ht (f := fun t => φ (t, z))
      (g := fun t' => γ (u + t - t'))
      (fun t' ht' => ⟨((hφ _ hz).2 t' ht').2, ((hφ _ hz).2 t' ht').1⟩)
      (fun t' _ => ⟨hback (u + t) t', hmemΓ _⟩) (by simp only [add_sub_cancel_right, hu]) h0I
    simp only [(hφ _ hz).1, sub_zero] at this
    exact hzΓ ⟨u + t, this.symm⟩
  have hinv : ∀ z ∈ N', z ∉ range γ → s (φ (T, z)) = s z := by
    intro z hz hzΓ
    have hfl : SmoothFlow.IsFlow (fun y => -B y) (Ω \ range γ) φ (-δ) (T + δ) {z} := by
      rintro _ rfl
      exact ⟨(hφ _ hz).1, fun t ht =>
        ⟨⟨((hφ _ hz).2 t ht).1, hoff _ hz hzΓ t ht⟩, ((hφ _ hz).2 t ht).2⟩⟩
    have := hfl.first_integral h0I (F := s) (F' := fun y => fderiv ℝ s y) (c := 0)
      (fun y hy => hs y (hΓ ▸ hy)) (fun y hy => by simp [map_neg, hsB y (hΓ ▸ hy)])
      (mem_singleton z) hTI
    simpa using this
  have hgs : ContDiffOn ℝ ∞ (fun z => φ (T, z)) N' :=
    hφs.comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hTI, hz⟩
  refine ⟨N' ∩ (fun z => φ (T, z)) ⁻¹' W, hgs.continuousOn.isOpen_inter_preimage hN' hW,
    ⟨hxN', ?_⟩, f ∘ (fun z => φ (T, z)), hf.comp (hgs.mono inter_subset_left) fun z hz => hz.2,
    fun z hz => ?_⟩
  · show φ (T, γ σ) ∈ W
    rw [hφx]
    exact hx₀W
  · have hzΓ : z ∉ range γ := hΓ ▸ hz.2
    have hgz : φ (T, z) ∉ range γ := hoff z hz.1.1 hzΓ T hTI
    show f (φ (T, z)) = R (s z)
    rw [hfW _ ⟨hz.1.2, hΓ ▸ hgz⟩, hinv z hz.1.1 hzΓ]

/-! ### The ratio primitive -/

/-- Near the core the pairing profile does not vanish, and the primitive `ρ = R(s)` of
`(a/A)(s) ds` extends smoothly across the core. -/
theorem exists_core_ratio_primitive {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hF : IsAngularFilling U Γ B p s I) {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ}
    {A a : ℝ → ℝ} (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∃ (N : Set E3) (ρ : E3 → ℝ) (R : ℝ → ℝ), IsOpen N ∧ Γ ⊆ N ∧ N ⊆ U ∧
      ContDiffOn ℝ ∞ ρ N ∧
      ∀ y ∈ N \ Γ, A (s y) ≠ 0 ∧ ρ y = R (s y) ∧ HasDerivAt R (a (s y) / A (s y)) (s y) := by
  obtain ⟨t₀, -, hA, t₁, ht₁, ht₁₀, -, hR', hpot⟩ := Axial.action_potential hF hR
  have hU := hF.equilibrium.isOpen
  have hV := isOpen_diff_core hF
  obtain ⟨R, hRd⟩ : ∃ R : ℝ → ℝ, ∀ t ∈ I, t < t₁ → HasDerivAt R (a t / A t) t :=
    ⟨fun u => -∫ w in t₁..u, -(a w / A w), fun t ht htt => by
      have h := (hR' t ht htt).neg
      rw [neg_neg] at h
      exact h⟩
  have hDo : IsOpen (I ∩ Iio t₁) := hF.label.interval_open.inter isOpen_Iio
  have hRs : ContDiffOn ℝ ∞ R (I ∩ Iio t₁) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen hDo]
    refine ⟨fun t ht => (hRd t ht.1 ht.2).differentiableAt.differentiableWithinAt, ?_⟩
    have hq : ContDiffOn ℝ ∞ (fun t => a t / A t) (I ∩ Iio t₁) :=
      (hR.speed_smooth.mono inter_subset_left).div (hR.pairing_smooth.mono inter_subset_left)
        fun t ht => hA t ht.1 (ht.2.trans ht₁₀)
    exact hq.congr fun t ht => (hRd t ht.1 ht.2).deriv
  have hsI : ∀ y ∈ U \ Γ, s y ∈ I := fun y hy => hF.label.image_eq ▸ mem_image_of_mem s hy
  have hsd : ∀ y ∈ U \ Γ, HasFDerivAt s (fderiv ℝ s y) y := fun y hy =>
    ((hF.label.smooth.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hOo : IsOpen ((U \ Γ) ∩ s ⁻¹' Iio t₁) :=
    hF.label.smooth.continuousOn.isOpen_inter_preimage hV isOpen_Iio
  have hρ₀at : ∀ y ∈ (U \ Γ) ∩ s ⁻¹' Iio t₁, ContDiffAt ℝ ∞ (R ∘ s) y := fun y hy =>
    (hRs.contDiffAt (hDo.mem_nhds ⟨hsI y hy.1, hy.2⟩)).comp y
      (hF.label.smooth.contDiffAt (hV.mem_nhds hy.1))
  have hρ₀s : ContDiffOn ℝ ∞ (R ∘ s) ((U \ Γ) ∩ s ⁻¹' Iio t₁) := fun y hy =>
    (hρ₀at y hy).contDiffWithinAt
  have hGs : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (strengthSq B) y (B y)) U :=
    ((Axial.contDiffOn_strengthSq hF).fderiv_of_isOpen hU (by simp)).clm_apply
      hF.equilibrium.field_smooth
  have hgZ : ∀ y ∈ (U \ Γ) ∩ s ⁻¹' Iio t₁, fderiv ℝ (R ∘ s) y
      (cross (B y) (gradient (strengthSq B) y)) = -fderiv ℝ (strengthSq B) y (B y) := by
    intro y hy
    have h1 := (hRd (s y) (hsI y hy.1) hy.2).comp_hasFDerivAt y (hsd y hy.1)
    rw [h1.fderiv, smul_apply, smul_eq_mul, hpot y hy.1 (le_of_lt hy.2)]
    ring
  -- a curved point of the axis, where `Z_F` is transverse to the axis
  obtain ⟨x₀, hx₀, hκ⟩ := Axial.exists_curved_on_axis hF.axis
    (fun y hy => Axial.differentiableAt_field hF (hF.axis.1 hy))
    (fun y hy => hF.equilibrium.nonzero y (hF.axis.1 hy))
  have hx₀U := hF.axis.1 hx₀
  have hZ0 : cross (B x₀) (gradient (strengthSq B) x₀) ≠ 0 := by
    intro h
    exact Axial.cross_drift_field_ne_zero (Axial.differentiableAt_field hF hx₀U)
      (hF.equilibrium.nonzero x₀ hx₀U) (hF.equilibrium.balance x₀ hx₀U)
      (Axial.pressure_critical_on_axis hF x₀ hx₀) (norm_pos_iff.1 hκ) (by rw [h, cross_zero_left])
  -- the neighbourhood of the core
  obtain ⟨t₂, ht₂, ht₂₁⟩ := Axial.exists_lt_mem hF ht₁
  have hN : IsOpen (interior (inside U Γ s t₂)) := isOpen_interior
  have hΓN : Γ ⊆ interior (inside U Γ s t₂) := (hF.enclosed t₂ ht₂).2
  have hNsub : ∀ y ∈ interior (inside U Γ s t₂), y ∉ Γ → y ∈ U \ Γ ∧ s y ≤ t₂ :=
    fun y hy hyΓ => (interior_subset hy : y ∈ inside U Γ s t₂).resolve_left hyΓ
  have hNU : interior (inside U Γ s t₂) ⊆ U := fun y hy => by
    by_cases hyΓ : y ∈ Γ
    · exact hF.axis.1 hyΓ
    · exact (hNsub y hy hyΓ).1.1
  have hNO : ∀ y ∈ interior (inside U Γ s t₂), y ∉ Γ → y ∈ (U \ Γ) ∩ s ⁻¹' Iio t₁ :=
    fun y hy hyΓ => ⟨(hNsub y hy hyΓ).1, lt_of_le_of_lt (hNsub y hy hyΓ).2 ht₂₁⟩
  obtain ⟨r₀, hr₀, hr₀N⟩ := Metric.isOpen_iff.1 hN x₀ (hΓN hx₀)
  obtain ⟨γ, L, hγ, hrange, hder⟩ := hF.axis.2
  have hΓc : IsClosed Γ := hrange ▸
    (hγ.periodic.compact_of_continuous hγ.period_pos.ne' hγ.contDiff.continuous).isClosed
  obtain ⟨W₀, hW₀, hx₀W₀, f₀, hf₀, hf₀eq⟩ := exists_local_extension_of_drift hU
    (Axial.contDiffOn_strength_drift hF) hGs hOo hρ₀s hgZ hγ.contDiff hrange hΓc hx₀U hr₀
    (fun y hy => hNO y (hr₀N hy.1) hy.2) hZ0
    (fun ε hε => Axial.axis_tangent_cone hF.axis hx₀ (inner_self_cross _ _) hε)
  -- transport around the axis
  have hBder : ∀ t, HasDerivAt γ (B (γ t)) t := fun t => by
    rw [← hder t]
    exact ((hγ.contDiff.differentiable one_ne_zero) t).hasDerivAt
  have hsB : ∀ y ∈ U \ Γ, fderiv ℝ s y (B y) = 0 := fun y hy => by
    rw [fderiv_eq_inner_gradient, real_inner_comm]
    exact hF.label.tangent y hy
  have hloc : ∀ x ∈ Γ, ∃ W' : Set E3, IsOpen W' ∧ x ∈ W' ∧ ∃ f' : E3 → ℝ,
      ContDiffOn ℝ ∞ f' W' ∧ ∀ z ∈ W' \ Γ, f' z = R (s z) := fun x hx =>
    exists_local_extension_transport hU hF.equilibrium.field_smooth hγ hrange hF.axis.1 hBder hsd
      hsB hW₀ hx₀W₀ hx₀ hf₀ (fun z hz => hf₀eq hz) hx
  -- glue the local extensions
  have hdense := Axial.dense_compl_core hF
  refine ⟨interior (inside U Γ s t₂),
    Γ.indicator (fun y => limUnder (𝓝[Γᶜ] y) (R ∘ s)) + Γᶜ.indicator (R ∘ s), R, hN, hΓN, hNU,
    ?_, fun y hy => ?_⟩
  · intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hyΓ : y ∈ Γ
    · obtain ⟨W', hW', hyW', f', hf', hf'eq⟩ := hloc y hyΓ
      have hev : (Γ.indicator (fun y => limUnder (𝓝[Γᶜ] y) (R ∘ s)) + Γᶜ.indicator (R ∘ s))
          =ᶠ[𝓝 y] f' := by
        filter_upwards [hW'.mem_nhds hyW'] with w hw
        by_cases hwΓ : w ∈ Γ
        · rw [glue_of_mem hwΓ]
          have hnb : (𝓝[Γᶜ] w).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (hdense.closure_eq ▸ mem_univ w)
          refine Filter.Tendsto.limUnder_eq ?_
          refine ((hf'.contDiffAt (hW'.mem_nhds hw)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).congr' ?_
          filter_upwards [inter_mem_nhdsWithin Γᶜ (hW'.mem_nhds hw)] with z hz
          exact hf'eq z ⟨hz.2, hz.1⟩
        · rw [glue_of_not_mem hwΓ]
          exact (hf'eq w ⟨hw, hwΓ⟩).symm
      exact (hf'.contDiffAt (hW'.mem_nhds hyW')).congr_of_eventuallyEq hev
    · have hyO := hNO y hy hyΓ
      have hev : (Γ.indicator (fun y => limUnder (𝓝[Γᶜ] y) (R ∘ s)) + Γᶜ.indicator (R ∘ s))
          =ᶠ[𝓝 y] (R ∘ s) := by
        filter_upwards [hV.mem_nhds hyO.1] with w hw
        exact glue_of_not_mem hw.2
      exact (hρ₀at y hyO).congr_of_eventuallyEq hev
  · have h1 := hNsub y hy.1 hy.2
    have hlt : s y < t₁ := lt_of_le_of_lt h1.2 ht₂₁
    exact ⟨hA _ (hsI y h1.1) (hlt.trans ht₁₀), glue_of_not_mem hy.2, hRd _ (hsI y h1.1) hlt⟩

end QS.CoreAction
