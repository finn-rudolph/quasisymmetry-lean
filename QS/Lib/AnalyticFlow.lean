module

public import QS.Lib.SmoothFlowProps
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen

/-! # The flow of an analytic vector field is analytic (step B1)

The flow is jointly analytic in time and initial point. Near time zero,
write a trajectory on the time interval `[0, t]` as a path on the unit
interval. It solves an integral equation in the Banach space of continuous
paths, which depends analytically on `t` and on the initial point. The
analytic inverse function theorem applies at the constant path, where only
the power series of the field at one point is needed. Restarting the flow
along a trajectory gives all times. The same argument for the field
`(1, 0, H)` shows that an integral over time of an analytic function `H` of
time, a parameter and the point is analytic.
-/

noncomputable section

namespace QS.SmoothFlow

open Set Filter Topology
open scoped ContDiff unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply a Taylor coefficient pointwise on paths. -/
private def onPaths {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => C(I, E)) C(I, E) where
  toFun v := ⟨fun t => p (fun i => v i t),
    p.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i f g := by
    ext t
    have hu (w : C(I, E)) :
        (fun j => Function.update v i w j t) = Function.update (fun j => v j t) i (w t) := by
      funext j
      by_cases h : j = i <;> simp [h]
    change p (fun j => Function.update v i (f + g) j t) =
      p (fun j => Function.update v i f j t) + p (fun j => Function.update v i g j t)
    rw [hu, hu, hu, ContinuousMap.add_apply, p.map_update_add]
  map_update_smul' v i c f := by
    ext t
    have hu (w : C(I, E)) :
        (fun j => Function.update v i w j t) = Function.update (fun j => v j t) i (w t) := by
      funext j
      by_cases h : j = i <;> simp [h]
    change p (fun j => Function.update v i (c • f) j t) =
      c • p (fun j => Function.update v i f j t)
    rw [hu, hu, ContinuousMap.smul_apply, p.map_update_smul]

private theorem onPaths_bound {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E)
    (v : Fin n → C(I, E)) : ‖onPaths p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  exact (p.le_opNorm fun i => v i t).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (v i).norm_coe_le_norm t)) (norm_nonneg _))

/-- The superposition operator near a constant path, defined there by its power series. -/
private theorem analytic_onPaths [CompleteSpace E] {W : E → E} {x : E} (h : AnalyticAt ℝ W x) :
    ∃ G : C(I, E) → C(I, E), AnalyticAt ℝ G (ContinuousMap.const I x) ∧
      ∀ᶠ u in 𝓝 (ContinuousMap.const I x), ∀ t, G u t = W (u t) := by
  obtain ⟨p, r, hp⟩ := h
  let q : FormalMultilinearSeries ℝ C(I, E) C(I, E) :=
    fun n => (onPaths (p n)).mkContinuous ‖p n‖ (onPaths_bound (p n))
  obtain ⟨ρ, hρ, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hq : ↑ρ ≤ q.radius := by
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
    apply q.le_radius_of_bound C
    intro n
    exact (mul_le_mul_of_nonneg_right
      ((onPaths (p n)).mkContinuous_norm_le (norm_nonneg _) (onPaths_bound (p n)))
      (by positivity)).trans (hC n)
  let c := ContinuousMap.const I x
  refine ⟨fun u => q.sum (u - c), ?_, ?_⟩
  · exact (q.hasFPowerSeriesOnBall (hρ.trans_le hq)).analyticAt.comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self c)
  · filter_upwards [Metric.eball_mem_nhds c hρ] with u hu t
    have hd : u - c ∈ Metric.eball 0 (↑ρ) := by
      simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hu
    have hv : (u - c) t ∈ Metric.eball 0 r := by
      rw [Metric.mem_eball, edist_zero_right] at hd ⊢
      exact lt_of_le_of_lt (eNorm_le_iff_norm_le.mpr ((u - c).norm_coe_le_norm t)) (hd.trans hρr)
    have he := (ContinuousMap.evalCLM ℝ t).hasSum (q.hasSum (Metric.eball_subset_eball hq hd))
    have hc : x + (u - c) t = u t := by simp [c]
    rw [← hc]
    exact he.unique (hp.hasSum hv)

private def extendPath (u : C(I, E)) := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) u

omit [NormedSpace ℝ E] in
private theorem extendPath_cont (u : C(I, E)) : Continuous (extendPath u) :=
  continuous_IccExtend_iff.mpr u.continuous

private def primitive [CompleteSpace E] : C(I, E) →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), extendPath u s,
        (intervalIntegral.differentiable_integral_of_continuous
          (a := 0) (extendPath_cont u)).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext t
        exact intervalIntegral.integral_add ((extendPath_cont u).intervalIntegrable _ _)
          ((extendPath_cont v).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext t
        exact intervalIntegral.integral_smul c (extendPath u) }
    1 (by
      intro u
      rw [one_mul]
      apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro t
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t : ℝ)) (f := extendPath u) (C := ‖u‖)
        (fun s _ => u.norm_coe_le_norm _)).trans ?_
      simpa [abs_of_nonneg t.2.1] using mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg u))

/-- If a small continuous branch solves the integral equation with scale
parameter `t`, it is analytic. Subtracting the value of the integral at the
base point makes the derivative to invert the identity. -/
private theorem analytic_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {A : F → F} {c : E →L[ℝ] F} {x : E} (hA : AnalyticAt ℝ A (c x))
    {u : ℝ × E → F} (hu : Tendsto u (𝓝 (0, x)) (𝓝 (c x)))
    (he : ∀ᶠ z in 𝓝 ((0 : ℝ), x), u z = c z.2 + z.1 • A (u z)) :
    AnalyticAt ℝ u (0, x) := by
  let a := ((0 : ℝ), c x)
  let R : ℝ × F → ℝ × F := fun z => (z.1, z.2 - z.1 • (A z.2 - A (c x)))
  have hb : AnalyticAt ℝ (fun z : ℝ × F => A z.2 - A (c x)) a :=
    (hA.comp_of_eq (analyticAt_snd (p := a)) rfl).sub analyticAt_const
  have ha : AnalyticAt ℝ R a := analyticAt_fst.prod (analyticAt_snd.sub (analyticAt_fst.smul hb))
  let e := ContinuousLinearEquiv.refl ℝ (ℝ × F)
  have hd : HasFDerivAt R (e : ℝ × F →L[ℝ] ℝ × F) a := by
    have d₁ := (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt (x := a)
    have d₂ := (ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt (x := a)
    convert d₁.prodMk (d₂.sub (d₁.smul hb.differentiableAt.hasFDerivAt)) using 1
    · rfl
    · ext z <;> simp [e, a]
  have hs : HasStrictFDerivAt R (e : ℝ × F →L[ℝ] ℝ × F) a := hd.fderiv ▸ ha.hasStrictFDerivAt
  have hi : AnalyticAt ℝ (hs.localInverse R e a) (R a) :=
    (hs.toOpenPartialHomeomorph R).analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source ha hd.fderiv
  let g : ℝ × E → ℝ × F := fun z => (z.1, c z.2 + z.1 • A (c x))
  have hg : AnalyticAt ℝ g (0, x) := analyticAt_fst.prod
    ((c.analyticAt _).comp analyticAt_snd |>.add (analyticAt_fst.smul analyticAt_const))
  have hv : Tendsto (fun z => (z.1, u z)) (𝓝 ((0 : ℝ), x)) (𝓝 a) :=
    continuousAt_fst.tendsto.prodMk_nhds hu
  refine (analyticAt_snd.comp (hi.comp_of_eq hg (by simp [g, R, a]))).congr ?_
  filter_upwards [hv.eventually hs.eventually_left_inverse, he] with z hz h
  have heq : g z = R (z.1, u z) := by
    simp only [g, R, smul_sub]
    rw [show u z - (z.1 • A (u z) - z.1 • A (c x)) = u z - z.1 • A (u z) + z.1 • A (c x) by abel, sub_eq_iff_eq_add.mpr h]
  simp [Function.comp_def, heq, hz]

private theorem scaled_mem {a b t : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (ht : t ∈ Ioo a b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t ∈ Ioo a b := by
  simpa [smul_eq_mul] using convex_Ioo a b h0 ht (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)

variable {Ω N : Set E} {W : E → E} {φ : ℝ × E → E} {a b : ℝ}

/-- The rescaled trajectories tend uniformly to the constant trajectory at zero time. -/
private theorem short_paths (hφ : IsFlow W Ω φ a b N) (hN : IsOpen N)
    (hab : (0 : ℝ) ∈ Ioo a b) {x : E} (hx : x ∈ N) (hc : ContinuousAt φ (0, x)) :
    ∃ u : ℝ × E → C(I, E), Tendsto u (𝓝 (0, x)) (𝓝 (ContinuousMap.const I x)) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), x), ∀ s : I, u z s = φ (s.val * z.1, z.2) := by
  classical
  let f (z : ℝ × E) (s : I) := φ (s.val * z.1, z.2)
  let u : ℝ × E → C(I, E) := fun z => if h : Continuous (f z) then ⟨f z, h⟩ else 0
  have he : ∀ᶠ z in 𝓝 ((0 : ℝ), x), ∀ s : I, u z s = φ (s.val * z.1, z.2) := by
    filter_upwards [(isOpen_Ioo.prod hN).mem_nhds (show ((0 : ℝ), x) ∈ Ioo a b ×ˢ N from
      ⟨hab, hx⟩)] with z hz s
    have hc' : Continuous (f z) := by
      apply continuous_iff_continuousAt.mpr
      intro r
      exact (((hφ _ hz.2).2 _ (scaled_mem hab hz.1 r.2)).2.continuousAt).comp (f := fun s : I => s.val * z.1)
        (continuous_subtype_val.mul continuous_const).continuousAt
    simp [u, hc', f]
  refine ⟨u, Metric.tendsto_nhds.mpr ?_, he⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [he, Metric.ball_mem_nhds ((0 : ℝ), x) hδ] with z hz hd
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le_of_nonempty _).mpr ?_) (half_lt_self hε)
  intro s
  rw [ContinuousMap.sub_apply, hz, ContinuousMap.const_apply, ← dist_eq_norm]
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hd
  have ht := h (x := (s.val * z.1, z.2)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg s.2.1]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt hd.1, hd.2⟩)
  rw [(hφ x hx).1] at ht
  exact ht.le

private theorem scaled_integral [CompleteSpace E] (hφ : IsFlow W Ω φ a b N)
    (hab : (0 : ℝ) ∈ Ioo a b) {z : ℝ × E} (hz : z ∈ Ioo a b ×ˢ N)
    {u v : C(I, E)} (hu : ∀ s : I, u s = φ (s.val * z.1, z.2)) (hv : ∀ s : I, v s = W (u s)) :
    u = ContinuousMap.const I z.2 + z.1 • primitive v := by
  ext t
  have hd : ∀ r ∈ uIcc 0 (t : ℝ), HasDerivAt (fun s => φ (s * z.1, z.2))
      (z.1 • extendPath v r) r := by
    intro r hr
    rw [uIcc_of_le t.2.1] at hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans t.2.2⟩
    rw [extendPath, IccExtend_of_mem _ _ hr', hv, hu]
    have h := ((hφ _ hz.2).2 _ (scaled_mem hab hz.1 hr')).2
    simpa [Function.comp_def] using h.scomp r ((hasDerivAt_id r).mul_const z.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.smul (extendPath_cont v)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul, zero_mul, (hφ _ hz.2).1] at he
  change u t = z.2 + z.1 • ∫ s in (0 : ℝ)..(t : ℝ), extendPath v s
  rw [hu, he, add_sub_cancel]

/-- A flow of an analytic field is jointly analytic at time zero. Only
continuity of the flow there is assumed. -/
public theorem IsFlow.analyticAt_zero [CompleteSpace E] (hφ : IsFlow W Ω φ a b N)
    (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) {x : E} (hx : x ∈ N)
    (hc : ContinuousAt φ (0, x)) (hW : AnalyticAt ℝ W x) : AnalyticAt ℝ φ (0, x) := by
  obtain ⟨G, hG, hGe⟩ := analytic_onPaths hW
  obtain ⟨u, hu, hue⟩ := short_paths hφ hN hab hx hc
  have han : AnalyticAt ℝ u (0, x) := by
    refine analytic_scaled (A := primitive ∘ G) (c := ContinuousLinearMap.const ℝ I)
      ((primitive.analyticAt _).comp hG) hu ?_
    filter_upwards [hue, hu.eventually hGe, (isOpen_Ioo.prod hN).mem_nhds
      (show ((0 : ℝ), x) ∈ Ioo a b ×ˢ N from ⟨hab, hx⟩)] with z hz hgz hm
    exact scaled_integral hφ hab hm hz hgz
  refine ((ContinuousMap.evalCLM ℝ (1 : I)).analyticAt _ |>.comp han).congr ?_
  filter_upwards [hue] with z hz
  change u z 1 = φ z
  simp [hz]

/-- Restarting: a trajectory of one flow, followed from an intermediate
point, is a trajectory of any second flow of the same field. -/
public theorem IsFlow.restart (hφ : IsFlow W Ω φ a b N)
    (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {ψ : ℝ × E → E} {c d : ℝ} {M : Set E} (hψ : IsFlow W Ω ψ c d M)
    (hcd : (0 : ℝ) ∈ Ioo c d) {x : E} (hx : x ∈ N) {s t : ℝ} (hs : s ∈ Ioo a b)
    (hm : φ (s, x) ∈ M) (ht : t ∈ Ioo a b) (h : t - s ∈ Ioo c d) :
    φ (t, x) = ψ (t - s, φ (s, x)) := by
  refine eqOn_Ioo_of_ode (f := fun u => φ (u, x)) (g := fun u => ψ (u - s, φ (s, x)))
    (a := max a (c + s)) (b := min b (d + s)) (t₀ := s) hW
    ⟨max_lt hs.1 (by linarith [hcd.1]), lt_min hs.2 (by linarith [hcd.2])⟩
    (fun u hu => ?_) (fun u hu => ?_) (by simp [(hψ _ hm).1])
    ⟨max_lt ht.1 (by linarith [h.1]), lt_min ht.2 (by linarith [h.2])⟩
  · exact ((hφ _ hx).2 u ⟨(max_lt_iff.mp hu.1).1, (lt_min_iff.mp hu.2).1⟩).symm
  · obtain ⟨hm', hd⟩ := (hψ _ hm).2 (u - s)
      ⟨by linarith [(max_lt_iff.mp hu.1).2], by linarith [(lt_min_iff.mp hu.2).2]⟩
    exact ⟨hd.comp_sub_const u s, hm'⟩

private theorem analytic_restart (hφ : IsFlow W Ω φ a b N) (hN : IsOpen N)
    (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {ψ : ℝ × E → E} {c d : ℝ} {M : Set E} (hψ : IsFlow W Ω ψ c d M) (hM : IsOpen M)
    (hcd : (0 : ℝ) ∈ Ioo c d) {x : E} (hx : x ∈ N) {s t : ℝ} (hs : s ∈ Ioo a b)
    (hm : φ (s, x) ∈ M) (ht : t ∈ Ioo a b) (h : t - s ∈ Ioo c d)
    (ha : AnalyticAt ℝ ψ (t - s, φ (s, x))) (hf : AnalyticAt ℝ φ (s, x)) :
    AnalyticAt ℝ φ (t, x) := by
  let g : ℝ × E → ℝ × E := fun z => (z.1 - s, φ (s, z.2))
  have hg : AnalyticAt ℝ g (t, x) :=
    (analyticAt_fst.sub analyticAt_const).prod
      (hf.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl)
  refine (ha.comp_of_eq hg rfl).congr ?_
  filter_upwards [(isOpen_Ioo.prod hN).mem_nhds (show (t, x) ∈ Ioo a b ×ˢ N from ⟨ht, hx⟩),
    hg.continuousAt.eventually ((isOpen_Ioo.prod hM).eventually_mem
      (show g (t, x) ∈ Ioo c d ×ˢ M from ⟨h, hm⟩))] with z hz hz'
  exact (hφ.restart hW hψ hcd hz.2 hs hz'.2 hz.1 hz'.1).symm

/-- Step B1. A flow of an analytic vector field is jointly analytic in time
and initial point on its open cylinder of definition. -/
public theorem IsFlow.analyticOnNhd [FiniteDimensional ℝ E] (hφ : IsFlow W Ω φ a b N)
    (hΩ : IsOpen Ω) (hW : AnalyticOnNhd ℝ W Ω) (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) :
    AnalyticOnNhd ℝ φ (Ioo a b ×ˢ N) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hw : ∀ y ∈ Ω, ContDiffAt ℝ 1 W y := fun y hy => (hW y hy).contDiffAt
  have hc := (contDiffOn_of_isFlow 1 hΩ hW.contDiffOn_of_completeSpace hN hab hφ).continuousOn
  have hxΩ := ((hφ _ hx).2 0 hab).1
  rw [(hφ _ hx).1] at hxΩ
  have h0 := hφ.analyticAt_zero hN hab hx
    (hc.continuousAt ((isOpen_Ioo.prod hN).mem_nhds ⟨hab, hx⟩)) (hW _ hxΩ)
  suffices AnalyticAt ℝ φ (0, x) → AnalyticAt ℝ φ (t, x) from this h0
  refine isPreconnected_Ioo.induction₂'
    (fun r s => AnalyticAt ℝ φ (r, x) → AnalyticAt ℝ φ (s, x)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) hab ht
  intro r hr
  obtain ⟨hm, hd⟩ := (hφ _ hx).2 _ hr
  obtain ⟨ε, hε, ρ, hρ, ψ, hψ, hcont⟩ := exists_local_flow hΩ hm (hw _ hm)
  have he : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hball := Metric.mem_ball_self (x := φ (r, x)) hρ
  have han := hψ.analyticAt_zero Metric.isOpen_ball he hball
    (hcont.continuousAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨he, hball⟩)) (hW _ hm)
  have hev : ∀ᶠ z in 𝓝 ((0 : ℝ), φ (r, x)),
      z ∈ Ioo (-ε) ε ×ˢ Metric.ball (φ (r, x)) ρ ∧ AnalyticAt ℝ ψ z :=
    ((isOpen_Ioo.prod Metric.isOpen_ball).eventually_mem ⟨he, hball⟩).and han.eventually_analyticAt
  have h₁ : Tendsto (fun u => (u - r, φ (r, x))) (𝓝 r) (𝓝 (0, φ (r, x))) := by
    simpa using ((continuous_id.sub continuous_const).prodMk continuous_const).tendsto r
      (f := fun u => (u - r, φ (r, x)))
  have h₂ : Tendsto (fun u => (r - u, φ (u, x))) (𝓝 r) (𝓝 (0, φ (r, x))) := by
    have hs : ContinuousAt (fun u => r - u) r := continuousAt_const.sub continuousAt_id
    simpa using hs.tendsto.prodMk_nhds hd.continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin, (h₁.eventually hev).filter_mono nhdsWithin_le_nhds,
    (h₂.eventually hev).filter_mono nhdsWithin_le_nhds] with s hs h₁s h₂s
  exact ⟨analytic_restart hφ hN hw hψ Metric.isOpen_ball he hx hr hball hs h₁s.1.1 h₁s.2,
    analytic_restart hφ hN hw hψ Metric.isOpen_ball he hx hs h₂s.1.2 hr h₂s.1.1 h₂s.2⟩

/-- The integral `∫₀ᵗ H(r, a, Φ_r x) dr` is jointly analytic in `(t, a, x)`:
it is the last component of the flow of `(1, 0, H)`. This gives analytic
period integrals and Fourier coefficients. -/
public theorem analyticOnNhd_intervalIntegral [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : ℝ × E → F} (hN : IsOpen N) (hH : AnalyticOnNhd ℝ H (univ ×ˢ N)) (r : ℝ) :
    AnalyticOnNhd ℝ (fun z : ℝ × E => ∫ t in r..z.1, H (t, z.2)) (univ ×ˢ N) := by
  let D : Set (ℝ × E × F) := univ ×ˢ N ×ˢ univ
  let V : ℝ × E × F → ℝ × E × F := fun z => (1, 0, H (z.1, z.2.1))
  let ψ : ℝ × ℝ × E × F → ℝ × E × F := fun z =>
    (z.1 + z.2.1, z.2.2.1, (∫ t in z.2.1..z.1 + z.2.1, H (t, z.2.2.1)) + z.2.2.2)
  have ho : IsOpen D := isOpen_univ.prod (hN.prod isOpen_univ)
  have hV : AnalyticOnNhd ℝ V D := by
    intro z hz
    exact analyticAt_const.prod (analyticAt_const.prod
      ((hH (z.1, z.2.1) ⟨trivial, hz.2.1⟩).comp_of_eq
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl))
  have hψ (a b : ℝ) : IsFlow V D ψ a b D := by
    rintro ⟨s, x, y⟩ ⟨-, hx, -⟩
    refine ⟨by simp [ψ], fun t _ => ⟨⟨trivial, hx, trivial⟩, ?_⟩⟩
    have hc : Continuous (fun t => H (t, x)) := by
      exact continuous_iff_continuousAt.mpr fun t =>
        (hH (t, x) ⟨trivial, hx⟩).continuousAt.comp
          (f := fun u => (u, x)) (continuousAt_id.prodMk_nhds continuousAt_const)
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s (t+s))
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact ((hasDerivAt_id t).add_const s).prodMk ((hasDerivAt_const t x).prodMk
      ((hd.comp_add_const t s).add_const y))
  rintro ⟨t, x⟩ ⟨-, hx⟩
  let g : ℝ × E → ℝ × ℝ × E × F := fun z => (z.1 - r, r, z.2, 0)
  have hg : AnalyticAt ℝ g (t, x) := (analyticAt_fst.sub analyticAt_const).prod
    (analyticAt_const.prod (analyticAt_snd.prod analyticAt_const))
  have hp := (hψ (min 0 (t-r) - 1) (max 0 (t-r) + 1)).analyticOnNhd ho hV ho
    ⟨by linarith [min_le_left (0 : ℝ) (t-r)], by linarith [le_max_left (0 : ℝ) (t-r)]⟩
    (g (t, x)) ⟨⟨by change min 0 (t-r) - 1 < t-r; linarith [min_le_right (0 : ℝ) (t-r)],
      by change t-r < max 0 (t-r) + 1; linarith [le_max_right (0 : ℝ) (t-r)]⟩, trivial, hx, trivial⟩
  refine (analyticAt_snd.comp (analyticAt_snd.comp (hp.comp hg))).congr ?_
  exact Eventually.of_forall fun z => by simp [Function.comp_def, ψ, g]

end QS.SmoothFlow
