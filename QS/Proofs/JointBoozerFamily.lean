module

public import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Changes between two smooth families of joint charts (`JointBoozerAtlas`, part 2,
second and third sentences; `statements/JointBoozerAtlas.md`).

* The Boozer rows of `X t` are continuous in `t` (`continuousOn_rowB`, `continuousOn_rowC`), so
  the integral matrix `L_t = P_{X_t}⁻¹ P_{Y_t}` is continuous and integral, hence constant on
  the interval (`eq_of_int_valued`).
* The translation is lifted smoothly by the inverse function theorem for
  `(t, u) ↦ X t u`, whose differential is invertible since `∂ₜ(s ∘ X) = 1` and the angular
  partials are independent (`exists_smooth_preimage`). -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff Topology
open Filter

/-! ### Rows of a chart, read off at the origin -/

/-- The value of the first form on the partial of `X` at the origin in direction `v`. -/
noncomputable def rowB (B : E3 → E3) (X : ℝ × ℝ → E3) (v : ℝ × ℝ) : ℝ :=
  inner ℝ (B (X 0)) (fderiv ℝ X 0 v)

/-- The value of the second form on the partial of `X` at the origin in direction `v`. -/
noncomputable def rowC (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) (v : ℝ × ℝ) : ℝ :=
  cForm B s (X 0) (fderiv ℝ X 0 v)

theorem chart_rows {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart S B s X) :
    HasBoozerCoefficients B s X (1, 0) (rowB B X (1, 0)) (rowC B s X (1, 0)) ∧
      HasBoozerCoefficients B s X (0, 1) (rowB B X (0, 1)) (rowC B s X (0, 1)) := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  have e1 : rowB B X (1, 0) = bθ := (h1 0).1
  have e2 : rowC B s X (1, 0) = cθ := (h1 0).2
  have e3 : rowB B X (0, 1) = bφ := (h2 0).1
  have e4 : rowC B s X (0, 1) = cφ := (h2 0).2
  rw [e1, e2, e3, e4]
  exact ⟨h1, h2⟩

/-! ### Partial derivatives of a family -/

theorem hasFDerivAt_slice (t : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ => (t, v))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) u :=
  (hasFDerivAt_const t u).prodMk (hasFDerivAt_id u)

theorem fderiv_slice {X : ℝ → ℝ × ℝ → E3} {t : ℝ} {u : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry X) (t, u)) (v : ℝ × ℝ) :
    fderiv ℝ (X t) u v = fderiv ℝ (Function.uncurry X) (t, u) (0, v) := by
  have h := hd.hasFDerivAt.comp u (hasFDerivAt_slice t u)
  have : X t = Function.uncurry X ∘ fun v : ℝ × ℝ => (t, v) := rfl
  rw [this, h.fderiv]
  simp

section Family

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ} {X : ℝ → ℝ × ℝ → E3}

theorem family_contDiffAt (hD : IsOpen D) (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D)
    (u : ℝ × ℝ) : ContDiffAt ℝ ∞ (Function.uncurry X) (t, u) :=
  hX.smooth.contDiffAt (prod_mem_nhds (hD.mem_nhds ht) univ_mem)

theorem continuousOn_fderiv_slice (hD : IsOpen D) (hX : IsJointFamily V B s D X) (u v : ℝ × ℝ) :
    ContinuousOn (fun t => fderiv ℝ (X t) u v) D := by
  have hc : ContinuousOn (fderiv ℝ (Function.uncurry X)) (D ×ˢ Set.univ) :=
    hX.smooth.continuousOn_fderiv_of_isOpen (hD.prod isOpen_univ) (by simp)
  have hm : Set.MapsTo (fun t : ℝ => (t, u)) D (D ×ˢ Set.univ) := fun t ht => ⟨ht, trivial⟩
  have h2 : ContinuousOn (fun t => fderiv ℝ (Function.uncurry X) (t, u) (0, v)) D :=
    ((hc.comp (by fun_prop) hm).clm_apply continuousOn_const)
  refine h2.congr fun t ht => ?_
  exact fderiv_slice ((family_contDiffAt hD hX ht u).differentiableAt (by simp)) v

theorem continuousOn_base (hX : IsJointFamily V B s D X) (u : ℝ × ℝ) :
    ContinuousOn (fun t => X t u) D := by
  have hm : Set.MapsTo (fun t : ℝ => (t, u)) D (D ×ˢ Set.univ) := fun t ht => ⟨ht, trivial⟩
  exact hX.smooth.continuousOn.comp (by fun_prop) hm

theorem continuousOn_rowB (hF : FrameHyp V B s) (hD : IsOpen D) (hX : IsJointFamily V B s D X)
    (v : ℝ × ℝ) : ContinuousOn (fun t => rowB B (X t) v) D := by
  have h1 : ContinuousOn (fun t => B (X t 0)) D :=
    hF.field.continuousOn.comp (continuousOn_base hX 0) fun t ht => (chart_mem (hX.chart t ht) 0).1
  exact ContinuousOn.inner (𝕜 := ℝ) h1 (continuousOn_fderiv_slice hD hX 0 v)

theorem continuousOn_gradient (hF : FrameHyp V B s) : ContinuousOn (gradient s) V := fun _ hx =>
  (contDiffAt_gradient (n := 0) ((hF.contDiffAt_label hx).of_le
    (WithTop.coe_le_coe.2 le_top))).continuousAt.continuousWithinAt

theorem continuousOn_rowC (hF : FrameHyp V B s) (hD : IsOpen D) (hX : IsJointFamily V B s D X)
    (v : ℝ × ℝ) : ContinuousOn (fun t => rowC B s (X t) v) D := by
  have hm : Set.MapsTo (fun t => X t 0) D V := fun t ht => (chart_mem (hX.chart t ht) 0).1
  have hg : ContinuousOn (fun t => gradient s (X t 0)) D :=
    (continuousOn_gradient hF).comp (continuousOn_base hX 0) hm
  have hb : ContinuousOn (fun t => B (X t 0)) D :=
    hF.field.continuousOn.comp (continuousOn_base hX 0) hm
  have hcr : ContinuousOn (fun t => cross (B (X t 0)) (fderiv ℝ (X t) 0 v)) D :=
    continuous_cross.comp_continuousOn (hb.prodMk (continuousOn_fderiv_slice hD hX 0 v))
  have hnum := ContinuousOn.inner (𝕜 := ℝ) hg hcr
  have hden : ContinuousOn (fun t => ‖gradient s (X t 0)‖ ^ 2) D := hg.norm.pow 2
  exact hnum.div hden fun t ht => pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.regular _ (hm ht)))

/-! The rows of a smooth joint family are smooth in the label (for the profiles of
`RegularAngularAction`). -/

theorem contDiffAt_fderiv_slice (hD : IsOpen D) (hX : IsJointFamily V B s D X) {t : ℝ}
    (ht : t ∈ D) (u v : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun r => fderiv ℝ (X r) u v) t := by
  have h1 : ContDiffAt ℝ ∞ (fun r : ℝ => fderiv ℝ (Function.uncurry X) (r, u) (0, v)) t :=
    (((family_contDiffAt hD hX ht u).fderiv_right (m := ∞) (le_of_eq rfl)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hD.mem_nhds ht] with r hr
  exact fderiv_slice ((family_contDiffAt hD hX hr u).differentiableAt (by simp)) v

theorem contDiffAt_base (hD : IsOpen D) (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D)
    (u : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun r => X r u) t :=
  (family_contDiffAt hD hX ht u).comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiffAt_rowB (hF : FrameHyp V B s) (hD : IsOpen D) (hX : IsJointFamily V B s D X)
    {t : ℝ} (ht : t ∈ D) (v : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun r => rowB B (X r) v) t := by
  have hB : ContDiffAt ℝ ∞ (fun r => B (X r 0)) t :=
    (hF.contDiffAt_field (chart_mem (hX.chart t ht) 0).1).comp t (contDiffAt_base hD hX ht 0)
  exact ContDiffAt.inner ℝ hB (contDiffAt_fderiv_slice hD hX ht 0 v)

theorem contDiffAt_rowC (hF : FrameHyp V B s) (hD : IsOpen D) (hX : IsJointFamily V B s D X)
    {t : ℝ} (ht : t ∈ D) (v : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun r => rowC B s (X r) v) t := by
  have hm := (chart_mem (hX.chart t ht) 0).1
  have hb : ContDiffAt ℝ ∞ (fun r => B (X r 0)) t :=
    (hF.contDiffAt_field hm).comp t (contDiffAt_base hD hX ht 0)
  have hg : ContDiffAt ℝ ∞ (fun r => gradient s (X r 0)) t :=
    ContDiffAt.comp (g := gradient s) t (contDiffAt_gradient (n := ∞) (hF.contDiffAt_label hm))
      (contDiffAt_base hD hX ht 0)
  have hnum := ContDiffAt.inner ℝ hg (contDiffAt_cross hb (contDiffAt_fderiv_slice hD hX ht 0 v))
  exact hnum.div (hg.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.regular _ hm)))

end Family

/-! ### Integer-valued continuous functions on an interval -/

theorem eq_of_int_valued {D : Set ℝ} (hDo : IsOpen D) (hDc : IsPreconnected D) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) (hint : ∀ t ∈ D, ∃ k : ℤ, f t = k) {t₀ t₁ : ℝ} (h0 : t₀ ∈ D)
    (h1 : t₁ ∈ D) : f t₁ = f t₀ := by
  set g : ℝ → Bool := fun t => @decide (f t = f t₀) (Classical.propDecidable _)
  have hg : ContinuousOn g D := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure]
    obtain ⟨k, hk⟩ := hint t ht
    have hc : ContinuousAt f t := hf.continuousAt (hDo.mem_nhds ht)
    have h2 := Metric.tendsto_nhds.1 hc.tendsto (1 / 2) (by norm_num)
    filter_upwards [h2, hDo.mem_nhds ht] with r hr hrD
    obtain ⟨k', hk'⟩ := hint r hrD
    have hrt : f r = f t := by
      rw [Real.dist_eq, hk, hk'] at hr
      have h3 : |((k' - k : ℤ) : ℝ)| < 1 := by push_cast; linarith
      have h4 : |k' - k| < 1 := by exact_mod_cast h3
      have h5 : k' - k = 0 := Int.abs_lt_one_iff.1 h4
      rw [hk, hk', show k' = k by omega]
    exact decide_eq_decide.2 (by rw [hrt])
  have := hDc.constant hg h1 h0
  have h00 : g t₀ = true := by simp [g]
  rw [h00] at this
  simpa [g] using this

/-! ### Smooth preimages by the inverse function theorem -/

section Inverse

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ} {X : ℝ → ℝ × ℝ → E3}

theorem injective_fderiv_family (hF : FrameHyp V B s) (hD : IsOpen D)
    (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (Function.uncurry X) (t, u)) := by
  set F := Function.uncurry X
  have hFd : DifferentiableAt ℝ F (t, u) := (family_contDiffAt hD hX ht u).differentiableAt (by simp)
  have hmem := chart_mem (hX.chart t ht) u
  have hsd : DifferentiableAt ℝ s (F (t, u)) :=
    (hF.contDiffAt_label hmem.1).differentiableAt (by simp)
  -- `s ∘ F = fst` near `(t, u)`
  have hloc : s ∘ F =ᶠ[𝓝 (t, u)] Prod.fst := by
    filter_upwards [prod_mem_nhds (hD.mem_nhds ht) (univ_mem : Set.univ ∈ 𝓝 u)] with q hq
    exact (chart_mem (hX.chart q.1 hq.1) q.2).2
  have hcomp := (hsd.hasFDerivAt.comp (t, u) hFd.hasFDerivAt).congr_of_eventuallyEq hloc.symm
  have hfst := hcomp.unique (hasFDerivAt_fst)
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hτ : w.1 = 0 := by
    have := congrArg (fun L => L w) hfst
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst'] at this
    rw [hw, map_zero] at this
    exact this.symm
  have hw' : w = (0, w.2) := by ext <;> simp [hτ]
  have hv : fderiv ℝ (X t) u w.2 = 0 := by
    rw [fderiv_slice hFd, ← hw', hw]
  have := (hX.chart t ht).immersion u (show fderiv ℝ (X t) u w.2 = fderiv ℝ (X t) u 0 by
    rw [hv, map_zero])
  rw [hw', this]
  rfl

/-- The differential of the family as a continuous linear equivalence. -/
noncomputable def fderivEquiv (hF : FrameHyp V B s) (hD : IsOpen D)
    (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) : (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective (fderiv ℝ (Function.uncurry X) (t, u) : ℝ × (ℝ × ℝ) →ₗ[ℝ] E3)
    ⟨injective_fderiv_family hF hD hX ht u,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
        (injective_fderiv_family hF hD hX ht u)⟩).toContinuousLinearEquiv

theorem fderivEquiv_coe (hF : FrameHyp V B s) (hD : IsOpen D)
    (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) :
    ((fderivEquiv hF hD hX ht u : (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3) : ℝ × (ℝ × ℝ) →L[ℝ] E3) =
      fderiv ℝ (Function.uncurry X) (t, u) := by
  ext w <;> rfl

theorem hasFDerivAt_family (hF : FrameHyp V B s) (hD : IsOpen D)
    (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry X)
      ((fderivEquiv hF hD hX ht u : (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3) : ℝ × (ℝ × ℝ) →L[ℝ] E3) (t, u) := by
  rw [fderivEquiv_coe]
  exact ((family_contDiffAt hD hX ht u).differentiableAt (by simp)).hasFDerivAt

/-- A smooth curve of points, one on each leaf, has smooth angles in a joint family. -/
theorem exists_smooth_preimage (hF : FrameHyp V B s) (hD : IsOpen D)
    (hX : IsJointFamily V B s D X) {y : ℝ → E3} (hy : ContDiffOn ℝ ∞ y D)
    (hys : ∀ r ∈ D, s (y r) = r) {t₀ : ℝ} (ht₀ : t₀ ∈ D) {d₀ : ℝ × ℝ} (hd₀ : X t₀ d₀ = y t₀) :
    ∃ ε > 0, Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ D ∧ ∃ d : ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ d (Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
      ∀ r ∈ Set.Ioo (t₀ - ε) (t₀ + ε), X r (d r) = y r := by
  set F := Function.uncurry X
  have hFc := family_contDiffAt hD hX ht₀ d₀
  set Φ := hFc.toOpenPartialHomeomorph F (hasFDerivAt_family hF hD hX ht₀ d₀) (by simp)
  have hΦ : (Φ : ℝ × (ℝ × ℝ) → E3) = F := rfl
  have hsrc : (t₀, d₀) ∈ Φ.source := hFc.mem_toOpenPartialHomeomorph_source _ _
  have htgt : y t₀ ∈ Φ.target := by
    have := hFc.image_mem_toOpenPartialHomeomorph_target
      (hasFDerivAt_family hF hD hX ht₀ d₀) (by simp)
    have e : Function.uncurry X (t₀, d₀) = y t₀ := hd₀
    rw [e] at this
    exact this
  have hsymm0 : Φ.symm (y t₀) = (t₀, d₀) := by
    rw [← hd₀]; exact Φ.left_inv hsrc
  have hyc : ContinuousAt y t₀ := (hy.contDiffAt (hD.mem_nhds ht₀)).continuousAt
  have hev1 : ∀ᶠ r in 𝓝 t₀, y r ∈ Φ.target := hyc.preimage_mem_nhds (Φ.open_target.mem_nhds htgt)
  have hcomp : ContinuousAt (fun r => Φ.symm (y r)) t₀ :=
    (Φ.continuousAt_symm htgt).comp hyc
  have hev2 : ∀ᶠ r in 𝓝 t₀, Φ.symm (y r) ∈ D ×ˢ Set.univ := by
    apply hcomp.preimage_mem_nhds
    rw [hsymm0]
    exact (hD.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩
  have hev := hev1.and (hev2.and (hD.mem_nhds ht₀))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hW : ∀ r ∈ Set.Ioo (t₀ - ε) (t₀ + ε), y r ∈ Φ.target ∧ Φ.symm (y r) ∈ D ×ˢ Set.univ ∧ r ∈ D :=
    fun r hr => hball r (by rw [Real.ball_eq_Ioo]; exact hr)
  refine ⟨ε, hε, fun r hr => (hW r hr).2.2, fun r => (Φ.symm (y r)).2, ?_, ?_⟩
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hW r hr
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.snd
    apply ContDiffAt.comp r _ (hy.contDiffAt (hD.mem_nhds h3))
    rcases hq : Φ.symm (y r) with ⟨q1, q2⟩
    have hq1 : q1 ∈ D := by rw [hq] at h2; exact h2.1
    apply Φ.contDiffAt_symm h1 (f₀' := fderivEquiv hF hD hX hq1 q2)
    · rw [hq]; exact hasFDerivAt_family hF hD hX hq1 q2
    · rw [hq]; exact family_contDiffAt hD hX hq1 q2
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hW r hr
    have hr' := Φ.right_inv h1
    rcases hq : Φ.symm (y r) with ⟨q1, q2⟩
    rw [hq] at hr' h2
    have hFq : X q1 q2 = y r := hr'
    have hq1 : q1 = r := by
      have := (chart_mem (hX.chart q1 h2.1) q2).2
      rw [hFq, hys r h3] at this
      exact this.symm
    show X r (Φ.symm (y r)).2 = y r
    rw [hq]
    rw [hq1] at hFq
    exact hFq

end Inverse

/-! ### Inverse function theorem for maps whose first variable is the label -/

/-- A smooth map `F : ℝ × ℝ² → E3` on an open set, with `s ∘ F = fst` and immersive angular
slices; its differential is then invertible. -/
structure LevelMap (s : E3 → ℝ) (F : ℝ × (ℝ × ℝ) → E3) (Ω : Set (ℝ × (ℝ × ℝ))) : Prop where
  isOpen : IsOpen Ω
  smooth : ∀ q ∈ Ω, ContDiffAt ℝ ∞ F q
  label : ∀ q ∈ Ω, DifferentiableAt ℝ s (F q)
  level : ∀ q ∈ Ω, s (F q) = q.1
  slice : ∀ q ∈ Ω, Function.Injective (fderiv ℝ (fun v => F (q.1, v)) q.2)

namespace LevelMap

variable {s : E3 → ℝ} {F : ℝ × (ℝ × ℝ) → E3} {Ω : Set (ℝ × (ℝ × ℝ))}

theorem injective_fderiv (h : LevelMap s F Ω) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ Ω) :
    Function.Injective (fderiv ℝ F q) := by
  have hFd : DifferentiableAt ℝ F q := (h.smooth q hq).differentiableAt (by simp)
  have hloc : s ∘ F =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [h.isOpen.mem_nhds hq] with r hr
    exact h.level r hr
  have hcomp := ((h.label q hq).hasFDerivAt.comp q hFd.hasFDerivAt).congr_of_eventuallyEq
    hloc.symm
  have hfst := hcomp.unique hasFDerivAt_fst
  have hslice : HasFDerivAt (fun v => F (q.1, v))
      ((fderiv ℝ F q).comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) q.2 :=
    hFd.hasFDerivAt.comp q.2 (hasFDerivAt_slice q.1 q.2)
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hτ : w.1 = 0 := by
    have := congrArg (fun L => L w) hfst
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst'] at this
    rw [hw, map_zero] at this
    exact this.symm
  have hw' : w = (0, w.2) := by ext <;> simp [hτ]
  have hv : fderiv ℝ (fun v => F (q.1, v)) q.2 w.2 = 0 := by
    rw [hslice.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq]
    rw [show ((0 : ℝ × ℝ →L[ℝ] ℝ) w.2, w.2) = w by rw [hw']; rfl, hw]
  have := h.slice q hq (show fderiv ℝ (fun v => F (q.1, v)) q.2 w.2 =
    fderiv ℝ (fun v => F (q.1, v)) q.2 0 by rw [hv, map_zero])
  rw [hw', this]
  rfl

/-- The differential as a continuous linear equivalence. -/
noncomputable def equiv (h : LevelMap s F Ω) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ Ω) :
    (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective (fderiv ℝ F q : ℝ × (ℝ × ℝ) →ₗ[ℝ] E3)
    ⟨h.injective_fderiv hq,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
        (h.injective_fderiv hq)⟩).toContinuousLinearEquiv

theorem hasFDerivAt (h : LevelMap s F Ω) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ Ω) :
    HasFDerivAt F ((h.equiv hq : (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3) : ℝ × (ℝ × ℝ) →L[ℝ] E3) q := by
  have e : ((h.equiv hq : (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3) : ℝ × (ℝ × ℝ) →L[ℝ] E3) = fderiv ℝ F q := by
    ext w <;> rfl
  rw [e]
  exact ((h.smooth q hq).differentiableAt (by simp)).hasFDerivAt

/-- Local injectivity. -/
theorem exists_injOn (h : LevelMap s F Ω) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ Ω) :
    ∃ U ∈ 𝓝 q, Set.InjOn F U := by
  set Φ := (h.smooth q hq).toOpenPartialHomeomorph F (h.hasFDerivAt hq) (by simp)
  exact ⟨Φ.source,
    Φ.open_source.mem_nhds ((h.smooth q hq).mem_toOpenPartialHomeomorph_source _ _), Φ.injOn⟩

/-- A smooth curve of points, one on each level, has smooth preimages. -/
theorem exists_section (h : LevelMap s F Ω) {Dy : Set ℝ} (hDy : IsOpen Dy) {y : ℝ → E3}
    (hy : ContDiffOn ℝ ∞ y Dy) (hys : ∀ r ∈ Dy, s (y r) = r) {t₀ : ℝ} (ht₀ : t₀ ∈ Dy)
    {d₀ : ℝ × ℝ} (hq₀ : (t₀, d₀) ∈ Ω) (hd₀ : F (t₀, d₀) = y t₀) :
    ∃ ε > 0, Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ Dy ∧ ∃ d : ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ d (Set.Ioo (t₀ - ε) (t₀ + ε)) ∧ d t₀ = d₀ ∧
      ∀ r ∈ Set.Ioo (t₀ - ε) (t₀ + ε), F (r, d r) = y r := by
  have hFc := h.smooth _ hq₀
  set Φ := hFc.toOpenPartialHomeomorph F (h.hasFDerivAt hq₀) (by simp)
  have hsrc : (t₀, d₀) ∈ Φ.source := hFc.mem_toOpenPartialHomeomorph_source _ _
  have htgt : y t₀ ∈ Φ.target := by
    have := hFc.image_mem_toOpenPartialHomeomorph_target (h.hasFDerivAt hq₀) (by simp)
    rw [hd₀] at this
    exact this
  have hsymm0 : Φ.symm (y t₀) = (t₀, d₀) := by
    rw [← hd₀]; exact Φ.left_inv hsrc
  have hyc : ContinuousAt y t₀ := (hy.contDiffAt (hDy.mem_nhds ht₀)).continuousAt
  have hev1 : ∀ᶠ r in 𝓝 t₀, y r ∈ Φ.target :=
    hyc.preimage_mem_nhds (Φ.open_target.mem_nhds htgt)
  have hcomp : ContinuousAt (fun r => Φ.symm (y r)) t₀ := (Φ.continuousAt_symm htgt).comp hyc
  have hev2 : ∀ᶠ r in 𝓝 t₀, Φ.symm (y r) ∈ Ω := by
    apply hcomp.preimage_mem_nhds
    rw [hsymm0]
    exact h.isOpen.mem_nhds hq₀
  have hev := hev1.and (hev2.and (hDy.mem_nhds ht₀))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hW : ∀ r ∈ Set.Ioo (t₀ - ε) (t₀ + ε), y r ∈ Φ.target ∧ Φ.symm (y r) ∈ Ω ∧ r ∈ Dy :=
    fun r hr => hball r (by rw [Real.ball_eq_Ioo]; exact hr)
  refine ⟨ε, hε, fun r hr => (hW r hr).2.2, fun r => (Φ.symm (y r)).2, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hW r hr
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.snd
    exact ContDiffAt.comp r (Φ.contDiffAt_symm h1 (h.hasFDerivAt h2) (h.smooth _ h2))
      (hy.contDiffAt (hDy.mem_nhds h3))
  · show (Φ.symm (y t₀)).2 = d₀
    rw [hsymm0]
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hW r hr
    have hr' : F (Φ.symm (y r)) = y r := Φ.right_inv h1
    have hlev := h.level _ h2
    rw [hr', hys r h3] at hlev
    have e : ((r, (Φ.symm (y r)).2) : ℝ × (ℝ × ℝ)) = Φ.symm (y r) := Prod.ext hlev rfl
    show F (r, (Φ.symm (y r)).2) = y r
    rw [e]
    exact hr'

end LevelMap

/-! ### Changes between two families -/

theorem sameAngle_add_left {x y : ℝ} (a : ℝ) (h : SameAngle x y) : SameAngle (a + x) (a + y) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← hk]; ring⟩

/-- Part 2 of `JointBoozerAtlas` for families: one integral matrix on the whole interval and smooth
local translations. -/
theorem family_change {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hband : IsRegularBand V B p s I) {D : Set ℝ} (hD : IsBandInterval I D)
    {X Y : ℝ → ℝ × ℝ → E3} (hX : IsJointFamily V B s D X) (hY : IsJointFamily V B s D Y) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit L.det ∧
      ∀ t ∈ D, ∃ W : Set ℝ, IsBandInterval D W ∧ t ∈ W ∧
        ∃ d : ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ d W ∧
          ∀ r ∈ W, ∀ u : ℝ × ℝ, Y r u = X r (changeAngles L (d r) u) := by
  have hF := frameHyp_of_band hband
  have hDo := hD.2.1
  have hDc := hD.2.2.1.isPreconnected
  have hcpt : ∀ t ∈ D, IsCompact (leaf V s t) := fun t ht => hband.label.compact t (hD.1 ht)
  -- the rows
  set bθ := fun t => rowB B (X t) (1, 0)
  set bφ := fun t => rowB B (X t) (0, 1)
  set cθ := fun t => rowC B s (X t) (1, 0)
  set cφ := fun t => rowC B s (X t) (0, 1)
  set eθ := fun t => rowB B (Y t) (1, 0)
  set eφ := fun t => rowB B (Y t) (0, 1)
  set fθ := fun t => rowC B s (Y t) (1, 0)
  set fφ := fun t => rowC B s (Y t) (0, 1)
  have hchg : ∀ t ∈ D, ∃ L : Matrix (Fin 2) (Fin 2) ℤ, ∃ d : ℝ × ℝ,
      (∀ u, Y t u = X t (changeAngles L d u)) ∧
      bθ t * L 0 0 + bφ t * L 1 0 = eθ t ∧ bθ t * L 0 1 + bφ t * L 1 1 = eφ t ∧
      cθ t * L 0 0 + cφ t * L 1 0 = fθ t ∧ cθ t * L 0 1 + cφ t * L 1 1 = fφ t := fun t ht =>
    chart_change hF (hcpt t ht) (hX.chart t ht) (hY.chart t ht) (chart_rows (hX.chart t ht)).1
      (chart_rows (hX.chart t ht)).2 (chart_rows (hY.chart t ht)).1 (chart_rows (hY.chart t ht)).2
  have hΔ : ∀ t ∈ D, bθ t * cφ t - bφ t * cθ t ≠ 0 := fun t ht =>
    chart_det_ne_zero hF (hX.chart t ht) (chart_rows (hX.chart t ht)).1
      (chart_rows (hX.chart t ht)).2
  -- the entries of `P_X⁻¹ P_Y`
  set Δ := fun t => bθ t * cφ t - bφ t * cθ t
  set a00 := fun t => (cφ t * eθ t - bφ t * fθ t) / Δ t
  set a01 := fun t => (cφ t * eφ t - bφ t * fφ t) / Δ t
  set a10 := fun t => (bθ t * fθ t - cθ t * eθ t) / Δ t
  set a11 := fun t => (bθ t * fφ t - cθ t * eφ t) / Δ t
  have hent : ∀ t ∈ D, ∀ L : Matrix (Fin 2) (Fin 2) ℤ,
      bθ t * L 0 0 + bφ t * L 1 0 = eθ t → bθ t * L 0 1 + bφ t * L 1 1 = eφ t →
      cθ t * L 0 0 + cφ t * L 1 0 = fθ t → cθ t * L 0 1 + cφ t * L 1 1 = fφ t →
      a00 t = L 0 0 ∧ a01 t = L 0 1 ∧ a10 t = L 1 0 ∧ a11 t = L 1 1 := by
    intro t ht L r1 r2 r3 r4
    have h := hΔ t ht
    simp only [a00, a01, a10, a11, Δ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_eq_iff h, ← r1, ← r3]; ring
    · rw [div_eq_iff h, ← r2, ← r4]; ring
    · rw [div_eq_iff h, ← r1, ← r3]; ring
    · rw [div_eq_iff h, ← r2, ← r4]; ring
  have hcont : ∀ g : ℝ → ℝ, (g = bθ ∨ g = bφ ∨ g = eθ ∨ g = eφ) → ContinuousOn g D := by
    rintro g (rfl | rfl | rfl | rfl)
    · exact continuousOn_rowB hF hDo hX _
    · exact continuousOn_rowB hF hDo hX _
    · exact continuousOn_rowB hF hDo hY _
    · exact continuousOn_rowB hF hDo hY _
  have hcontC : ∀ g : ℝ → ℝ, (g = cθ ∨ g = cφ ∨ g = fθ ∨ g = fφ) → ContinuousOn g D := by
    rintro g (rfl | rfl | rfl | rfl)
    · exact continuousOn_rowC hF hDo hX _
    · exact continuousOn_rowC hF hDo hX _
    · exact continuousOn_rowC hF hDo hY _
    · exact continuousOn_rowC hF hDo hY _
  have cb1 := hcont bθ (Or.inl rfl)
  have cb2 := hcont bφ (Or.inr (Or.inl rfl))
  have ce1 := hcont eθ (Or.inr (Or.inr (Or.inl rfl)))
  have ce2 := hcont eφ (Or.inr (Or.inr (Or.inr rfl)))
  have cc1 := hcontC cθ (Or.inl rfl)
  have cc2 := hcontC cφ (Or.inr (Or.inl rfl))
  have cf1 := hcontC fθ (Or.inr (Or.inr (Or.inl rfl)))
  have cf2 := hcontC fφ (Or.inr (Or.inr (Or.inr rfl)))
  have cΔ : ContinuousOn Δ D := (cb1.mul cc2).sub (cb2.mul cc1)
  have c00 : ContinuousOn a00 D := ((cc2.mul ce1).sub (cb2.mul cf1)).div cΔ hΔ
  have c01 : ContinuousOn a01 D := ((cc2.mul ce2).sub (cb2.mul cf2)).div cΔ hΔ
  have c10 : ContinuousOn a10 D := ((cb1.mul cf1).sub (cc1.mul ce1)).div cΔ hΔ
  have c11 : ContinuousOn a11 D := ((cb1.mul cf2).sub (cc1.mul ce2)).div cΔ hΔ
  have hint : ∀ t ∈ D, (∃ k : ℤ, a00 t = k) ∧ (∃ k : ℤ, a01 t = k) ∧ (∃ k : ℤ, a10 t = k) ∧
      (∃ k : ℤ, a11 t = k) := by
    intro t ht
    obtain ⟨L, d, -, r1, r2, r3, r4⟩ := hchg t ht
    obtain ⟨e1, e2, e3, e4⟩ := hent t ht L r1 r2 r3 r4
    exact ⟨⟨_, e1⟩, ⟨_, e2⟩, ⟨_, e3⟩, ⟨_, e4⟩⟩
  obtain ⟨t₀, ht₀⟩ := hD.2.2.2
  obtain ⟨L, d₀, -, r1, r2, r3, r4⟩ := hchg t₀ ht₀
  have hL0 := hent t₀ ht₀ L r1 r2 r3 r4
  have hLunit : IsUnit L.det :=
    chart_change_isUnit hF (hcpt t₀ ht₀) (hX.chart t₀ ht₀) (hY.chart t₀ ht₀)
      (chart_rows (hX.chart t₀ ht₀)).1 (chart_rows (hX.chart t₀ ht₀)).2
      (chart_rows (hY.chart t₀ ht₀)).1 (chart_rows (hY.chart t₀ ht₀)).2 r1 r2 r3 r4
  -- the matrix of every leaf is `L`
  have hLt : ∀ t ∈ D, ∃ d : ℝ × ℝ, ∀ u, Y t u = X t (changeAngles L d u) := by
    intro t ht
    obtain ⟨L', d, hYd, q1, q2, q3, q4⟩ := hchg t ht
    obtain ⟨e1, e2, e3, e4⟩ := hent t ht L' q1 q2 q3 q4
    have k00 : (L' 0 0 : ℝ) = L 0 0 := by
      rw [← e1, ← hL0.1]; exact eq_of_int_valued hDo hDc c00 (fun t ht => (hint t ht).1) ht₀ ht
    have k01 : (L' 0 1 : ℝ) = L 0 1 := by
      rw [← e2, ← hL0.2.1]
      exact eq_of_int_valued hDo hDc c01 (fun t ht => (hint t ht).2.1) ht₀ ht
    have k10 : (L' 1 0 : ℝ) = L 1 0 := by
      rw [← e3, ← hL0.2.2.1]
      exact eq_of_int_valued hDo hDc c10 (fun t ht => (hint t ht).2.2.1) ht₀ ht
    have k11 : (L' 1 1 : ℝ) = L 1 1 := by
      rw [← e4, ← hL0.2.2.2]
      exact eq_of_int_valued hDo hDc c11 (fun t ht => (hint t ht).2.2.2) ht₀ ht
    refine ⟨d, fun u => ?_⟩
    rw [hYd u]
    simp only [changeAngles, k00, k01, k10, k11]
  refine ⟨L, hLunit, fun t ht => ?_⟩
  -- smooth translation near `t`
  obtain ⟨dt, hdt⟩ := hLt t ht
  have hy : ContDiffOn ℝ ∞ (fun r => Y r 0) D := by
    have hm : Set.MapsTo (fun r : ℝ => (r, (0 : ℝ × ℝ))) D (D ×ˢ Set.univ) :=
      fun r hr => ⟨hr, trivial⟩
    exact hY.smooth.comp (by fun_prop) hm
  have hys : ∀ r ∈ D, s (Y r 0) = r := fun r hr => (chart_mem (hY.chart r hr) 0).2
  have hd₀ : X t dt = Y t 0 := by rw [hdt 0]; congr 1; simp [changeAngles]
  obtain ⟨ε, hε, hsub, d, hd, hXd⟩ := exists_smooth_preimage hF hDo hX hy hys ht hd₀
  refine ⟨Set.Ioo (t - ε) (t + ε), ⟨hsub, isOpen_Ioo, Set.ordConnected_Ioo, ⟨t, ?_⟩⟩, ?_, d, hd, ?_⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · intro r hr u
    obtain ⟨dr, hdr⟩ := hLt r (hsub hr)
    rw [hdr u]
    have hsame : X r dr = X r (d r) := by
      rw [hXd r hr, hdr 0]; congr 1; simp [changeAngles]
    obtain ⟨s1, s2⟩ := ((hX.chart r (hsub hr)).fibers _ _).1 hsame
    apply ((hX.chart r (hsub hr)).fibers _ _).2
    exact ⟨sameAngle_add_left _ s1, sameAngle_add_left _ s2⟩

end QS.JointBoozer
