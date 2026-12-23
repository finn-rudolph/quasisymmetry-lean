module

public import QS.Statements.FlatFrontierEstimates
public import QS.Statements.TranslationDefect
import QS.Proofs.TranslationDefect
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! Physical derivatives in the chart. A physical derivative `Df(χ y) ξ` is `D(f ∘ χ)(y)` at
`(Dχ y)⁻¹ ξ`: a sum of coordinate derivatives of `f ∘ χ` with smooth periodic coefficients.
Rule 1 then moves a slab bound from `f ∘ χ` to it (`bound_physical_deriv`). The identity
`σ_a = -div v` from `TranslationDefect` then yields `sigma_bound_of_valid`. -/

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff

/-! ### Elementary operations on single signals -/

/-- Bounds for a single signal are local: agreement on the open collar suffices. -/
public theorem bound_congr (d : FlatCollar) {k : ℝ} {h₁ h₂ : Signal}
    (hO : ∀ y : ℝ × ℝ × ℝ, |y.1| < d.ε → h₁ y = h₂ y) (h : d.Bound k {h₂}) :
    d.Bound k {h₁} := by
  have hOo : IsOpen {y : ℝ × ℝ × ℝ | |y.1| < d.ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hev : ∀ τ < d.ε, ∀ y ∈ strip τ, h₁ =ᶠ[𝓝 y] h₂ := by
    intro τ hτ y hy
    have hyO : |y.1| < d.ε := by rw [abs_of_nonneg hy.1.1]; exact hy.1.2.trans_lt hτ
    filter_upwards [hOo.mem_nhds hyO] with z hz using hO z hz
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := h
  have hε : 0 < d.ε := hη₀.1.trans_le hη₀.2
  have hmem : ∀ {η : ℝ}, η ∈ Ioc 0 d.ε → min η (d.ε / 2) ∈ Ioc 0 d.ε := fun hη =>
    ⟨lt_min hη.1 (by linarith), (min_le_right _ _).trans (by linarith)⟩
  have hlt : ∀ {η τ : ℝ}, τ ≤ min η (d.ε / 2) → τ < d.ε := fun h =>
    h.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨⟨min η₀ (d.ε / 2), hmem hη₀, ?_⟩, ?_⟩
  · rintro _ rfl y hy
    exact (s₀ h₂ rfl y (strip_mono' (min_le_left _ _) hy)).congr_of_eventuallyEq
      (hev _ (hlt le_rfl) y hy)
  · intro j γ h0 h1 hk
    obtain ⟨C, hC, η, hη, B⟩ := b₀ j γ h0 h1 hk
    refine ⟨C, hC, min η (d.ε / 2), hmem hη, ?_⟩
    rintro τ hτ _ rfl y hy i hi
    rw [((hev τ (hlt hτ.2) y hy).iteratedFDeriv ℝ i).eq_of_nhds]
    exact B τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ h₂ rfl y hy i hi

/-- Real multiples of a single signal. -/
public theorem bound_smul (d : FlatCollar) {k : ℝ} {h : Signal} (c : ℝ) (hb : d.Bound k {h}) :
    d.Bound k {c • h} := by
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := hb
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ rfl y hy
    exact (s₀ h rfl y hy).const_smul c
  · intro j γ h0 h1 hk
    obtain ⟨C, hC, η, hη, B⟩ := b₀ j γ h0 h1 hk
    refine ⟨(|c| + 1) * C, by positivity, min η η₀, min_mem_Ioc hη hη₀, ?_⟩
    rintro τ hτ _ rfl y hy i hi
    have hs := contDiffAt_infty.mp (s₀ h rfl y (strip_mono' (hτ.2.trans (min_le_right _ _)) hy)) i
    rw [iteratedFDeriv_const_smul_apply hs, norm_smul, Real.norm_eq_abs]
    have hB := B τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ h rfl y hy i hi
    calc |c| * ‖iteratedFDeriv ℝ i h y‖ ≤ (|c| + 1) * (C * d.F τ ^ (k - γ)) :=
          mul_le_mul (by linarith [abs_nonneg c]) hB (norm_nonneg _) (by positivity)
      _ = (|c| + 1) * C * d.F τ ^ (k - γ) := by ring

/-- Sums of two single signals. -/
public theorem bound_add₁ (d : FlatCollar) {k : ℝ} {a b : Signal} (ha : d.Bound k {a})
    (hb : d.Bound k {b}) : d.Bound k {a + b} := by
  have := bound_add d k {a} {b} ha hb
  rwa [Set.image2_singleton] at this

/-! ### The inverse of the chart differential -/

public theorem chart_equiv (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.box) :
    ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E3, (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) = fderiv ℝ d.χ y :=
  ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ d.χ y)
    (LinearMap.ker_eq_bot.mpr (hd.chart y hy).2.1.1)
    (LinearMap.range_eq_top.mpr (hd.chart y hy).2.1.2),
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- A physical derivative is the chart derivative at the pulled-back direction. -/
public theorem fderiv_eq_chart (d : FlatCollar) (hd : d.Valid) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E} (hf : ContDiffOn ℝ ∞ f d.V)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.box) (ξ : E3) :
    fderiv ℝ f (d.χ y) ξ =
      fderiv ℝ (fun z => f (d.χ z)) y (ContinuousLinearMap.inverse (fderiv ℝ d.χ y) ξ) := by
  obtain ⟨e, he⟩ := chart_equiv d hd hy
  have hfd : DifferentiableAt ℝ f (d.χ y) :=
    (hf.contDiffAt (hd.frontier.band.label.isOpen.mem_nhds
      (hd.sub (hd.chart y hy).2.2.1))).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ d.χ y := (hd.chart y hy).1.differentiableAt (by simp)
  have hc : fderiv ℝ (fun z => f (d.χ z)) y = (fderiv ℝ f (d.χ y)).comp (fderiv ℝ d.χ y) :=
    fderiv_comp y hfd hχd
  rw [hc, ← he, ContinuousLinearMap.inverse_equiv]
  simp

public theorem chartInv_smooth (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.box) :
    ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.inverse (fderiv ℝ d.χ z)) y := by
  obtain ⟨e, he⟩ := chart_equiv d hd hy
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ d.χ y) :=
    he ▸ contDiffAt_map_inverse e
  exact h1.comp y ((hd.chart y hy).1.fderiv_right (by simp))

public theorem fderiv_chart_periodic (d : FlatCollar) (p : ℝ × ℝ × ℝ)
    (hp : ∀ y : ℝ × ℝ × ℝ, |y.1| < d.ε → d.χ (y + p) = d.χ y) {y : ℝ × ℝ × ℝ}
    (hy : |y.1| < d.ε) : fderiv ℝ d.χ (y + p) = fderiv ℝ d.χ y := by
  have hO : IsOpen {y : ℝ × ℝ × ℝ | |y.1| < d.ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have h : (fun z => d.χ (z + p)) =ᶠ[𝓝 y] d.χ := by
    filter_upwards [hO.mem_nhds hy] with z hz using hp z hz
  rw [← fderiv_comp_add_right, h.fderiv_eq]

/-- Coefficients from the inverse chart differential, smooth and doubly periodic. -/
theorem coeff_good (d : FlatCollar) (hd : d.Valid) (π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {ξ : E3 → E3}
    (hξ : ContDiffOn ℝ ∞ ξ d.V) :
    (∀ y : ℝ × ℝ × ℝ, |y.1| < d.ε → ContDiffAt ℝ ∞
      (fun y => ((π (ContinuousLinearMap.inverse (fderiv ℝ d.χ y) (ξ (d.χ y))) : ℝ) : ℂ)) y) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip (d.ε / 2), ‖iteratedFDeriv ℝ j
      (fun y => ((π (ContinuousLinearMap.inverse (fderiv ℝ d.χ y) (ξ (d.χ y))) : ℝ) : ℂ)) y‖ ≤ C := by
  have hV := hd.frontier.band.label.isOpen
  have hs : ∀ y : ℝ × ℝ × ℝ, |y.1| < d.ε → ContDiffAt ℝ ∞
      (fun y => ((π (ContinuousLinearMap.inverse (fderiv ℝ d.χ y) (ξ (d.χ y))) : ℝ) : ℂ)) y := by
    intro y hy
    have hb := d.mem_box_of_abs_lt hy
    have h1 := (chartInv_smooth d hd hb).clm_apply (contDiffAt_comp_chart d hd hV hd.sub hξ hb)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (π.contDiff.contDiffAt.comp y h1)
  refine ⟨hs, fun j => periodic_bound hd.width hd.length hs (fun y hy => ?_) (fun y hy => ?_) j⟩
  · rw [fderiv_chart_periodic d _ (fun z hz => chart_add_L d hd (d.mem_box_of_abs_lt hz)) hy,
      chart_add_L d hd (d.mem_box_of_abs_lt hy)]
  · rw [fderiv_chart_periodic d _ (fun z hz => chart_add_two_pi d hd (d.mem_box_of_abs_lt hz)) hy,
      chart_add_two_pi d hd (d.mem_box_of_abs_lt hy)]

/-- A linear map on the coordinates, by its values on the coordinate vectors. -/
theorem clm_coords (L : (ℝ × ℝ × ℝ) →L[ℝ] ℂ) (z : ℝ × ℝ × ℝ) :
    L z = (z.1 : ℂ) * L (1, 0, 0) + (z.2.1 : ℂ) * L (0, 1, 0) + (z.2.2 : ℂ) * L (0, 0, 1) := by
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + z.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      z.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, Complex.real_smul]

/-- Rule 1 for a physical derivative along a smooth physical field. -/
public theorem bound_physical_deriv (d : FlatCollar) (hd : d.Valid) {k : ℝ} {f : E3 → ℂ}
    {ξ : E3 → E3} (hf : ContDiffOn ℝ ∞ f d.V) (hξ : ContDiffOn ℝ ∞ ξ d.V)
    (hb : d.Bound k {fun y => f (d.χ y)}) :
    d.Bound k {fun y => fderiv ℝ f (d.χ y) (ξ (d.χ y))} := by
  have hε := hd.width
  have hε2 : d.ε / 2 ∈ Ioc 0 d.ε := ⟨by linarith, by linarith⟩
  have hstrip : ∀ y ∈ strip (d.ε / 2), |y.1| < d.ε := fun y hy => by
    rw [abs_of_nonneg hy.1.1]; linarith [hy.1.2]
  set g : Signal := fun y => f (d.χ y) with hg
  have term : ∀ (π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ × ℝ),
      d.Bound k {(fun y => ((π (ContinuousLinearMap.inverse (fderiv ℝ d.χ y) (ξ (d.χ y))) : ℝ) :
        ℂ)) * fun y => fderiv ℝ g y w} := by
    intro π w
    obtain ⟨cs, cb⟩ := coeff_good d hd π hξ
    have h1 := bound_diff d k {g} hb w
    rw [Set.image_singleton] at h1
    have h2 := bound_coeff_on d k _ h1 hε2 _ (fun y hy => cs y (hstrip y hy)) cb
    rwa [Set.image_singleton] at h2
  have hsum := bound_add₁ d (bound_add₁ d
    (term (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, 0, 0))
    (term ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 1, 0)))
    (term ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 1))
  refine bound_congr d (fun y hy => ?_) hsum
  rw [fderiv_eq_chart d hd hf (d.mem_box_of_abs_lt hy), clm_coords]
  simp [hg]

/-! ### The divergence term -/

theorem departure_component_smooth (d : FlatCollar) (hd : d.Valid) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => ((d.departure x i : ℝ) : ℂ)) d.V :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (departure_smooth d hd))

theorem fderiv_departure_component (d : FlatCollar) (hd : d.Valid) (i : Fin 3) {x : E3}
    (hx : x ∈ d.V) (w : E3) :
    fderiv ℝ (fun x => ((d.departure x i : ℝ) : ℂ)) x w = ((fderiv ℝ d.departure x w i : ℝ) : ℂ) := by
  have hv : DifferentiableAt ℝ d.departure x :=
    ((departure_smooth d hd).contDiffAt (hd.frontier.band.label.isOpen.mem_nhds hx)).differentiableAt
      (by simp)
  set L : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
  have hL : (fun x => ((d.departure x i : ℝ) : ℂ)) = L ∘ d.departure := by
    funext z; simp [L]
  rw [hL, (L.hasFDerivAt.comp x hv.hasFDerivAt).fderiv]
  simp [L]

/-- Bound `σ_a` by `σ_a = -div v` and closure under differentiation. -/
public theorem sigma_bound_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.ScalarBound 1 (translationSigma d.B d.Z) := by
  have hV := hd.frontier.band.label.isOpen
  have hTD := QS.TranslationDefect.proof d.V d.B d.p d.s d.I
    hd.frontier.band d.X d.M d.N d.Φ d.Z hd.frontier.translation
  dsimp only at hTD
  obtain ⟨_, l, _, _, _, _, hdiv⟩ := hTD
  have term : ∀ i : Fin 3, d.Bound 1 {(fun y =>
      fderiv ℝ (fun x => ((d.departure x i : ℝ) : ℂ)) (d.χ y) (EuclideanSpace.single i 1))} :=
    fun i => bound_physical_deriv d hd (departure_component_smooth d hd i) contDiffOn_const
      (departure_bound_of_valid d hd i)
  have hsum := bound_smul d (-1) (bound_add₁ d (bound_add₁ d (term 0) (term 1)) (term 2))
  refine bound_congr d (fun y hy => ?_) hsum
  have hx : d.χ y ∈ d.V := hd.sub (hd.chart y (d.mem_box_of_abs_lt hy)).2.2.1
  have hσ := (hdiv d.o d.e (d.χ y) hx).1
  have hσ' : translationSigma d.B d.Z (d.χ y) = -divergence d.departure (d.χ y) := by
    rw [departure]; linarith
  simp only [Pi.smul_apply, Pi.add_apply, fderiv_departure_component d hd _ hx]
  rw [hσ', divergence, Fin.sum_univ_three]
  simp [partialDeriv]
  ring

/-! ### The source term -/

/-- Rule 1 with a coefficient smooth on the band, read in the chart. -/
public theorem bound_coeff_physical (d : FlatCollar) (hd : d.Valid) {k : ℝ} {c : E3 → ℂ}
    (hc : ContDiffOn ℝ ∞ c d.V) {h : Signal} (hb : d.Bound k {h}) :
    d.Bound k {(fun y => c (d.χ y)) * h} := by
  have hε := hd.width
  have hε2 : d.ε / 2 ∈ Ioc 0 d.ε := ⟨by linarith, by linarith⟩
  have hV := hd.frontier.band.label.isOpen
  have h2 := bound_coeff_on d k _ hb hε2 (fun y => c (d.χ y))
    (fun y hy => contDiffAt_comp_chart d hd hV hd.sub hc (mem_box_of_strip d hd (by linarith) hy))
    (fun j => chart_bound d hd hV hd.sub hc j)
  rwa [Set.image_singleton] at h2

/-- The coefficient of the magnetic form from the strain identity of `TranslationDefect` at `ξ = ∇s`. -/
theorem source_eq (d : FlatCollar) (hd : d.Valid) {x : E3} (hx : x ∈ d.V) :
    d.source x = -(inner ℝ (fderiv ℝ d.departure x (d.B x)) (gradient d.s x) +
        inner ℝ (d.B x) (fderiv ℝ d.departure x (gradient d.s x))) /
      (‖gradient d.s x‖ ^ 2 * d.w (d.s x)) := by
  have hTD := QS.TranslationDefect.proof d.V d.B d.p d.s d.I
    hd.frontier.band d.X d.M d.N d.Φ d.Z hd.frontier.translation
  dsimp only at hTD
  obtain ⟨_, l, _, hform, _, _, hv⟩ := hTD
  have hstrain := ((hv d.o d.e x hx).2 (gradient d.s x))
  have hdep : d.departure = d.Z - rotationField d.o d.e := rfl
  rw [← hdep] at hstrain
  have hg0 : gradient d.s x ≠ 0 := hd.frontier.band.label.regular x hx
  have hn : ‖gradient d.s x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hg0)
  have hl : l x = d.l x := by
    have h1 := hform x hx (gradient d.s x)
    rw [hd.form x hx (gradient d.s x), real_inner_self_eq_norm_sq] at h1
    exact (mul_right_cancel₀ hn h1).symm
  have htan : inner ℝ (d.B x) (gradient d.s x) = 0 := hd.frontier.band.label.tangent x hx
  rw [htan, mul_zero, sub_zero, hl, real_inner_self_eq_norm_sq] at hstrain
  have hsI : d.s x ∈ d.I := hd.frontier.band.label.image_eq ▸ Set.mem_image_of_mem d.s hx
  have hw : d.w (d.s x) ≠ 0 := (hd.positive _ hsI).ne'
  rw [source, hstrain]
  field_simp

/-- The source `h_a = -λ / w`. -/
public theorem source_bound_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.ScalarBound 1 d.source := by
  have hV := hd.frontier.band.label.isOpen
  have hB : ContDiffOn ℝ ∞ d.B d.V := hd.frontier.band.equilibrium.field_smooth
  have hs := hd.frontier.band.label.smooth
  have hg : ContDiffOn ℝ ∞ (gradient d.s) d.V := contDiffOn_gradient hs hV
  have hsI : ∀ x ∈ d.V, d.s x ∈ d.I := fun x hx =>
    hd.frontier.band.label.image_eq ▸ Set.mem_image_of_mem d.s hx
  have hws : ContDiffOn ℝ ∞ (fun x => d.w (d.s x)) d.V := hd.speed.comp hs hsI
  set D : E3 → ℝ := fun x => ‖gradient d.s x‖ ^ 2 * d.w (d.s x) with hDdef
  have hD : ContDiffOn ℝ ∞ D d.V := ((contDiff_norm_sq ℝ).comp_contDiffOn hg).mul hws
  have hD0 : ∀ x ∈ d.V, D x ≠ 0 := fun x hx =>
    mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (hd.frontier.band.label.regular x hx)))
      (hd.positive _ (hsI x hx)).ne'
  have coef : ∀ (u : E3 → E3), ContDiffOn ℝ ∞ u d.V → ∀ i : Fin 3,
      ContDiffOn ℝ ∞ (fun x => ((-(u x i) / D x : ℝ) : ℂ)) d.V := fun u hu i =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu).neg.div hD hD0)
  have term : ∀ (u ξ : E3 → E3), ContDiffOn ℝ ∞ u d.V → ContDiffOn ℝ ∞ ξ d.V → ∀ i : Fin 3,
      d.Bound 1 {((fun y => ((-(u (d.χ y) i) / D (d.χ y) : ℝ) : ℂ)) * fun y =>
        fderiv ℝ (fun x => ((d.departure x i : ℝ) : ℂ)) (d.χ y) (ξ (d.χ y)))} :=
    fun u ξ hu hξ i => bound_coeff_physical d hd (coef u hu i)
      (bound_physical_deriv d hd (departure_component_smooth d hd i) hξ
        (departure_bound_of_valid d hd i))
  have hsum := bound_add₁ d (bound_add₁ d (bound_add₁ d (bound_add₁ d (bound_add₁ d
    (term (gradient d.s) d.B hg hB 0) (term (gradient d.s) d.B hg hB 1))
    (term (gradient d.s) d.B hg hB 2)) (term d.B (gradient d.s) hB hg 0))
    (term d.B (gradient d.s) hB hg 1)) (term d.B (gradient d.s) hB hg 2)
  refine bound_congr d (fun y hy => ?_) hsum
  have hx : d.χ y ∈ d.V := hd.sub (hd.chart y (d.mem_box_of_abs_lt hy)).2.2.1
  simp only [Pi.add_apply, Pi.mul_apply, fderiv_departure_component d hd _ hx]
  rw [source_eq d hd hx]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, hDdef]
  push_cast
  ring

end QS.FlatCollar
