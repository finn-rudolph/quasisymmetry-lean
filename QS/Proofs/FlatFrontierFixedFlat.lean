module

public import QS.Proofs.FlatFrontierFixedRegular
public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.ZeroJoinDecay
import QS.Proofs.ZeroJoinTorus
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! **The amplitudes are flat at the join and differentiable in `ψ`.**

The six fields `y, d, e = P d, P e, σ_a, u` read in the chart are in the class 𝔏 of
`FlatFrontierEstimates` (`amp_bound`):
* `y, d, u` are `Σ_k c_k v_k` with coefficients `c_k` (frame components, `L/ρ`, `1/ρ`) smooth on
  the regular collar of FlatFrontierFixedRegular; rule 1 (`bound_coeff_on`) with coefficients
  smooth and doubly periodic near the join (`periodic_bound`);
* a derivative along `P` is `Σ_j p_j ∂_j` in the chart, `p = (Dχ)⁻¹ P`, so rule 1 and the
  coordinate derivative rule (`bound_diff`) apply (as in `bound_physical_deriv`, here on the
  thinner collar where the frame is smooth);
* `σ_a` is in 𝔏 by `sigma_bound_of_valid`.

Then (`amp_flat`) the bound `C F_τ^{1/2}` on the slab and rapid decay of the slab maxima give
`K ξ^M`, and a Fourier coefficient is bounded by the values on the orbit
(`norm_fourierCoeffOn_le`). Differentiability (`amp_diff`) is closure rule 4
(`ClosureRules.modes`) for the azimuthal translates of the six signals: their coefficients are
smooth up to the join, uniformly in the translate. -/

public section

namespace QS.FlatFixedFlat

open Set Filter Topology QS.FlatFixed QS.FlatFixedRegular QS.FlatCollar
open scoped ContDiff

variable {d : FlatCollar}

/-- A real field read in the chart, as a signal. -/
@[expose] noncomputable def sig (d : FlatCollar) (h : E3 → ℝ) : Signal := fun y => (h (d.χ y) : ℂ)

/-- A coefficient of a physical field in the chart: `π((Dχ y)⁻¹ ξ(χ y))`. -/
noncomputable def pullCoeff (d : FlatCollar) (π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (ξ : E3 → E3) : Signal :=
  fun y => ((π (ContinuousLinearMap.inverse (fderiv ℝ d.χ y) (ξ (d.χ y))) : ℝ) : ℂ)

/-- Smooth, with bounded derivatives, on the strip of width `η`. -/
def GoodCoeff (η : ℝ) (b : Signal) : Prop :=
  (∀ y ∈ strip η, ContDiffAt ℝ ∞ b y) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip η, ‖iteratedFDeriv ℝ j b y‖ ≤ C

section Coefficients

variable (hv : d.Valid) {ε₁ : ℝ} (hε₁ : ε₁ ∈ Ioc 0 d.ε)
  (hcol : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε₁ → d.χ y ∈ collar d)
include hv hε₁ hcol

omit hv hcol in
private theorem box_of (y : ℝ × ℝ × ℝ) (hy : |y.1| < ε₁) : y ∈ d.box :=
  d.mem_box_of_abs_lt (hy.trans_le hε₁.2)

omit hv hcol in
private theorem strip_lt : ∀ y ∈ strip (ε₁ / 2), |y.1| < ε₁ := fun y hy => by
  rw [abs_of_nonneg hy.1.1]; linarith [hy.1.2, hε₁.1]

/-- A field smooth on the regular collar gives a good coefficient. -/
theorem coeff_sig {c : E3 → ℝ} (hc : ContDiffOn ℝ ∞ c (collar d)) :
    GoodCoeff (ε₁ / 2) (sig d c) := by
  have hs : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε₁ → ContDiffAt ℝ ∞ (sig d c) y := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ c (d.χ y) :=
      hc.contDiffAt ((collar_isOpen hv).mem_nhds (hcol y hy))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (h1.comp y (hv.chart y (box_of hε₁ y hy)).1)
  refine ⟨fun y hy => hs y (strip_lt hε₁ y hy),
    fun j => periodic_bound hε₁.1 hv.length hs (fun y hy => ?_) (fun y hy => ?_) j⟩
  · simp only [sig]
    rw [chart_add_L d hv (box_of hε₁ y hy)]
  · simp only [sig]
    rw [chart_add_two_pi d hv (box_of hε₁ y hy)]

/-- The pulled-back coefficients of a field smooth on the regular collar are good. -/
theorem coeff_pull (π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {ξ : E3 → E3}
    (hξ : ContDiffOn ℝ ∞ ξ (collar d)) : GoodCoeff (ε₁ / 2) (pullCoeff d π ξ) := by
  have hs : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε₁ → ContDiffAt ℝ ∞ (pullCoeff d π ξ) y := by
    intro y hy
    have hb := box_of hε₁ y hy
    have hξy : ContDiffAt ℝ ∞ (fun z => ξ (d.χ z)) y :=
      (hξ.contDiffAt ((collar_isOpen hv).mem_nhds (hcol y hy))).comp y (hv.chart y hb).1
    have h1 := (chartInv_smooth d hv hb).clm_apply hξy
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (π.contDiff.contDiffAt.comp y h1)
  refine ⟨fun y hy => hs y (strip_lt hε₁ y hy),
    fun j => periodic_bound hε₁.1 hv.length hs (fun y hy => ?_) (fun y hy => ?_) j⟩
  · have hy' : |y.1| < d.ε := hy.trans_le hε₁.2
    simp only [pullCoeff]
    rw [fderiv_chart_periodic d _ (fun z hz => chart_add_L d hv (d.mem_box_of_abs_lt hz)) hy',
      chart_add_L d hv (d.mem_box_of_abs_lt hy')]
  · have hy' : |y.1| < d.ε := hy.trans_le hε₁.2
    simp only [pullCoeff]
    rw [fderiv_chart_periodic d _ (fun z hz => chart_add_two_pi d hv (d.mem_box_of_abs_lt hz))
      hy', chart_add_two_pi d hv (d.mem_box_of_abs_lt hy')]

omit hv hcol in
/-- Rule 1 with a good coefficient. -/
theorem bound_mul {k : ℝ} {b f : Signal} (hb : GoodCoeff (ε₁ / 2) b) (hf : d.Bound k {f}) :
    d.Bound k {b * f} := by
  have h := bound_coeff_on d k {f} hf ⟨by linarith [hε₁.1], by linarith [hε₁.2, hε₁.1]⟩ b
    hb.1 hb.2
  rwa [Set.image_singleton] at h

end Coefficients

/-- `bound_congr` with agreement only on a thinner open collar. -/
theorem bound_congr' {k ε₁ : ℝ} (hε₁ : ε₁ ∈ Ioc 0 d.ε) {h₁ h₂ : Signal}
    (hO : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε₁ → h₁ y = h₂ y) (h : d.Bound k {h₂}) : d.Bound k {h₁} := by
  have hOo : IsOpen {y : ℝ × ℝ × ℝ | |y.1| < ε₁} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hev : ∀ τ < ε₁, ∀ y ∈ strip τ, h₁ =ᶠ[𝓝 y] h₂ := by
    intro τ hτ y hy
    have hyO : |y.1| < ε₁ := by rw [abs_of_nonneg hy.1.1]; exact hy.1.2.trans_lt hτ
    filter_upwards [hOo.mem_nhds hyO] with z hz using hO z hz
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := h
  have hε : 0 < ε₁ := hε₁.1
  have hmem : ∀ {η : ℝ}, η ∈ Ioc 0 d.ε → min η (ε₁ / 2) ∈ Ioc 0 d.ε := fun hη =>
    ⟨lt_min hη.1 (by linarith), (min_le_left _ _).trans hη.2⟩
  have hlt : ∀ {η τ : ℝ}, τ ≤ min η (ε₁ / 2) → τ < ε₁ := fun h =>
    h.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨⟨min η₀ (ε₁ / 2), hmem hη₀, ?_⟩, ?_⟩
  · rintro _ rfl y hy
    exact (s₀ h₂ rfl y (strip_mono' (min_le_left _ _) hy)).congr_of_eventuallyEq
      (hev _ (hlt le_rfl) y hy)
  · intro j γ h0 h1 hk
    obtain ⟨C, hC, η, hη, B⟩ := b₀ j γ h0 h1 hk
    refine ⟨C, hC, min η (ε₁ / 2), hmem hη, ?_⟩
    rintro τ hτ _ rfl y hy i hi
    rw [((hev τ (hlt hτ.2) y hy).iteratedFDeriv ℝ i).eq_of_nhds]
    exact B τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ h₂ rfl y hy i hi

private theorem clm_coords' (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ × ℝ) :
    L z = z.1 * L (1, 0, 0) + z.2.1 * L (0, 1, 0) + z.2.2 * L (0, 0, 1) := by
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + z.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      z.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem fderiv_ofReal_apply {f : ℝ × ℝ × ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f y) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun z => (f z : ℂ)) y w = ((fderiv ℝ f y w : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun z => (f z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt
  rw [h.fderiv]
  simp

section Fields

variable (hv : d.Valid) {ε₁ : ℝ} (hε₁ : ε₁ ∈ Ioc 0 d.ε)
  (hcol : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε₁ → d.χ y ∈ collar d)
include hv hε₁ hcol

/-- A combination `Σ_k c_k v_k` of the departure with coefficients smooth on the collar. -/
theorem bound_lin (hdep : d.VectorBound 1 d.departure) {c : Fin 3 → E3 → ℝ}
    (hc : ∀ k, ContDiffOn ℝ ∞ (c k) (collar d)) {g : E3 → ℝ}
    (hg : ∀ x, g x = c 0 x * d.departure x 0 + c 1 x * d.departure x 1 +
      c 2 x * d.departure x 2) :
    d.Bound 1 {sig d g} := by
  have t : ∀ k : Fin 3, d.Bound 1 {sig d (c k) * sig d (fun x => d.departure x k)} :=
    fun k => bound_mul hε₁ (coeff_sig hv hε₁ hcol (hc k)) (hdep k)
  have hsum := bound_add₁ d (bound_add₁ d (t 0) (t 1)) (t 2)
  refine bound_congr d (fun y _ => ?_) hsum
  simp only [sig, Pi.add_apply, Pi.mul_apply, hg]
  push_cast
  ring

/-- A derivative along a field smooth on the collar. -/
theorem bound_along {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g (collar d)) {ξ : E3 → E3}
    (hξ : ContDiffOn ℝ ∞ ξ (collar d)) (hb : d.Bound 1 {sig d g}) :
    d.Bound 1 {sig d (along ξ g)} := by
  have term : ∀ (π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ × ℝ),
      d.Bound 1 {pullCoeff d π ξ * fun y => fderiv ℝ (sig d g) y w} := by
    intro π w
    have h1 := bound_diff d 1 {sig d g} hb w
    rw [Set.image_singleton] at h1
    exact bound_mul hε₁ (coeff_pull hv hε₁ hcol π hξ) h1
  set π₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set π₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set π₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hsum := bound_add₁ d (bound_add₁ d (term π₁ (1, 0, 0)) (term π₂ (0, 1, 0)))
    (term π₃ (0, 0, 1))
  refine bound_congr' hε₁ (fun y hy => ?_) hsum
  have hb' := box_of hε₁ y hy
  have hcy := hcol y hy
  obtain ⟨e, he⟩ := chart_equiv d hv hb'
  have hgd : DifferentiableAt ℝ g (d.χ y) :=
    (hg.contDiffAt ((collar_isOpen hv).mem_nhds hcy)).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ d.χ y := (hv.chart y hb').1.differentiableAt (by simp)
  have hcomp : fderiv ℝ (fun z => g (d.χ z)) y = (fderiv ℝ g (d.χ y)).comp (fderiv ℝ d.χ y) :=
    fderiv_comp y hgd hχd
  have hgχ : DifferentiableAt ℝ (fun z => g (d.χ z)) y := hgd.comp y hχd
  set z := ContinuousLinearMap.inverse (fderiv ℝ d.χ y) (ξ (d.χ y)) with hz
  have hphys : fderiv ℝ g (d.χ y) (ξ (d.χ y)) = fderiv ℝ (fun z => g (d.χ z)) y z := by
    rw [hcomp, hz, ← he, ContinuousLinearMap.inverse_equiv]
    simp
  have hsig : ∀ w, fderiv ℝ (sig d g) y w = ((fderiv ℝ (fun z => g (d.χ z)) y w : ℝ) : ℂ) :=
    fun w => fderiv_ofReal_apply hgχ w
  simp only [sig, along, Pi.add_apply, Pi.mul_apply, pullCoeff] at *
  rw [hsig, hsig, hsig, hphys, clm_coords' _ z]
  simp only [π₁, π₂, π₃, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [← hz]
  push_cast
  ring

end Fields

/-- Smoothness of the fields on the regular collar. -/
private theorem smooth_fields (hv : d.Valid) :
    ContDiffOn ℝ ∞ d.departure (collar d) ∧
    ContDiffOn ℝ ∞ ((merid d).d d.departure) (collar d) ∧
    ContDiffOn ℝ ∞ (along (merid d).P ((merid d).d d.departure)) (collar d) ∧
    ContDiffOn ℝ ∞ (merid d).P (collar d) := by
  have hR := regular hv
  have hU := collar_isOpen hv
  have hdep : ContDiffOn ℝ ∞ d.departure (collar d) := by
    have hZ : ContDiffOn ℝ ∞ d.Z d.V := hv.frontier.translation.action.generator_smooth
    have hRot : ContDiff ℝ ∞ (rotationField d.o d.e) := contDiff_rotationField _ _
    exact (hZ.mono (fun y (hy : y ∈ collar d) => hv.sub hy.1)).sub hRot.contDiffOn
  have hd := hR.smooth_d hdep
  have hP := hR.smooth_P
  have he : ContDiffOn ℝ ∞ (along (merid d).P ((merid d).d d.departure)) (collar d) :=
    (hd.fderiv_of_isOpen hU (by simp)).clm_apply hP
  exact ⟨hdep, hd, he, hP⟩

private theorem comp_smooth {W : E3 → E3} {U : Set E3} (hW : ContDiffOn ℝ ∞ W U) (k : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => W x k) U :=
  (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hW

/-- **The six fields are in 𝔏.** -/
theorem amp_bound (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    (∀ k : Fin 5, d.Bound 1 {sig d (ampField d k)}) ∧ d.Bound 1 {sig d (uField d)} := by
  obtain ⟨-, hdep, -, -, hσ, -, -, -⟩ := hC d hv hjet
  obtain ⟨ε₁, hε₁, hcol⟩ := exists_chart_collar hv
  have hR := regular hv
  obtain ⟨hdv, hd, he, hP⟩ := smooth_fields hv
  have hρ : ContDiffOn ℝ ∞ (fun x => ((merid d).ρ x)⁻¹) (collar d) :=
    hR.smooth_rho.inv fun x hx => (hR.rho_pos hx).ne'
  -- the three linear fields
  have hbd : d.Bound 1 {sig d ((merid d).d d.departure)} :=
    bound_lin hv hε₁ hcol hdep (c := fun k x => (merid d).N x k)
      (fun k => comp_smooth hR.smooth_N k)
      (fun x => by simp only [Meridian.d, inner_eq_coords]; ring)
  have hby : d.Bound 1 {sig d ((merid d).y d.departure)} :=
    bound_lin hv hε₁ hcol hdep
      (c := fun k x => (merid d).T x k + (merid d).L x * ((merid d).ρ x)⁻¹ * (merid d).E x k)
      (fun k => (comp_smooth hR.smooth_T k).add
        ((hR.smooth_L.mul hρ).mul (comp_smooth hR.smooth_E k)))
      (fun x => by
        simp only [Meridian.y, Meridian.a, Meridian.u, inner_eq_coords]; ring)
  have hbu : d.Bound 1 {sig d (uField d)} :=
    bound_lin hv hε₁ hcol hdep (c := fun k x => ((merid d).ρ x)⁻¹ * (merid d).E x k)
      (fun k => hρ.mul (comp_smooth hR.smooth_E k))
      (fun x => by simp only [uField, Meridian.u, inner_eq_coords]; ring)
  have hbe : d.Bound 1 {sig d (along (merid d).P ((merid d).d d.departure))} :=
    bound_along hv hε₁ hcol hd hP hbd
  have hbPe : d.Bound 1
      {sig d (along (merid d).P (along (merid d).P ((merid d).d d.departure)))} :=
    bound_along hv hε₁ hcol he hP hbe
  refine ⟨fun k => ?_, hbu⟩
  fin_cases k
  · exact hby
  · exact hbd
  · exact hbe
  · exact hbPe
  · exact hσ

/-! ### Flatness and differentiability of the modes -/

/-- The orbit of a chart point is the azimuthal line of the chart. -/
theorem rotate_chart (hv : d.Valid) {r : ℝ} (hr : r ∈ Icc (-d.ε) d.ε) (m φ θ : ℝ) :
    rotatePoint d.o d.e θ (d.χ (r, m, φ)) = d.χ (r, m, θ + φ) := by
  rw [hv.rotation r hr m φ, hv.rotation r hr m (θ + φ),
    rotatePoint_add hv.frontier.unit d.o θ φ]

/-- From the class 𝔏 and rapid decay of the slab maxima to a flat bound on a thinner strip. -/
theorem flat_of_bound (hv : d.Valid)
    (hC1 : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    {f : Signal} (hb : d.Bound 1 {f}) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε' ∈ Ioc 0 d.ε, ∀ y ∈ strip ε', ‖f y‖ ≤ K * y.1 ^ M := by
  obtain ⟨C, hC, η, hη, B⟩ := hb.2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hF⟩ := hC1 (2 * M)
  set K := C * C₂ ^ (1 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC.le (Real.rpow_nonneg hC₂.le _)
  -- the bound at every level `τ ∈ (0, η]` of the strip
  have hlev : ∀ τ ∈ Ioc 0 η, ∀ y ∈ strip τ, ‖f y‖ ≤ K * τ ^ M := by
    intro τ hτ y hy
    have hτε : τ ∈ Ioc 0 d.ε := ⟨hτ.1, hτ.2.trans hη.2⟩
    have h0 := B τ hτ f rfl y hy 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h0
    have hF0 : 0 ≤ d.F τ := by
      obtain ⟨z, -, hz⟩ := (hv.maximum τ hτε).1
      rw [← hz]; exact norm_nonneg _
    have hs : d.F τ ^ (1 - 1 / 2 : ℝ) ≤ C₂ ^ (1 / 2 : ℝ) * τ ^ M := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      refine (Real.rpow_le_rpow hF0 (hF τ hτε) (by norm_num)).trans (le_of_eq ?_)
      rw [Real.mul_rpow hC₂.le (pow_nonneg hτ.1.le _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]
      push_cast
      rw [show (2 * (M : ℝ)) * (1 / 2) = M by ring, Real.rpow_natCast]
    calc ‖f y‖ ≤ C * d.F τ ^ (1 - 1 / 2 : ℝ) := h0
      _ ≤ C * (C₂ ^ (1 / 2 : ℝ) * τ ^ M) := mul_le_mul_of_nonneg_left hs hC.le
      _ = K * τ ^ M := by rw [hK]; ring
  refine ⟨K, hK0, η, hη, fun y hy => ?_⟩
  rcases hy.1.1.eq_or_lt with h0 | hpos
  · -- the join: let the level tend to zero
    have hlim : Tendsto (fun τ : ℝ => K * τ ^ M) (𝓝[>] 0) (𝓝 (K * y.1 ^ M)) := by
      rw [← h0]
      exact (((continuous_pow M).tendsto 0).const_mul K).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (Filter.mem_of_superset (Ioc_mem_nhdsGT hη.1) fun τ hτ => ?_)
    exact hlev τ hτ y ⟨⟨hy.1.1, by rw [← h0]; exact hτ.1.le⟩, trivial⟩
  · exact hlev y.1 ⟨hpos, hy.1.2⟩ y ⟨⟨hy.1.1, le_rfl⟩, trivial⟩

/-- The mode of a field at a chart point, bounded by the field on the azimuthal line. -/
theorem norm_chartMode_le (hv : d.Valid) {g : E3 → ℝ} (n : ℤ) {r m φ B : ℝ}
    (hr : r ∈ Icc (-d.ε) d.ε) (hB : ∀ θ : ℝ, ‖sig d g (r, m, θ)‖ ≤ B) :
    ‖chartMode d g n (r, m, φ)‖ ≤ B := by
  unfold chartMode Meridian.mode
  refine norm_fourierCoeffOn_le (fun θ _ => ?_) n
  have : (merid d).o = d.o := rfl
  have he : (merid d).e = d.e := rfl
  rw [this, he, rotate_chart hv hr m φ θ]
  exact hB (θ + φ)

/-- One field: flat modes from the class 𝔏. -/
private theorem flat_field (hv : d.Valid)
    (hC1 : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    {g : E3 → ℝ} (hb : d.Bound 1 {sig d g}) (n : ℤ) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε' ∈ Ioc 0 d.ε, ∀ ξ ∈ Icc 0 ε', ∀ m φ : ℝ,
      ‖chartMode d g n (ξ, m, φ)‖ ≤ K * ξ ^ M := by
  obtain ⟨K, hK, ε', hε', hf⟩ := flat_of_bound hv hC1 hb M
  refine ⟨K, hK, ε', hε', fun ξ hξ m φ => ?_⟩
  have hr : ξ ∈ Icc (-d.ε) d.ε := ⟨by linarith [hξ.1, hv.width], hξ.2.trans hε'.2⟩
  exact norm_chartMode_le hv n hr fun θ => hf (ξ, m, θ) ⟨hξ, trivial⟩

/-- **The amplitudes are flat at the join.** -/
theorem amp_flat (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (n : ℤ) : AmpFlat d n := by
  intro M
  obtain ⟨hbk, hbu⟩ := amp_bound hC hv hjet
  obtain ⟨hC1, -⟩ := hC d hv hjet
  have hk : ∀ k : Fin 5, ∃ K : ℝ, 0 ≤ K ∧ ∃ ε' ∈ Ioc 0 d.ε, ∀ ξ ∈ Icc 0 ε', ∀ m φ : ℝ,
      ‖chartMode d (ampField d k) n (ξ, m, φ)‖ ≤ K * ξ ^ M :=
    fun k => flat_field hv hC1 (hbk k) n M
  choose K hK ε' hε' hb using hk
  obtain ⟨Ku, hKu, εu, hεu, hbu'⟩ := flat_field hv hC1 hbu n M
  set Kt : ℝ := Ku + ∑ k, K k with hKt
  set εt : ℝ := min εu (Finset.univ.inf' Finset.univ_nonempty ε') with hεt
  have hεt0 : εt ∈ Ioc 0 d.ε := by
    refine ⟨lt_min hεu.1 ?_, (min_le_left _ _).trans hεu.2⟩
    exact (Finset.lt_inf'_iff _).2 fun k _ => (hε' k).1
  have hεk : ∀ k, εt ≤ ε' k := fun k =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
  have hKk : ∀ k, K k ≤ Kt := fun k => by
    have : K k ≤ ∑ k, K k :=
      Finset.single_le_sum (f := K) (fun j _ => hK j) (Finset.mem_univ k)
    linarith
  refine ⟨Kt, εt, hεt0, fun ξ hξ m φ => ⟨?_, fun k => ?_⟩⟩
  · refine (hbu' ξ ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩ m φ).trans ?_
    have : Ku ≤ Kt := by
      have : 0 ≤ ∑ k, K k := Finset.sum_nonneg fun j _ => hK j
      linarith
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hξ.1 _)
  · refine (hb k ξ ⟨hξ.1, hξ.2.trans (hεk k)⟩ m φ).trans ?_
    exact mul_le_mul_of_nonneg_right (hKk k) (pow_nonneg hξ.1 _)

/-- Azimuthal translates of a signal stay in its class, uniformly in the translate. -/
theorem bound_shift {k : ℝ} {f : Signal} (hb : d.Bound k {f}) :
    d.Bound k (Set.range fun φ : ℝ => fun z : ℝ × ℝ × ℝ => f (z + (0, 0, φ))) := by
  obtain ⟨⟨η₀, hη₀, s₀⟩, b₀⟩ := hb
  have hmem : ∀ {τ : ℝ} {y : ℝ × ℝ × ℝ} (φ : ℝ), y ∈ strip τ → y + (0, 0, φ) ∈ strip τ :=
    fun φ hy => ⟨by simpa using hy.1, trivial⟩
  refine ⟨⟨η₀, hη₀, ?_⟩, ?_⟩
  · rintro _ ⟨φ, rfl⟩ y hy
    exact (s₀ f rfl _ (hmem φ hy)).comp y (contDiffAt_id.add contDiffAt_const)
  · intro j γ h0 h1 hk
    obtain ⟨C, hC, η, hη, B⟩ := b₀ j γ h0 h1 hk
    refine ⟨C, hC, η, hη, ?_⟩
    rintro τ hτ _ ⟨φ, rfl⟩ y hy i hi
    rw [iteratedFDeriv_comp_add_right]
    exact B τ hτ f rfl _ (hmem φ hy) i hi

/-- One field: differentiable modes from the class 𝔏. -/
private theorem diff_field (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) {g : E3 → ℝ}
    (hb : d.Bound 1 {sig d g}) {n : ℤ} (hn : n ≠ 0) :
    ∃ ε' ∈ Ioc 0 d.ε, ∀ m φ : ℝ, ∀ ξ ∈ Ioc 0 ε',
      DifferentiableAt ℝ (fun r => chartMode d g n (r, m, φ)) ξ := by
  obtain ⟨-, -, -, -, -, -, hrules, -⟩ := hC d hv hjet
  set S : Set Signal := Set.range fun φ : ℝ => fun z : ℝ × ℝ × ℝ => sig d g (z + (0, 0, φ))
  have hS : d.Bound 1 S := bound_shift hb
  have hper : ∀ f ∈ S, ∀ r ∈ Icc 0 d.ε, ∀ m : ℝ,
      Function.Periodic (fun θ => f (r, m, θ)) (2 * Real.pi) := by
    rintro _ ⟨φ, rfl⟩ r hr m θ
    have hbox : ((r, m, θ + φ) : ℝ × ℝ × ℝ) ∈ d.box :=
      ⟨⟨by linarith [hr.1, hv.width], hr.2⟩, trivial⟩
    have := chart_add_two_pi d hv hbox
    simp only [sig, Prod.mk_add_mk, add_zero]
    rw [show θ + 2 * Real.pi + φ = θ + φ + 2 * Real.pi by ring]
    simpa using congrArg (fun x => (g x : ℂ)) this
  obtain ⟨⟨η, hη, hsm⟩, -⟩ := hrules.modes 1 (Or.inl rfl) S hS hper
  refine ⟨min η (d.ε / 2), ⟨lt_min hη.1 (by linarith [hv.width]),
    (min_le_right _ _).trans (by linarith [hv.width])⟩, fun m φ ξ hξ => ?_⟩
  set G : Signal := fun z => sig d g (z + (0, 0, φ))
  have hG : G ∈ S := ⟨φ, rfl⟩
  have hca : ContDiffAt ℝ ∞ (modesOf G n) (ξ, m) :=
    hsm (modesOf G) ⟨G, hG, rfl⟩ n hn (ξ, m)
      ⟨hξ.1.le, hξ.2.trans (min_le_left _ _)⟩
  have hpair : DifferentiableAt ℝ (fun r : ℝ => ((r, m) : ℝ × ℝ)) ξ :=
    differentiableAt_id.prodMk (differentiableAt_const m)
  have hdiff : DifferentiableAt ℝ (modesOf G n ∘ fun r : ℝ => ((r, m) : ℝ × ℝ)) ξ :=
    DifferentiableAt.comp ξ (hca.differentiableAt (by simp)) hpair
  refine hdiff.congr_of_eventuallyEq ?_
  have hnhds : Ioo (-d.ε) d.ε ∈ 𝓝 ξ := Ioo_mem_nhds (by linarith [hξ.1, hv.width])
    (by linarith [hξ.2, min_le_right η (d.ε / 2), hv.width])
  filter_upwards [hnhds] with r hr
  rw [Function.comp_apply]
  unfold chartMode Meridian.mode modesOf
  congr 1
  funext θ
  have : (merid d).o = d.o := rfl
  have he : (merid d).e = d.e := rfl
  rw [this, he, rotate_chart hv ⟨hr.1.le, hr.2.le⟩ m φ θ]
  simp only [G, sig, Prod.mk_add_mk, add_zero]

/-- **The amplitudes are differentiable in `ψ`.** -/
theorem amp_diff (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) {n : ℤ} (hn : n ≠ 0) : AmpDiff d n := by
  obtain ⟨hbk, -⟩ := amp_bound hC hv hjet
  have hk := fun k : Fin 5 => diff_field hC hv hjet (hbk k) hn
  choose ε' hε' hd using hk
  set εt : ℝ := Finset.univ.inf' Finset.univ_nonempty ε' with hεt
  have hεt0 : εt ∈ Ioc 0 d.ε := by
    refine ⟨(Finset.lt_inf'_iff _).2 fun k _ => (hε' k).1, ?_⟩
    exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (hε' 0).2
  refine ⟨εt, hεt0, fun k m φ ξ hξ => hd k m φ ξ ⟨hξ.1, hξ.2.trans ?_⟩⟩
  exact Finset.inf'_le _ (Finset.mem_univ k)

end QS.FlatFixedFlat

end
