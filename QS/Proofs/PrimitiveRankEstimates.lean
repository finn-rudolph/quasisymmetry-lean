module

public import QS.Defs.RankEstimates
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.LevelDeriv
import QS.Proofs.AngularDefect
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.AxialStrengthCore
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankLabel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The uniform estimates of `PrimitiveRanks`.

On a leaf of nonzero speed, the averaged identity of `AngularDefect` at `∇s` reads
`A' + A μ̃ / F + λ̄ a = 0` with `μ̃ = dp(∇s)/|∇s|²` constant on the leaf (`level_deriv_eq`,
`leaf_relation`). So `λ̄` is affine in `1/F` on the leaf with slope `-κ`, `κ = A μ̃ / a`
(`secant_eq`). Two opposite rays along `∇F` at a core point (`∇F = 2F₀ k ≠ 0`) meet every small
leaf; the mean value theorem along the ray bounds `|κ|` by `sup |∂λ̄| / inf |∂(1/F)|`
(`slope_bound`). Then `dp = (μ̃/a) dΨ`, `dA = (A'/a) dΨ` and `Bλ = κ G / F²` give the bounds; at
zero speed and on the core `dp = dA = Bλ = 0`. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology

/-- The coefficient of `dp` in `ds` on a regular leaf. -/
noncomputable def pressureSlope (p s : E3 → ℝ) (y : E3) : ℝ :=
  fderiv ℝ p y (gradient s y) / ‖gradient s y‖ ^ 2

/-- The mean value theorem with an upper bound on the derivative. -/
theorem mvt_lt {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hd : ∀ r ∈ Icc a b, HasDerivAt f (f' r) r) (hm : ∀ r ∈ Icc a b, f' r < -m) :
    f b - f a < -m * (b - a) := by
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hba : 0 < b - a := sub_pos.2 hab
  have := hm c (Ioo_subset_Icc_self hc)
  rw [hceq, div_lt_iff₀ hba] at this
  linarith

/-- The mean value theorem with a bound on the absolute derivative. -/
theorem mvt_abs_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hd : ∀ r ∈ Icc a b, HasDerivAt f (f' r) r) (hM : ∀ r ∈ Icc a b, |f' r| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hba : 0 < b - a := sub_pos.2 hab
  have := hM c (Ioo_subset_Icc_self hc)
  rw [hceq, abs_div, abs_of_pos hba, div_le_iff₀ hba] at this
  exact this

theorem fderiv_gradient_self (s : E3 → ℝ) (y : E3) :
    fderiv ℝ s y (gradient s y) = ‖gradient s y‖ ^ 2 := by
  rw [fderiv_eq_inner_gradient, real_inner_self_eq_norm_sq]

section Estimates

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

theorem identities_solid (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) : HasAngularIdentities U B p Φ K Ψ :=
  (AngularDefect.proof.2 U Γ B p s I hF Φ K Ψ A a hC.extended).1

theorem regularDefect_band (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) : HasRegularDefect (U \ Γ) B p s Φ K Ψ a :=
  AngularDefect.proof.1 (U \ Γ) B p s I hF.band hF.angular Φ K Ψ A a hC.extended.regular

theorem gradient_sq_ne (hF : IsAngularFilling U Γ B p s I) {y : E3} (hy : y ∈ U \ Γ) :
    ‖gradient s y‖ ^ 2 ≠ 0 :=
  pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.label.regular y hy))

/-- The averaged identity of `AngularDefect` at `∇s` on the band: `A' + A μ̃ / F + λ̄ a = 0`. -/
theorem leaf_relation (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U \ Γ) :
    deriv A (s y) + A (s y) * pressureSlope p s y / strengthSq B y +
      actionMean Φ (parallelCurrentCoeff B) y * a (s y) = 0 := by
  have h := (identities_solid hF hC).averaged y hy.1 (gradient s y)
  rw [fderiv_pairing_eq hF.band hC.extended.regular hy,
    fderiv_primitive_eq hC.extended.regular hy, hC.extended.regular.pairing y hy,
    fderiv_gradient_self] at h
  have hG := gradient_sq_ne hF hy
  have hinv : (‖gradient s y‖ ^ 2)⁻¹ * ‖gradient s y‖ ^ 2 = 1 := inv_mul_cancel₀ hG
  have key : (deriv A (s y) + A (s y) * pressureSlope p s y / strengthSq B y +
      actionMean Φ (parallelCurrentCoeff B) y * a (s y)) * ‖gradient s y‖ ^ 2 = 0 := by
    unfold pressureSlope
    linear_combination h +
      (A (s y) * fderiv ℝ p y (gradient s y) * (strengthSq B y)⁻¹) * hinv
  exact (mul_eq_zero.1 key).resolve_right hG

/-- `dp = μ̃ ds` on the band where the pairing is nonzero. -/
theorem pressure_fderiv_eq (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U \ Γ)
    (hA : A (s y) ≠ 0) (w : E3) :
    fderiv ℝ p y w = pressureSlope p s y * fderiv ℝ s y w := by
  have hI := identities_solid hF hC
  have hw := hI.averaged y hy.1 w
  have hg := hI.averaged y hy.1 (gradient s y)
  rw [fderiv_pairing_eq hF.band hC.extended.regular hy,
    fderiv_primitive_eq hC.extended.regular hy, hC.extended.regular.pairing y hy] at hw hg
  rw [fderiv_gradient_self] at hg
  have hF0 : strengthSq B y ≠ 0 := strengthSq_ne_zero hF hy.1
  have hG := gradient_sq_ne hF hy
  have hAF : A (s y) / strengthSq B y ≠ 0 := div_ne_zero hA hF0
  have key : A (s y) / strengthSq B y *
      (fderiv ℝ p y w * ‖gradient s y‖ ^ 2 - fderiv ℝ p y (gradient s y) * fderiv ℝ s y w) = 0 := by
    linear_combination ‖gradient s y‖ ^ 2 * hw - fderiv ℝ s y w * hg
  have key' := (mul_eq_zero.1 key).resolve_left hAF
  unfold pressureSlope
  rw [div_mul_eq_mul_div, eq_div_iff hG]
  linarith

/-- On one leaf of nonzero speed `λ̄` is affine in `1/F` with slope `-A μ̃ / a`. -/
theorem secant_eq (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {t : ℝ} (ha : a t ≠ 0) {x y : E3}
    (hx : x ∈ leaf (U \ Γ) s t) (hy : y ∈ leaf (U \ Γ) s t) :
    actionMean Φ (parallelCurrentCoeff B) x - actionMean Φ (parallelCurrentCoeff B) y =
      -(A t * pressureSlope p s x / a t) * ((strengthSq B x)⁻¹ - (strengthSq B y)⁻¹) := by
  have hμ : pressureSlope p s x = pressureSlope p s y :=
    level_deriv_eq hF.label.isOpen hF.label.smooth hF.label.regular
      (fun z hz => Axial.differentiableAt_pressure hF hz.1)
      (pressure_level_const hF.band) hx.1 hy.1 (hx.2.trans hy.2.symm)
  have rx := leaf_relation hF hC hx.1
  have ry := leaf_relation hF hC hy.1
  rw [hx.2] at rx
  rw [hy.2, ← hμ] at ry
  have h1 : (actionMean Φ (parallelCurrentCoeff B) x - actionMean Φ (parallelCurrentCoeff B) y) *
      a t = -(A t * pressureSlope p s x) * ((strengthSq B x)⁻¹ - (strengthSq B y)⁻¹) := by
    linear_combination rx - ry
  calc actionMean Φ (parallelCurrentCoeff B) x - actionMean Φ (parallelCurrentCoeff B) y
      = ((actionMean Φ (parallelCurrentCoeff B) x - actionMean Φ (parallelCurrentCoeff B) y) *
          a t) / a t := by field_simp
    _ = -(A t * pressureSlope p s x / a t) * ((strengthSq B x)⁻¹ - (strengthSq B y)⁻¹) := by
      rw [h1]; ring

/-- The secant slope is bounded on small leaves of nonzero speed. -/
theorem slope_bound (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ t₁ ∈ I, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t ∈ I, t ≤ t₁ → a t ≠ 0 →
      ∀ y ∈ leaf (U \ Γ) s t, |A t * pressureSlope p s y / a t| ≤ C₁ := by
  have hU := hF.equilibrium.isOpen
  obtain ⟨-, γ, L, -, hrange, -⟩ := hF.axis
  have hx : γ 0 ∈ Γ := hrange ▸ ⟨0, rfl⟩
  set x := γ 0 with hx_def
  have hxU := core_subset hF hx
  have hFs : ContDiffOn ℝ ∞ (strengthSq B) U := contDiffOn_strengthSq hF
  have hΛs : ContDiffOn ℝ ∞ (actionMean Φ (parallelCurrentCoeff B)) U :=
    (identities_solid hF hC).mean_smooth
  set n := gradient (strengthSq B) x with hn_def
  have hFx : strengthSq B x = F₀ := hC.axial.strength_eq x hx
  have hF₀ : 0 < F₀ := hC.axial.positive
  have hn : n ≠ 0 := by
    rw [hn_def, hC.axial.gradient_eq x hx]
    exact smul_ne_zero (by positivity) (norm_pos_iff.1 (hC.curvature_pos x hx))
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hdFn : fderiv ℝ (strengthSq B) x n = ‖n‖ ^ 2 := fderiv_gradient_self _ x
  set ℓ : ℝ → E3 := fun r => x + r • n with hℓ_def
  have hline : ∀ r, HasDerivAt ℓ n r := fun r => by
    have h := ((hasDerivAt_id' r).smul_const n).const_add x
    rw [one_smul] at h
    exact h
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ0 : ℓ 0 = x := by simp [ℓ]
  have hxU' : ℓ 0 ∈ U := by rw [hℓ0]; exact hxU
  set f' : ℝ → ℝ := fun r => -(fderiv ℝ (strengthSq B) (ℓ r) n) / strengthSq B (ℓ r) ^ 2
    with hf'_def
  set g' : ℝ → ℝ := fun r => fderiv ℝ (actionMean Φ (parallelCurrentCoeff B)) (ℓ r) n
    with hg'_def
  have hDF : ContinuousOn (fderiv ℝ (strengthSq B)) U :=
    hFs.continuousOn_fderiv_of_isOpen hU (by simp)
  have hDΛ : ContinuousOn (fderiv ℝ (actionMean Φ (parallelCurrentCoeff B))) U :=
    hΛs.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcf : ContinuousAt f' 0 := by
    have h1 : ContinuousAt (fun r => fderiv ℝ (strengthSq B) (ℓ r) n) 0 :=
      ((hDF.continuousAt (hU.mem_nhds hxU')).comp hℓc.continuousAt).clm_apply
        continuousAt_const
    have h2 : ContinuousAt (fun r => strengthSq B (ℓ r)) 0 :=
      (hFs.continuousOn.continuousAt (hU.mem_nhds hxU')).comp hℓc.continuousAt
    exact h1.neg.div (h2.pow 2) (pow_ne_zero 2 (strengthSq_ne_zero hF hxU'))
  have hcg : ContinuousAt g' 0 :=
    ((hDΛ.continuousAt (hU.mem_nhds hxU')).comp hℓc.continuousAt).clm_apply continuousAt_const
  set m := ‖n‖ ^ 2 / (2 * F₀ ^ 2) with hm_def
  have hm : 0 < m := by positivity
  have hf'0 : f' 0 = -(2 * m) := by
    simp only [f', hℓ0, hdFn, hFx, m]
    field_simp
  set M := |g' 0| + 1 with hM_def
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), (ℓ r ∈ U ∧ f' r < -m) ∧ |g' r| < M := by
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ℓ r ∈ U := hℓc.continuousAt.eventually_mem (hU.mem_nhds hxU')
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), f' r < -m :=
      hcf.eventually (Iio_mem_nhds (by rw [hf'0]; linarith))
    have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), |g' r| < M :=
      (continuous_abs.continuousAt.comp hcg).eventually (Iio_mem_nhds (by
        simp only [Function.comp_apply, M]; linarith))
    exact (h1.and h2).and h3
  obtain ⟨ρ, hρ, hρr⟩ := Metric.eventually_nhds_iff.1 hev
  have hball : ∀ r : ℝ, |r| < ρ → (ℓ r ∈ U ∧ f' r < -m) ∧ |g' r| < M := fun r hr =>
    hρr (by rw [Real.dist_eq, sub_zero]; exact hr)
  -- derivatives along the line
  have hfd : ∀ r : ℝ, |r| < ρ →
      HasDerivAt (fun r => (strengthSq B (ℓ r))⁻¹) (f' r) r := fun r hr => by
    have hU' := (hball r hr).1.1
    have h1 : HasDerivAt (fun r => strengthSq B (ℓ r)) (fderiv ℝ (strengthSq B) (ℓ r) n) r :=
      ((hFs.contDiffAt (hU.mem_nhds hU')).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        r (hline r)
    exact h1.inv (strengthSq_ne_zero hF hU')
  have hgd : ∀ r : ℝ, |r| < ρ →
      HasDerivAt (fun r => actionMean Φ (parallelCurrentCoeff B) (ℓ r)) (g' r) r := fun r hr => by
    have hU' := (hball r hr).1.1
    exact ((hΛs.contDiffAt (hU.mem_nhds hU')).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r (hline r)
  have hIcc : ∀ {a b : ℝ}, -ρ < a → b < ρ → ∀ r ∈ Icc a b, |r| < ρ := fun ha hb r hr =>
    abs_lt.2 ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hb⟩
  -- points of the line near x are off the core
  have hoff : ∀ r : ℝ, r ≠ 0 → |r| < ρ → ℓ r ∉ Γ := by
    intro r hr0 hr hin
    have hFr : (strengthSq B (ℓ r))⁻¹ = (strengthSq B (ℓ 0))⁻¹ := by
      rw [hC.axial.strength_eq _ hin, hℓ0, hFx]
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · have := mvt_lt (f := fun r => (strengthSq B (ℓ r))⁻¹) hneg
        (fun τ hτ => hfd τ (hIcc (abs_lt.1 hr).1 hρ τ hτ))
        (fun τ hτ => (hball τ (hIcc (abs_lt.1 hr).1 hρ τ hτ)).1.2)
      rw [hFr] at this
      nlinarith
    · have := mvt_lt (f := fun r => (strengthSq B (ℓ r))⁻¹) hpos
        (fun τ hτ => hfd τ (hIcc (neg_lt_zero.2 hρ) (abs_lt.1 hr).2 τ hτ))
        (fun τ hτ => (hball τ (hIcc (neg_lt_zero.2 hρ) (abs_lt.1 hr).2 τ hτ)).1.2)
      rw [hFr] at this
      nlinarith
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hρ2' : |ρ / 2| < ρ := by rw [abs_of_pos hρ2]; exact half_lt_self hρ
  have hp : x + (ρ / 2) • n ∉ Γ := hoff (ρ / 2) hρ2.ne' hρ2'
  have hmn : x - (ρ / 2) • n ∉ Γ := by
    have := hoff (-(ρ / 2)) (neg_ne_zero.2 hρ2.ne') (by rw [abs_neg]; exact hρ2')
    simpa [ℓ, neg_smul, ← sub_eq_add_neg] using this
  obtain ⟨t₁, ht₁, hrays⟩ := Axial.two_rays hF hx hρ2.le hp hmn
  refine ⟨t₁, ht₁, M / m, div_nonneg (by positivity) hm.le, fun t ht htt ha y hy => ?_⟩
  obtain ⟨⟨rp, hrp, hPp⟩, ⟨rm, hrm, hPm⟩⟩ := hrays t ht htt
  have hPm' : ℓ (-rm) ∈ leaf (U \ Γ) s t := by
    simpa [ℓ, neg_smul, ← sub_eq_add_neg] using hPm
  have hPp' : ℓ rp ∈ leaf (U \ Γ) s t := hPp
  -- the slope at y equals the slope at the ray point
  have hμ : pressureSlope p s y = pressureSlope p s (ℓ rp) :=
    level_deriv_eq hF.label.isOpen hF.label.smooth hF.label.regular
      (fun z hz => Axial.differentiableAt_pressure hF hz.1)
      (pressure_level_const hF.band) hy.1 hPp'.1 (hy.2.trans hPp'.2.symm)
  rw [hμ]
  set κ := A t * pressureSlope p s (ℓ rp) / a t with hκ
  have hsec := secant_eq hF hC ha hPp' hPm'
  rw [← hκ] at hsec
  have hab : -rm < rp := by linarith [hrp.1, hrm.1]
  have hlo : -ρ < -rm := by linarith [hrm.2]
  have hhi : rp < ρ := by linarith [hrp.2]
  have hfdiff := mvt_lt (f := fun r => (strengthSq B (ℓ r))⁻¹) hab
    (fun τ hτ => hfd τ (hIcc hlo hhi τ hτ)) (fun τ hτ => (hball τ (hIcc hlo hhi τ hτ)).1.2)
  have hgdiff := mvt_abs_le (f := fun r => actionMean Φ (parallelCurrentCoeff B) (ℓ r)) hab
    (fun τ hτ => hgd τ (hIcc hlo hhi τ hτ)) (fun τ hτ => (hball τ (hIcc hlo hhi τ hτ)).2.le)
  rw [hsec] at hgdiff
  set D := (strengthSq B (ℓ rp))⁻¹ - (strengthSq B (ℓ (-rm)))⁻¹ with hD
  have hlen : 0 < rp - -rm := by linarith
  have hDabs : m * (rp - -rm) < |D| := by
    rw [abs_of_neg (by nlinarith)]; linarith
  rw [abs_mul, abs_neg] at hgdiff
  rw [le_div_iff₀ hm]
  have h1 : |κ| * (m * (rp - -rm)) ≤ |κ| * |D| :=
    mul_le_mul_of_nonneg_left hDabs.le (abs_nonneg κ)
  nlinarith [abs_nonneg κ]

theorem label_mem' (hF : IsAngularFilling U Γ B p s I) {y : E3} (hy : y ∈ U \ Γ) : s y ∈ I :=
  hF.label.image_eq ▸ mem_image_of_mem s hy

/-- `dp = (μ̃/a) dΨ` off the core where the speed and the pairing are nonzero. -/
theorem pressure_fderiv_smul (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U \ Γ)
    (ha : a (s y) ≠ 0) (hA : A (s y) ≠ 0) :
    fderiv ℝ p y = (pressureSlope p s y / a (s y)) • fderiv ℝ Ψ y := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [smul_apply, smul_eq_mul, pressure_fderiv_eq hF hC hy hA w,
    fderiv_primitive_eq hC.extended.regular hy w]
  field_simp

/-- `dA = (A'/a) dΨ` off the core where the speed is nonzero. -/
theorem pairing_fderiv_smul (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U \ Γ)
    (ha : a (s y) ≠ 0) :
    fderiv ℝ (angularPairing B K) y = (deriv A (s y) / a (s y)) • fderiv ℝ Ψ y := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [smul_apply, smul_eq_mul,
    fderiv_pairing_eq hF.band hC.extended.regular hy w, fderiv_primitive_eq hC.extended.regular hy w]
  field_simp

/-- `A'/a = -κ/F - λ̄` from the leaf relation. -/
theorem deriv_ratio_eq (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U \ Γ)
    (ha : a (s y) ≠ 0) :
    deriv A (s y) / a (s y) = -(A (s y) * pressureSlope p s y / a (s y)) * (strengthSq B y)⁻¹ -
      actionMean Φ (parallelCurrentCoeff B) y := by
  have h := leaf_relation hF hC hy
  have ia : (a (s y))⁻¹ * a (s y) = 1 := inv_mul_cancel₀ ha
  linear_combination (a (s y))⁻¹ * h - actionMean Φ (parallelCurrentCoeff B) y * ia

/-- `Bλ = κ BF / F²` off the core where the speed and the pairing are nonzero. -/
theorem current_eq (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U \ Γ)
    (ha : a (s y) ≠ 0) (hA : A (s y) ≠ 0) :
    magneticDerivative B (parallelCurrentCoeff B) y =
      A (s y) * pressureSlope p s y / a (s y) * magneticDerivative B (strengthSq B) y /
        strengthSq B y ^ 2 := by
  have hgp : gradient p y = (pressureSlope p s y / a (s y)) • gradient Ψ y := by
    rw [gradient, gradient, pressure_fderiv_smul hF hC hy ha hA, map_smulₛₗ]
    simp
  have hpair : inner ℝ (B y) (K y) = A (s y) := hC.extended.regular.pairing y hy
  unfold magneticDerivative
  rw [hF.equilibrium.fderiv_parallelCurrentCoeff hy.1, hgp,
    hC.extended.primitive.gradient_eq y hy.1, cross_smul_right, cross_cross_eq, map_smul,
    map_sub, map_smul, map_smul, hC.extended.regular.strength_deriv y hy, hpair]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  ring

theorem current_zero (hF : IsAngularFilling U Γ B p s I) {y : E3} (hy : y ∈ U)
    (hp : fderiv ℝ p y = 0) : magneticDerivative B (parallelCurrentCoeff B) y = 0 := by
  unfold magneticDerivative
  rw [hF.equilibrium.fderiv_parallelCurrentCoeff hy,
    PrimitiveRank.gradient_eq_zero_of_fderiv hp, cross_zero_right, map_zero, zero_div]

/-- On the core `dp`, `dA` and `dΨ` vanish. -/
theorem core_fderiv (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ Γ) :
    fderiv ℝ p y = 0 ∧ fderiv ℝ (angularPairing B K) y = 0 ∧ fderiv ℝ Ψ y = 0 := by
  have hp := hC.axial.pressure_critical y hy
  have hΨ := hC.critical y hy
  refine ⟨hp, ContinuousLinearMap.ext fun w => ?_, hΨ⟩
  have h := (identities_solid hF hC).averaged y (core_subset hF hy) w
  rw [hp, hΨ] at h
  simpa using h

theorem inside_subset_solid (hF : IsAngularFilling U Γ B p s I) (t : ℝ) :
    inside U Γ s t ⊆ U := fun _ hx => hx.elim (fun h => core_subset hF h) fun h => h.1.1

theorem inside_mono {t t' : ℝ} (h : t ≤ t') : inside U Γ s t ⊆ inside U Γ s t' := by
  rintro x (hx | ⟨hx, hxs⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨hx, hxs.trans h⟩

/-- The uniform estimates of `PrimitiveRanks`. -/
theorem coreEstimates_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) : HasCoreEstimates U Γ B p s I Φ K Ψ a := by
  have hU := hF.equilibrium.isOpen
  have hA₀ := hC.pairing_pos
  obtain ⟨t₁, ht₁, C₁, hC₁, hslope⟩ := slope_bound hF hC
  have hAc : ContinuousOn (angularPairing B K) U := by
    show ContinuousOn (fun x => inner ℝ (B x) (K x)) U
    exact hF.equilibrium.field_smooth.continuousOn.inner
      hC.extended.action.generator_smooth.continuousOn
  have hW : IsOpen (U ∩ angularPairing B K ⁻¹' Ioi (A₀ / 2)) :=
    hAc.isOpen_inter_preimage hU isOpen_Ioi
  have hΓW : Γ ⊆ U ∩ angularPairing B K ⁻¹' Ioi (A₀ / 2) := fun x hx =>
    ⟨core_subset hF hx, by
      show A₀ / 2 < angularPairing B K x
      rw [hC.pairing x hx]
      linarith⟩
  obtain ⟨t₂, ht₂, hinW⟩ := hF.shrinking _ hW hΓW
  set t₀ := min t₁ t₂ with ht₀_def
  have ht₀1 : t₀ ≤ t₁ := min_le_left _ _
  have ht₀2 : t₀ ≤ t₂ := min_le_right _ _
  have ht₀ : t₀ ∈ I := by
    rcases min_choice t₁ t₂ with h | h <;> rw [ht₀_def, h] <;> assumption
  have hK := (hF.enclosed t₀ ht₀).1
  obtain ⟨Λ, hΛ⟩ := hK.exists_bound_of_continuousOn
    ((identities_solid hF hC).mean_smooth.continuousOn.mono (inside_subset_solid hF t₀))
  obtain ⟨MF, hMF⟩ := hK.exists_bound_of_continuousOn
    (((contDiffOn_strengthSq hF).continuousOn.inv₀ fun x hx => strengthSq_ne_zero hF hx).mono
      (inside_subset_solid hF t₀))
  have hΛ' : ∀ x ∈ inside U Γ s t₀, |actionMean Φ (parallelCurrentCoeff B) x| ≤ |Λ| :=
    fun x hx => by
      have := hΛ x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self Λ)
  have hMF' : ∀ x ∈ inside U Γ s t₀, |(strengthSq B x)⁻¹| ≤ |MF| := fun x hx => by
    have := hMF x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self MF)
  set C : ℝ := 2 * C₁ / A₀ + C₁ * |MF| + |Λ| + C₁ * |MF| ^ 2 + C₁ + 1 with hCdef
  have hm1 : 0 ≤ C₁ * |MF| ^ 2 := mul_nonneg hC₁ (sq_nonneg _)
  have hm2 : 0 ≤ C₁ * |MF| := mul_nonneg hC₁ (abs_nonneg _)
  have hm3 : 0 ≤ 2 * C₁ / A₀ := by positivity
  have hm4 : 0 ≤ |Λ| := abs_nonneg _
  have hCpos : 0 < C := by rw [hCdef]; linarith
  have hC1 : 2 * C₁ / A₀ + (C₁ * |MF| + |Λ|) ≤ C := by rw [hCdef]; linarith
  have hC2 : C₁ * |MF| ^ 2 ≤ C := by rw [hCdef]; linarith
  have hC3 : C₁ ≤ C := by rw [hCdef]; linarith
  have hκ : ∀ y ∈ U \ Γ, s y ≤ t₀ → a (s y) ≠ 0 →
      |A (s y) * pressureSlope p s y / a (s y)| ≤ C₁ := fun y hy hys ha =>
    hslope (s y) (label_mem' hF hy) (hys.trans ht₀1) ha y ⟨hy, rfl⟩
  have hApos : ∀ y ∈ U \ Γ, s y ≤ t₀ → A₀ / 2 < A (s y) := fun y hy hys => by
    have := (hinW (inside_mono ht₀2 (Or.inr ⟨hy, hys⟩))).2
    rw [← hC.extended.regular.pairing y hy]
    exact this
  have main : ∀ x ∈ inside U Γ s t₀,
      ‖fderiv ℝ p x‖ + ‖fderiv ℝ (angularPairing B K) x‖ ≤ C * ‖fderiv ℝ Ψ x‖ ∧
        |magneticDerivative B (parallelCurrentCoeff B) x| ≤
          C * |magneticDerivative B (strengthSq B) x| := by
    intro x hx
    rcases hx with hx | ⟨hx, hxs⟩
    · obtain ⟨hp, hA, hΨ⟩ := core_fderiv hF hC hx
      refine ⟨?_, ?_⟩
      · rw [hp, hA, hΨ]
        simp
      · rw [current_zero hF (core_subset hF hx) hp, abs_zero]
        positivity
    by_cases ha : a (s x) = 0
    · obtain ⟨hA, hp, -⟩ := (regularDefect_band hF hC).zero_speed x hx ha
      refine ⟨?_, ?_⟩
      · rw [hp, hA, norm_zero, add_zero]
        positivity
      · rw [current_zero hF hx.1 hp, abs_zero]
        positivity
    have hApos' := hApos x hx hxs
    have hA : A (s x) ≠ 0 := by
      intro h
      rw [h] at hApos'
      linarith
    have hk := hκ x hx hxs ha
    have hF' := hMF' x (Or.inr ⟨hx, hxs⟩)
    have hL' := hΛ' x (Or.inr ⟨hx, hxs⟩)
    set κ := A (s x) * pressureSlope p s x / a (s x) with hκdef
    set c := pressureSlope p s x / a (s x) with hcdef
    have hc : |c| ≤ 2 * C₁ / A₀ := by
      have h1 : κ = A (s x) * c := by rw [hκdef, hcdef]; ring
      have h2 : |c| * A (s x) = |κ| := by
        rw [h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < A (s x))]
        ring
      have h3 : |c| * (A₀ / 2) ≤ |c| * A (s x) :=
        mul_le_mul_of_nonneg_left hApos'.le (abs_nonneg c)
      rw [le_div_iff₀ hA₀]
      linarith
    have hd : |deriv A (s x) / a (s x)| ≤ C₁ * |MF| + |Λ| := by
      rw [deriv_ratio_eq hF hC hx ha, ← hκdef]
      calc |-κ * (strengthSq B x)⁻¹ - actionMean Φ (parallelCurrentCoeff B) x|
          ≤ |κ| * |(strengthSq B x)⁻¹| + |actionMean Φ (parallelCurrentCoeff B) x| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_neg]
        _ ≤ C₁ * |MF| + |Λ| := add_le_add (mul_le_mul hk hF' (abs_nonneg _) hC₁) hL'
    have hn := norm_nonneg (fderiv ℝ Ψ x)
    refine ⟨?_, ?_⟩
    · rw [pressure_fderiv_smul hF hC hx ha hA, pairing_fderiv_smul hF hC hx ha, norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← hcdef, ← add_mul]
      exact mul_le_mul_of_nonneg_right ((add_le_add hc hd).trans hC1) hn
    · rw [current_eq hF hC hx ha hA, ← hκdef]
      have e : κ * magneticDerivative B (strengthSq B) x / strengthSq B x ^ 2 =
          κ * (strengthSq B x)⁻¹ ^ 2 * magneticDerivative B (strengthSq B) x := by ring
      rw [e, abs_mul, abs_mul, abs_pow]
      have h1 : |κ| * |(strengthSq B x)⁻¹| ^ 2 ≤ C₁ * |MF| ^ 2 :=
        mul_le_mul hk (pow_le_pow_left₀ (abs_nonneg _) hF' 2) (by positivity) hC₁
      exact mul_le_mul_of_nonneg_right (h1.trans hC2) (abs_nonneg _)
  have sec : ∀ t ∈ I, t ≤ t₀ → a t ≠ 0 →
      ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t,
        |actionMean Φ (parallelCurrentCoeff B) x - actionMean Φ (parallelCurrentCoeff B) y| ≤
          C * |(strengthSq B x)⁻¹ - (strengthSq B y)⁻¹| := by
    intro t ht htt ha x hx y hy
    have hk : |A t * pressureSlope p s x / a t| ≤ C₁ := hslope t ht (htt.trans ht₀1) ha x hx
    rw [secant_eq hF hC ha hx hy, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (hk.trans hC3) (abs_nonneg _)
  exact ⟨t₀, ht₀, C, hCpos, main, sec⟩

/-- The uniform estimates of `PrimitiveRanks` in closed form. -/
theorem coreEstimates :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
            HasCoreEstimates U Γ B p s I Φ K Ψ a :=
  fun _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ hC => coreEstimates_of hF hC

end Estimates

end PrimitiveRank

end QS
