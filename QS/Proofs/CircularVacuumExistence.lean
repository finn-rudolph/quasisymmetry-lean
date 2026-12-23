module

public import QS.Defs.CircularVacuum
import QS.Lib.CauchyKovalevskaya
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic

/-! Existence of `IsCircularVacuumSolution` from the periodic scalar
Cauchy–Kovalevskaya theorem `QS.CauchyKovalevskaya`.

The flux coordinates `Y = (ρ, z)` come from a potential. With `ρ² / 2 = 9/4 + uₛ` and
`z = uₜ`, the hodograph system `ρρₜ = z_θ`, `zₜ = -ρ_θ/ρ` holds exactly when
`uₜₛ = uₛₜ` (symmetry) and `uₜₜ = -uₛₛ / (2 (9/4 + uₛ))`, an analytic equation in normal
form. The circle `(2 + cos θ, sin θ)` gives the periodic analytic data
`u = 2 sin θ + sin 2θ / 8` (the periodic part of `∫ ρ²/2`) and `uₜ = sin θ`. Only
`QS.CauchyKovalevskaya` is used, not the curve reduction `QS.CK.normalCoordinates`. -/

namespace QS.CircularVacuumExistence

open Filter Topology CK Real
open scoped ContDiff

noncomputable section

/-- Initial value of the periodic potential. -/
def g (θ : ℝ) : ℝ := 2 * sin θ + sin (2 * θ) / 8

/-- Initial time derivative of the potential, the height `z`. -/
def h (θ : ℝ) : ℝ := sin θ

/-- `uₜₜ = -uₛₛ / (2 (9/4 + uₛ))`. -/
def F (a : Args) : ℝ := -a.2.2.2.2 / (2 * (9 / 4 + a.2.2.1.2))

theorem hasDerivAt_g (θ : ℝ) : HasDerivAt g (2 * cos θ + cos (2 * θ) / 4) θ := by
  have h2 : HasDerivAt (fun x => sin (2 * x)) (cos (2 * θ) * (2 * 1)) θ :=
    ((hasDerivAt_id' θ).const_mul 2).sin
  have := ((hasDerivAt_sin θ).const_mul 2).add (h2.div_const 8)
  exact this.congr_deriv (by ring)

theorem deriv_g (θ : ℝ) : deriv g θ = 2 * cos θ + cos (2 * θ) / 4 := (hasDerivAt_g θ).deriv

theorem square (θ : ℝ) : 2 * (9 / 4 + deriv g θ) = (2 + cos θ) ^ 2 := by
  rw [deriv_g, cos_two_mul]; ring

theorem radius_pos (θ : ℝ) : 0 < 2 + cos θ := by linarith [neg_one_le_cos θ]

theorem data : Data (2 * π) F g h where
  period_pos := two_pi_pos
  g_periodic θ := by
    simp only [g]
    rw [show 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi,
      sin_add_two_pi]
  h_periodic θ := sin_add_two_pi θ
  g_analytic θ := by
    have hs : AnalyticAt ℝ (fun x : ℝ => sin (2 * x)) θ :=
      analyticAt_sin.comp (analyticAt_const.fun_mul analyticAt_id)
    exact (analyticAt_const.fun_mul analyticAt_sin).fun_add (hs.fun_div analyticAt_const
      (by norm_num))
  h_analytic _ := analyticAt_sin
  F_periodic _ _ _ _ _ := rfl
  F_analytic s := by
    have num : AnalyticAt ℝ (fun a : Args => a.2.2.2.2) (initialJet g h s) :=
      analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
    have den : AnalyticAt ℝ (fun a : Args => a.2.2.1.2) (initialJet g h s) :=
      analyticAt_snd.comp (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
    refine num.fun_neg.fun_div (analyticAt_const.fun_mul (analyticAt_const.fun_add den)) ?_
    change 2 * (9 / 4 + deriv g s) ≠ 0
    rw [square]
    exact (pow_pos (radius_pos s) 2).ne'

theorem isOpen_strip (δ : ℝ) : IsOpen (strip δ) := isOpen_Ioo.prod isOpen_univ

theorem strip_mono {ε δ : ℝ} (h : ε ≤ δ) : strip ε ⊆ strip δ := fun q hq =>
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩

/-- The tangential derivative of `u` on the initial line is `g'`. -/
theorem d₂_initial {u : ℝ × ℝ → ℝ} {δ : ℝ} (hu : Solution F g h δ u) (s : ℝ) :
    d₂ u (0, s) = deriv g s := by
  have hm : ((0 : ℝ), s) ∈ strip δ := ⟨⟨neg_lt_zero.mpr hu.width, hu.width⟩, trivial⟩
  have hd : DifferentiableAt ℝ u (0, s) :=
    (hu.analytic _ hm).differentiableAt
  have hl : HasDerivAt (fun r : ℝ => ((0 : ℝ), r)) (0, 1) s :=
    (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
  have hc := hd.hasFDerivAt.comp_hasDerivAt s hl
  have e : (fun r => u (0, r)) = g := funext hu.value
  have hg : HasDerivAt g (fderiv ℝ u (0, s) (0, 1)) s := by
    rw [← e]; exact hc
  exact hg.deriv.symm

/-- The derivative of `u` is periodic on the strip. -/
theorem fderiv_periodic {u : ℝ × ℝ → ℝ} {δ : ℝ} (per : PeriodicOnStrip (2 * π) δ u)
    {q : ℝ × ℝ} (hq : q ∈ strip δ) :
    fderiv ℝ u (q + (0, 2 * π)) = fderiv ℝ u q := by
  rw [← fderiv_comp_add_right]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_strip δ).mem_nhds hq] with x hx
  have e : x + ((0 : ℝ), 2 * π) = (x.1, x.2 + 2 * π) := by ext <;> simp
  rw [e]
  exact per x.1 hx.1 x.2

theorem fderiv_periodic_apply {u : ℝ × ℝ → ℝ} {δ : ℝ} (per : PeriodicOnStrip (2 * π) δ u)
    {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ) (v : ℝ × ℝ) :
    Function.Periodic (fun s => fderiv ℝ u (t, s) v) (2 * π) := by
  intro s
  have e : ((t, s + 2 * π) : ℝ × ℝ) = (t, s) + (0, 2 * π) := by ext <;> simp
  simp only
  rw [e, fderiv_periodic per ⟨ht, trivial⟩]

/-- A strip on which `9/4 + uₛ > 0`, by compactness of one period. -/
theorem exists_positive_strip {u : ℝ × ℝ → ℝ} {δ : ℝ} (hu : Solution F g h δ u)
    (per : PeriodicOnStrip (2 * π) δ u) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ q ∈ strip ε, 0 < 9 / 4 + d₂ u q := by
  have hDu : AnalyticOnNhd ℝ (fderiv ℝ u) (strip δ) := hu.analytic.fderiv
  have hc : ContinuousOn (fun q => 9 / 4 + d₂ u q) (strip δ) :=
    continuousOn_const.add ((hDu.continuousOn).clm_apply continuousOn_const)
  have hW := hc.isOpen_inter_preimage (isOpen_strip δ) (isOpen_Ioi (a := (0 : ℝ)))
  have hsub : ({0} : Set ℝ) ×ˢ Set.Icc 0 (2 * π) ⊆
      strip δ ∩ (fun q => 9 / 4 + d₂ u q) ⁻¹' Set.Ioi 0 := by
    rintro ⟨t, s⟩ ⟨ht, -⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨⟨⟨neg_lt_zero.mpr hu.width, hu.width⟩, trivial⟩, ?_⟩
    show 0 < 9 / 4 + d₂ u (0, s)
    rw [d₂_initial hu s]
    nlinarith [square s, pow_pos (radius_pos s) 2]
  obtain ⟨U, W, hU, -, h0U, hIW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  have hmem : ∀ t ∈ Set.Ioo (-ε) ε, t ∈ U := fun t ht =>
    hball (by rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact ht)
  have h0W : (0 : ℝ) ∈ W := hIW ⟨le_rfl, two_pi_pos.le⟩
  have hεδ : ε ≤ δ := by
    by_contra hlt
    push Not at hlt
    have : δ ∈ Set.Ioo (-ε) ε := ⟨by linarith [hu.width], hlt⟩
    have := (hUW (show ((δ, 0) : ℝ × ℝ) ∈ U ×ˢ W from ⟨hmem δ this, h0W⟩)).1.1.2
    exact lt_irrefl _ this
  refine ⟨ε, hε, hεδ, ?_⟩
  rintro ⟨t, s⟩ ⟨ht, -⟩
  have htδ : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp := fderiv_periodic_apply per htδ (0, 1)
  have hmod := toIcoMod_mem_Ico two_pi_pos 0 s
  have e : d₂ u (t, s) = d₂ u (t, toIcoMod two_pi_pos 0 s) := by
    show fderiv ℝ u (t, s) (0, 1) = fderiv ℝ u (t, toIcoMod two_pi_pos 0 s) (0, 1)
    rw [toIcoMod]
    exact (hp.sub_zsmul_eq _).symm
  rw [e]
  exact (hUW (show ((t, toIcoMod two_pi_pos 0 s) : ℝ × ℝ) ∈ U ×ˢ W from
    ⟨hmem t ht, hIW ⟨hmod.1, by linarith [hmod.2]⟩⟩)).2

/-- The flux coordinates from the potential. -/
def flux (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (√(2 * (9 / 4 + d₂ u q)), d₁ u q)

theorem hasFDerivAt_fderiv_apply {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) q) (w : ℝ × ℝ) :
    HasFDerivAt (fun y => fderiv ℝ u y w) ((fderiv ℝ (fderiv ℝ u) q).flip w) q := by
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w q)
  simpa using this

/-- The hodograph equation: symmetry of `D²u` and the equation for `uₜₜ`. -/
theorem equation_flux {u : ℝ × ℝ → ℝ} {δ : ℝ} (sol : Solution F g h δ u)
    (hDu : AnalyticOnNhd ℝ (fderiv ℝ u) (strip δ)) {q : ℝ × ℝ} (hq : q ∈ strip δ)
    (hpos : 0 < 9 / 4 + d₂ u q) :
    fderiv ℝ (flux u) q (1, 0) =
      ((flux u q).1)⁻¹ • ((fderiv ℝ (flux u) q (0, 1)).2, -(fderiv ℝ (flux u) q (0, 1)).1) := by
  set D2 := fderiv ℝ (fderiv ℝ u) q with hD2
  have hda : DifferentiableAt ℝ (fderiv ℝ u) q := (hDu q hq).differentiableAt
  have hw := hasFDerivAt_fderiv_apply hda
  set ρ := √(2 * (9 / 4 + d₂ u q)) with hρdef
  have hρpos : 0 < ρ := Real.sqrt_pos.2 (mul_pos two_pos hpos)
  have hρsq : ρ ^ 2 = 2 * (9 / 4 + d₂ u q) := Real.sq_sqrt (mul_pos two_pos hpos).le
  have hρ : HasFDerivAt (fun y => √(2 * (9 / 4 + d₂ u y)))
      ((1 / (2 * ρ)) • ((2 : ℝ) • D2.flip (0, 1))) q :=
    (((hw (0, 1)).const_add (9 / 4)).const_mul 2).sqrt (mul_pos two_pos hpos).ne'
  have hY : HasFDerivAt (flux u) (((1 / (2 * ρ)) • ((2 : ℝ) • D2.flip (0, 1))).prod
      (D2.flip (1, 0))) q := hρ.prodMk (hw (1, 0))
  have hsym : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    ((sol.analytic q hq).contDiffAt (n := ω)).isSymmSndFDerivAt le_top _ _
  have heq := sol.equation q hq
  have e1 : d₁ (d₁ u) q = D2 (1, 0) (1, 0) := by
    show fderiv ℝ (fun y => fderiv ℝ u y (1, 0)) q (1, 0) = _
    rw [(hw (1, 0)).fderiv]; rfl
  have e2 : d₂ (d₂ u) q = D2 (0, 1) (0, 1) := by
    show fderiv ℝ (fun y => fderiv ℝ u y (0, 1)) q (0, 1) = _
    rw [(hw (0, 1)).fderiv]; rfl
  rw [e1] at heq
  simp only [F, jet, e2] at heq
  rw [hY.fderiv]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, flux, Prod.smul_mk]
  rw [← hρdef, heq, hsym, ← hρsq]
  ext
  · simp only; field_simp
  · simp only; field_simp

end

/-- The vacuum Grad–Shafranov Cauchy problem on the circle has a solution on a strip. -/
public theorem _root_.QS.exists_circularVacuumSolution :
    ∃ (δ : ℝ) (Y : ℝ × ℝ → ℝ × ℝ), IsCircularVacuumSolution δ Y := by
  obtain ⟨δ, u, sol, per, -, -⟩ := CauchyKovalevskaya data
  obtain ⟨ε, hε, hεδ, pos⟩ := exists_positive_strip sol per
  have hDu : AnalyticOnNhd ℝ (fderiv ℝ u) (strip δ) := sol.analytic.fderiv
  have hsub := strip_mono hεδ
  refine ⟨ε, flux u, ⟨hε, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- smoothness
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ u) (strip ε) :=
      (hDu.contDiffOn (isOpen_strip δ).uniqueDiffOn).mono hsub
    have h2 : ContDiffOn ℝ ∞ (fun q => d₂ u q) (strip ε) := hD.clm_apply contDiffOn_const
    have h1 : ContDiffOn ℝ ∞ (fun q => d₁ u q) (strip ε) := hD.clm_apply contDiffOn_const
    exact ((contDiffOn_const.mul (contDiffOn_const.add h2)).sqrt fun q hq =>
      (mul_pos two_pos (pos q hq)).ne').prodMk h1
  · -- periodicity
    intro t ht θ
    have htδ : t ∈ Set.Ioo (-δ) δ :=
      (hsub (show ((t, θ) : ℝ × ℝ) ∈ strip ε from ⟨ht, trivial⟩)).1
    have p1 := fderiv_periodic_apply per htδ (1, 0) θ
    have p2 := fderiv_periodic_apply per htδ (0, 1) θ
    simp only at p1 p2
    simp only [flux, d₁, d₂]
    rw [p1, p2]
  · -- positive radius
    intro t ht θ
    exact Real.sqrt_pos.2 (mul_pos two_pos (pos (t, θ) ⟨ht, trivial⟩))
  · -- initial circle
    intro θ
    simp only [flux]
    rw [d₂_initial sol θ, square, Real.sqrt_sq (radius_pos θ).le, sol.velocity]
    rfl
  · -- the hodograph equation
    intro t ht θ
    have hm : ((t, θ) : ℝ × ℝ) ∈ strip ε := ⟨ht, trivial⟩
    exact equation_flux sol hDu (hsub hm) (pos _ hm)

end QS.CircularVacuumExistence
