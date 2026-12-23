module

public import QS.Statements.FlatFrontierEstimates
import QS.Lib.ParametricIntegral
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesPhysical
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The estimate `Ψ - ψ ∈ 𝔏`. Along the rotation `d/dt Ψ(T_t x) = ⟨∇Ψ, R⟩ = -⟨∇Ψ, v⟩`, as
`⟨∇Ψ, Z⟩ = ⟨B × Z, Z⟩ = 0`. So `Ψ - ψ = (2π)⁻¹ ∫₀^{2π} ∫₀^u q(T_t x) dt du` with
`q = ⟨∇Ψ, v⟩ ∈ 𝔏`. In the chart the rotation is a translation in `φ`; rescaled to `[0, 1]²`
this is a parametric integral of translates of `q ∘ χ`, and every derivative passes under the
integral sign (`norm_iteratedFDeriv_paramIntegral_le`, from `QS.Lib.ParametricIntegral`). -/

namespace QS.FlatCollar

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-! ### Derivatives of parametric integrals -/

section Param

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]

omit [ProperSpace H] in
theorem paramDeriv_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set H}
    (hU : IsOpen U) {k : H × ℝ → F} (hk : ContDiffOn ℝ ∞ k (U ×ˢ univ)) {q : H} (hq : q ∈ U)
    (τ : ℝ) : paramDeriv k (q, τ) = fderiv ℝ (fun q' => k (q', τ)) q := by
  have hkd : DifferentiableAt ℝ k (q, τ) :=
    (hk.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt (by simp)
  have hin : HasFDerivAt (fun q' : H => (q', τ)) ((ContinuousLinearMap.id ℝ H).prod 0) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const τ q)
  exact ((hkd.hasFDerivAt.comp q hin).fderiv).symm

/-- Every derivative of `p ↦ ∫₀¹ k(p, τ) dτ` is bounded by the same derivative of the
integrand, uniformly in `τ`. -/
public theorem norm_iteratedFDeriv_paramIntegral_le {U : Set H} (hU : IsOpen U) (i : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : H × ℝ → F},
      ContDiffOn ℝ ∞ k (U ×ˢ univ) → ∀ {p : H}, p ∈ U → ∀ {M : ℝ},
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (fun q => k (q, τ)) p‖ ≤ M) →
      ‖iteratedFDeriv ℝ i (fun q => ∫ τ in (0 : ℝ)..1, k (q, τ)) p‖ ≤ M := by
  induction i with
  | zero =>
    intro F _ _ _ k hk p hp M hM
    rw [norm_iteratedFDeriv_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
      (f := fun τ => k (p, τ)) (fun τ hτ => by
        rw [uIoc_of_le zero_le_one] at hτ
        have := hM τ (Ioc_subset_Icc_self hτ)
        rwa [norm_iteratedFDeriv_zero] at this)
    simpa using h
  | succ i ih =>
    intro F _ _ _ k hk p hp M hM
    have hev : fderiv ℝ (fun q => ∫ τ in (0 : ℝ)..1, k (q, τ)) =ᶠ[𝓝 p]
        fun q => ∫ τ in (0 : ℝ)..1, paramDeriv k (q, τ) := by
      filter_upwards [hU.mem_nhds hp] with q hq using (hasFDerivAt_paramIntegral hU hk hq).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ i).eq_of_nhds]
    refine ih (contDiffOn_paramDeriv hU hk) hp fun τ hτ => ?_
    have hev2 : (fun q => paramDeriv k (q, τ)) =ᶠ[𝓝 p] fderiv ℝ (fun q' => k (q', τ)) := by
      filter_upwards [hU.mem_nhds hp] with q hq using paramDeriv_eq hU hk hq τ
    rw [(hev2.iteratedFDeriv ℝ i).eq_of_nhds, norm_iteratedFDeriv_fderiv]
    exact hM τ hτ

end Param

/-! ### The rotation in the chart -/

public theorem chart_rotate (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ}
    (hy : y.1 ∈ Icc (-d.ε) d.ε) (t : ℝ) :
    rotatePoint d.o d.e t (d.χ y) = d.χ (y + (0, 0, t)) := by
  obtain ⟨r, m, φ⟩ := y
  have h : ((r, m, φ) : ℝ × ℝ × ℝ) + (0, 0, t) = (r, m, φ + t) := by simp
  rw [h, hd.rotation r hy m φ, hd.rotation r hy m (φ + t), add_comm φ t,
    rotatePoint_add hd.frontier.unit]

/-- The primitive changes along the rotation by the departure only. -/
theorem hasDerivAt_primitive_rotate (d : FlatCollar) (hd : d.Valid) {x : E3} (hx : x ∈ d.W)
    (t : ℝ) :
    HasDerivAt (fun t => d.Ψ (rotatePoint d.o d.e t x))
      (-inner ℝ (gradient d.Ψ (rotatePoint d.o d.e t x))
        (d.departure (rotatePoint d.o d.e t x))) t := by
  set z := rotatePoint d.o d.e t x
  have hzW : z ∈ d.W := hd.stable x hx t
  have hzV : z ∈ d.V := hd.sub hzW
  have hΨ : DifferentiableAt ℝ d.Ψ z :=
    (hd.primitive.smooth.contDiffAt (hd.frontier.band.label.isOpen.mem_nhds hzV)).differentiableAt
      (by simp)
  have h := hΨ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rotatePoint hd.frontier.unit x t)
  refine h.congr_deriv ?_
  have hg : fderiv ℝ d.Ψ z (rotationField d.o d.e z) =
      inner ℝ (gradient d.Ψ z) (rotationField d.o d.e z) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hZ : inner ℝ (gradient d.Ψ z) (d.Z z) = 0 := by
    rw [hd.primitive.gradient_eq z hzV]; exact inner_cross_self_right _ _
  rw [hg]
  have hdep : d.departure z = d.Z z - rotationField d.o d.e z := rfl
  rw [hdep, inner_sub_right, hZ]
  ring

/-- The scalar `q = ⟨∇Ψ, v⟩`. -/
theorem q_smooth (d : FlatCollar) (hd : d.Valid) :
    ContDiffOn ℝ ∞ (fun x => inner ℝ (gradient d.Ψ x) (d.departure x)) d.V :=
  (contDiffOn_gradient hd.primitive.smooth hd.frontier.band.label.isOpen).inner ℝ
    (departure_smooth d hd)

/-- The exact formula for `Ψ - ψ` in the chart, on `[0, 1]²`. -/
theorem mean_formula (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ} (hy : |y.1| < d.ε) :
    (d.Ψ - d.mean) (d.χ y) = ∫ σ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      (2 * Real.pi * σ) * inner ℝ (gradient d.Ψ (d.χ (y + (0, 0, 2 * Real.pi * σ * s))))
        (d.departure (d.χ (y + (0, 0, 2 * Real.pi * σ * s)))) := by
  have hb : y ∈ d.box := d.mem_box_of_abs_lt hy
  set x := d.χ y with hxdef
  have hxW : x ∈ d.W := (hd.chart y hb).2.2.1
  set q : E3 → ℝ := fun x => inner ℝ (gradient d.Ψ x) (d.departure x) with hqdef
  have hqc : ContinuousOn q d.V := (q_smooth d hd).continuousOn
  have hrot : ∀ t, rotatePoint d.o d.e t x = d.χ (y + (0, 0, t)) := fun t => chart_rotate d hd hb.1 t
  have hcontT : Continuous fun t => rotatePoint d.o d.e t x :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotatePoint hd.frontier.unit x t).continuousAt
  have hmemV : ∀ t, rotatePoint d.o d.e t x ∈ d.V := fun t => hd.sub (hd.stable x hxW t)
  have hqT : Continuous fun t => q (rotatePoint d.o d.e t x) :=
    hqc.comp_continuous hcontT hmemV
  have hΨT : Continuous fun t => d.Ψ (rotatePoint d.o d.e t x) :=
    hd.primitive.smooth.continuousOn.comp_continuous hcontT hmemV
  -- Ψ(T_u x) - Ψ(x) = -∫₀ᵘ q(T_t x) dt
  have hftc : ∀ u, d.Ψ x - d.Ψ (rotatePoint d.o d.e u x) =
      ∫ t in (0 : ℝ)..u, q (rotatePoint d.o d.e t x) := by
    intro u
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => d.Ψ (rotatePoint d.o d.e t x))
      (fun t _ => hasDerivAt_primitive_rotate d hd hxW t) ((hqT.neg).intervalIntegrable 0 u)
    rw [intervalIntegral.integral_neg, rotatePoint_zero] at h
    linarith
  -- the mean
  have hmean : (d.Ψ - d.mean) x = (∫ u in (0 : ℝ)..2 * Real.pi,
      ∫ t in (0 : ℝ)..u, q (rotatePoint d.o d.e t x)) / (2 * Real.pi) := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp only [Pi.sub_apply, mean, actionMean]
    simp_rw [← hftc]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hΨT.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  -- rescale both integrals to [0, 1]
  have hinner : ∀ u, ∫ t in (0 : ℝ)..u, q (rotatePoint d.o d.e t x) =
      u * ∫ s in (0 : ℝ)..1, q (rotatePoint d.o d.e (u * s) x) := by
    intro u
    have := intervalIntegral.smul_integral_comp_mul_left
      (f := fun t => q (rotatePoint d.o d.e t x)) (a := 0) (b := 1) u
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    exact this.symm
  have houter := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u => u * ∫ s in (0 : ℝ)..1, q (rotatePoint d.o d.e (u * s) x))
    (a := 0) (b := 1) (2 * Real.pi)
  simp only [mul_zero, mul_one, smul_eq_mul] at houter
  rw [hmean]
  simp_rw [hinner]
  rw [← houter]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpi]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hqdef, hrot]

/-! ### The difference between the primitive and its mean -/

/-- `q ∘ χ ∈ 𝔏`, by multiplication of the departure by smooth coefficients. -/
theorem q_bound (d : FlatCollar) (hd : d.Valid) :
    d.Bound 1 {fun y => ((inner ℝ (gradient d.Ψ (d.χ y)) (d.departure (d.χ y)) : ℝ) : ℂ)} := by
  have hV := hd.frontier.band.label.isOpen
  have hg := contDiffOn_gradient hd.primitive.smooth hV
  have coef : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun x => ((gradient d.Ψ x i : ℝ) : ℂ)) d.V :=
    fun i => Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hg)
  have term : ∀ i : Fin 3, d.Bound 1 {((fun y => ((gradient d.Ψ (d.χ y) i : ℝ) : ℂ)) *
      fun y => ((d.departure (d.χ y) i : ℝ) : ℂ))} :=
    fun i => bound_coeff_physical d hd (coef i) (departure_bound_of_valid d hd i)
  have hsum := bound_add₁ d (bound_add₁ d (term 0) (term 1)) (term 2)
  refine bound_congr d (fun y _ => ?_) hsum
  simp only [Pi.add_apply, Pi.mul_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  push_cast
  ring

/-- The bound on `Ψ - ψ`. -/
public theorem mean_bound_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.ScalarBound 1 (d.Ψ - d.mean) := by
  have hε := hd.width
  have hV := hd.frontier.band.label.isOpen
  set U : Set (ℝ × ℝ × ℝ) := {y | |y.1| < d.ε} with hUdef
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  set Qc : Signal := fun y => ((inner ℝ (gradient d.Ψ (d.χ y)) (d.departure (d.χ y)) : ℝ) : ℂ)
    with hQcdef
  have hQs : ∀ y ∈ U, ContDiffAt ℝ ∞ Qc y := fun y hy =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (contDiffAt_comp_chart d hd hV hd.sub (q_smooth d hd) (d.mem_box_of_abs_lt hy))
  have hQb := q_bound d hd
  -- the integrand on ([y, σ], s)
  set k₂ : ((ℝ × ℝ × ℝ) × ℝ) × ℝ → ℂ := fun w =>
    ((2 * Real.pi * w.1.2 : ℝ) : ℂ) * Qc (w.1.1 + (0, 0, 2 * Real.pi * w.1.2 * w.2)) with hk₂
  have hshift : ∀ y ∈ U, ∀ t : ℝ, y + (0, 0, t) ∈ U := fun y hy t => by simpa [hUdef] using hy
  have hk₂s : ContDiffOn ℝ ∞ k₂ ((U ×ˢ univ) ×ˢ univ) := by
    intro w hw
    have hmem := hshift w.1.1 hw.1.1 (2 * Real.pi * w.1.2 * w.2)
    have hin : ContDiffAt ℝ ∞ (fun w : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
        w.1.1 + ((0 : ℝ), (0 : ℝ), 2 * Real.pi * w.1.2 * w.2)) w := by fun_prop
    have h1 := (hQs _ hmem).comp w hin
    have h2' : ContDiffAt ℝ ∞ (fun w : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => 2 * Real.pi * w.1.2) w := by
      fun_prop
    have h2 := Complex.ofRealCLM.contDiff.contDiffAt.comp w h2'
    exact (h2.mul h1).contDiffWithinAt
  set Hf : (ℝ × ℝ × ℝ) × ℝ → ℂ := fun p => ∫ s in (0 : ℝ)..1, k₂ (p, s) with hHf
  have hHs : ContDiffOn ℝ ∞ Hf (U ×ˢ univ) :=
    contDiffOn_paramIntegral_infty (hU.prod isOpen_univ) hk₂s
  set G : Signal := fun y => ∫ σ in (0 : ℝ)..1, Hf (y, σ) with hG
  have hGs : ContDiffOn ℝ ∞ G U := contDiffOn_paramIntegral_infty hU hHs
  -- the bound for G
  have hGb : d.Bound 1 {G} := by
    refine ⟨⟨d.ε / 2, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rintro _ rfl y hy
      have hyU : y ∈ U := by
        show |y.1| < d.ε
        rw [abs_of_nonneg hy.1.1]; linarith [hy.1.2]
      exact hGs.contDiffAt (hU.mem_nhds hyU)
    · intro j γ h0 h1 hk
      obtain ⟨C, hC, η, hη, B⟩ := hQb.2 j γ h0 h1 hk
      refine ⟨2 * Real.pi * C, by positivity, min η (d.ε / 2),
        ⟨lt_min hη.1 (by linarith), (min_le_right _ _).trans (by linarith)⟩, ?_⟩
      rintro τ hτ _ rfl y hy i hi
      have hτη : τ ∈ Ioc 0 η := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
      have hyU : y ∈ U := by
        show |y.1| < d.ε
        rw [abs_of_nonneg hy.1.1]
        linarith [hy.1.2, hτ.2.trans (min_le_right _ _)]
      have hFk : 0 ≤ C * d.F τ ^ ((1 : ℝ) - γ) :=
        (norm_nonneg _).trans (B τ hτη Qc rfl y hy 0 (Nat.zero_le _))
      refine norm_iteratedFDeriv_paramIntegral_le hU i hHs hyU fun σ hσ => ?_
      have hmap : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => ((w.1, σ), w.2)) := by fun_prop
      have hkσ : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => k₂ ((w.1, σ), w.2)) (U ×ˢ univ) :=
        hk₂s.comp hmap.contDiffOn fun w hw => ⟨⟨hw.1, trivial⟩, trivial⟩
      refine norm_iteratedFDeriv_paramIntegral_le hU i hkσ hyU fun s hs => ?_
      -- one translate of `Qc`, times `2πσ`
      have hc : ∀ z, k₂ ((z, σ), s) = ((2 * Real.pi * σ : ℝ) : ℂ) *
          Qc (z + (0, 0, 2 * Real.pi * σ * s)) := fun z => rfl
      have hfun : (fun z => k₂ ((z, σ), s)) =
          (2 * Real.pi * σ : ℝ) • fun z => Qc (z + (0, 0, 2 * Real.pi * σ * s)) := by
        funext z; rw [hc]; simp [Complex.real_smul]
      have hmem := hshift y hyU (2 * Real.pi * σ * s)
      have hsm : ContDiffAt ℝ i (fun z => Qc (z + (0, 0, 2 * Real.pi * σ * s))) y :=
        contDiffAt_infty.mp ((hQs _ hmem).comp y (contDiffAt_id.add contDiffAt_const)) i
      rw [hfun, iteratedFDeriv_const_smul_apply hsm, norm_smul, Real.norm_eq_abs,
        iteratedFDeriv_comp_add_right]
      have hys : y + (0, 0, 2 * Real.pi * σ * s) ∈ strip τ := ⟨by simpa using hy.1, trivial⟩
      have hB := B τ hτη Qc rfl _ hys i hi
      have hσ1 : |2 * Real.pi * σ| ≤ 2 * Real.pi := by
        rw [abs_of_nonneg (by have := hσ.1; positivity)]
        have := hσ.2; nlinarith [Real.pi_pos]
      calc |2 * Real.pi * σ| * ‖iteratedFDeriv ℝ i Qc (y + (0, 0, 2 * Real.pi * σ * s))‖
          ≤ 2 * Real.pi * (C * d.F τ ^ ((1 : ℝ) - γ)) :=
            mul_le_mul hσ1 hB (norm_nonneg _) (by positivity)
        _ = 2 * Real.pi * C * d.F τ ^ ((1 : ℝ) - γ) := by ring
  refine bound_congr d (fun y hy => ?_) hGb
  rw [mean_formula d hd hy]
  simp only [hG, hHf, hk₂, hQcdef]
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ => ?_
  push_cast
  ring

end QS.FlatCollar
