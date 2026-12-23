module

public import QS.Statements.FlatFrontierEstimates
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesMean
import QS.Proofs.FlatFrontierEstimatesRotating
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-! The estimate `B - B_* ∈ 𝔏`. With `∇Ψ = B × Z` and `⟨B, Z⟩ = A(Ψ)`,
`B = |Z|⁻²(Z × ∇Ψ + A(Ψ) Z)`, and `B_*` is the same expression in `(R, ∇ψ, A(ψ))`. The
expression is Lipschitz where `|Z|, |R|` are bounded below, so
`|B - B_*| ≤ C(|v| + |∇(Ψ - ψ)| + |Ψ - ψ|) ≤ C F^{1-γ}` on short slabs (interpolation, the
estimate on `Ψ - ψ`, and `A` Lipschitz on the compact interval `Ψ(D_{ε/2})`, which contains
`ψ` by the intermediate value theorem on the orbits). `B - B_*` is smooth on the collar, so
interpolation (`bound_one_of_order`) gives all derivatives. This route avoids rule 3. -/

namespace QS.FlatCollar

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff NNReal

/-! ### Elementary facts -/

theorem norm_cross_le_s (u v : E3) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h := norm_cross_sq_eq u v
  have h2 : ‖cross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [h, mul_pow]
    nlinarith [sq_nonneg (inner ℝ u v)]
  nlinarith [norm_nonneg (cross u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

theorem contDiff_rotatePoint_uncurry_s (o e : E3) :
    ContDiff ℝ ∞ fun q : E3 × ℝ => rotatePoint o e q.2 q.1 := by
  unfold rotatePoint rotateVector
  have hc : ContDiff ℝ ∞ fun y : E3 => cross e y :=
    contDiffOn_univ.1 (contDiffOn_cross contDiffOn_const contDiffOn_id)
  have h1 : ContDiff ℝ ∞ fun q : E3 × ℝ => q.1 - o := contDiff_fst.sub contDiff_const
  have hcos : ContDiff ℝ ∞ fun q : E3 × ℝ => Real.cos q.2 := Real.contDiff_cos.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ fun q : E3 × ℝ => Real.sin q.2 := Real.contDiff_sin.comp contDiff_snd
  exact contDiff_const.add (((hcos.smul h1).add (hsin.smul (hc.comp h1))).add
    (((contDiff_const.sub hcos).mul (h1.inner ℝ contDiff_const)).smul contDiff_const))

theorem mean_eq (d : FlatCollar) (x : E3) :
    d.mean x = (2 * π)⁻¹ * ∫ v in (0 : ℝ)..2 * π, d.Ψ (rotatePoint d.o d.e v x) := by
  show (∫ v in (0 : ℝ)..2 * π, d.Ψ (rotatePoint d.o d.e v x)) / (2 * π) = _
  rw [div_eq_inv_mul]

/-- The reference flux is smooth on the collar. -/
public theorem mean_smooth (d : FlatCollar) (hd : d.Valid) : ContDiffOn ℝ ∞ d.mean d.W := by
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun x u => d.Ψ (rotatePoint d.o d.e u x))
      (d.W ×ˢ uIcc 0 (2 * π)) :=
    (hd.primitive.smooth.mono hd.sub).comp (contDiff_rotatePoint_uncurry_s d.o d.e).contDiffOn
      fun q hq => hd.stable q.1 hq.1 q.2
  have hint := hf.parametric_intervalIntegral (μ := MeasureTheory.volume) hd.op
  exact (hint.const_smul ((2 * π)⁻¹ : ℝ)).congr fun x _ => by
    rw [mean_eq, smul_eq_mul]

/-- The reference flux is a value of the flux on the orbit (intermediate values). -/
public theorem mean_mem_orbit (d : FlatCollar) (hd : d.Valid) {x : E3} (hx : x ∈ d.W) :
    ∃ u ∈ Icc 0 (2 * π), d.Ψ (rotatePoint d.o d.e u x) = d.mean x := by
  have hT : Continuous fun u => rotatePoint d.o d.e u x :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotatePoint hd.frontier.unit x t).continuousAt
  have hcont : Continuous fun u => d.Ψ (rotatePoint d.o d.e u x) :=
    hd.primitive.smooth.continuousOn.comp_continuous hT fun u => hd.sub (hd.stable x hx u)
  have hne : (Icc (0 : ℝ) (2 * π)).Nonempty := nonempty_Icc.2 two_pi_pos.le
  obtain ⟨a, ha, hamin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨b, hb, hbmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hint := hcont.intervalIntegrable (μ := volume) 0 (2 * π)
  have hpi : 0 < 2 * π := two_pi_pos
  have hlo : d.Ψ (rotatePoint d.o d.e a x) ≤ d.mean x := by
    rw [mean_eq]
    have h := intervalIntegral.integral_mono_on hpi.le intervalIntegrable_const hint
      (fun u hu => isMinOn_iff.mp hamin u hu)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    calc d.Ψ (rotatePoint d.o d.e a x)
        = (2 * π)⁻¹ * ((2 * π) * d.Ψ (rotatePoint d.o d.e a x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hhi : d.mean x ≤ d.Ψ (rotatePoint d.o d.e b x) := by
    rw [mean_eq]
    have h := intervalIntegral.integral_mono_on hpi.le hint intervalIntegrable_const
      (fun u hu => isMaxOn_iff.mp hbmax u hu)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    calc _ ≤ (2 * π)⁻¹ * ((2 * π) * d.Ψ (rotatePoint d.o d.e b x)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = d.Ψ (rotatePoint d.o d.e b x) := by field_simp
  have hpc : IsPreconnected ((fun u => d.Ψ (rotatePoint d.o d.e u x)) '' Icc 0 (2 * π)) :=
    isPreconnected_Icc.image _ hcont.continuousOn
  obtain ⟨u, hu, hu'⟩ := hpc.Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) ⟨hlo, hhi⟩
  exact ⟨u, hu, hu'⟩

theorem profile_mean_smooth (d : FlatCollar) (hd : d.Valid) :
    ContDiffOn ℝ ∞ (fun y => d.A (d.mean y)) d.W :=
  hd.profile.comp (mean_smooth d hd) fun y hy => by
    obtain ⟨u, -, hu⟩ := mean_mem_orbit d hd hy
    exact ⟨_, hd.sub (hd.stable y hy u), hu⟩

/-- The reference field is smooth on the collar. -/
public theorem star_smooth (d : FlatCollar) (hd : d.Valid) : ContDiffOn ℝ ∞ d.star d.W := by
  have hR : ContDiff ℝ ∞ (rotationField d.o d.e) := contDiff_rotationField d.o d.e
  have hg : ContDiffOn ℝ ∞ (gradient d.mean) d.W := contDiffOn_gradient (mean_smooth d hd) hd.op
  have hA := profile_mean_smooth d hd
  have hN : ContDiffOn ℝ ∞ (fun y => (‖rotationField d.o d.e y‖ ^ 2)⁻¹) d.W :=
    (hR.norm_sq ℝ).contDiffOn.inv fun y hy =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd.off_axis y hy))
  have hX : ContDiffOn ℝ ∞ (fun y => cross (rotationField d.o d.e y) (gradient d.mean y) +
      d.A (d.mean y) • rotationField d.o d.e y) d.W :=
    (contDiffOn_cross hR.contDiffOn hg).add (hA.smul hR.contDiffOn)
  exact (hN.smul hX).congr fun y _ => rfl

/-- The field in terms of the generator, the flux and the profile. -/
theorem B_eq (d : FlatCollar) (hd : d.Valid) {x : E3} (hx : x ∈ d.V) :
    d.B x = (‖d.Z x‖ ^ 2)⁻¹ • (cross (d.Z x) (gradient d.Ψ x) + d.A (d.Ψ x) • d.Z x) := by
  have hZ : d.Z x ≠ 0 := hd.frontier.translation.action.nonzero x hx
  rw [hd.primitive.gradient_eq x hx, ← hd.pairing x hx, cross_cross_eq]
  simp only [angularPairing]
  rw [real_inner_self_eq_norm_sq, real_inner_comm (d.B x) (d.Z x), sub_add_cancel, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)), one_smul]

/-- The expression `|z|⁻²(z × g + a z)` is Lipschitz where `|z|` is bounded below. -/
theorem phi_lip {z z' g g' : E3} {a a' m M : ℝ} (hm : 0 < m) (hz : m ≤ ‖z‖) (hz' : m ≤ ‖z'‖)
    (hzM : ‖z‖ ≤ M) (hz'M : ‖z'‖ ≤ M) (hgM : ‖g‖ ≤ M) (_hg'M : ‖g'‖ ≤ M) (haM : |a| ≤ M)
    (ha'M : |a'| ≤ M) :
    ‖(‖z‖ ^ 2)⁻¹ • (cross z g + a • z) - (‖z'‖ ^ 2)⁻¹ • (cross z' g' + a' • z')‖ ≤
      (4 * M ^ 3 / m ^ 4 + 2 * M / m ^ 2) * (‖z - z'‖ + ‖g - g'‖ + |a - a'|) := by
  have hM0 : 0 ≤ M := (norm_nonneg z).trans hzM
  have hm2 : 0 < m ^ 2 := by positivity
  have hzpos : 0 < ‖z‖ := hm.trans_le hz
  have hz'pos : 0 < ‖z'‖ := hm.trans_le hz'
  have e : (‖z‖ ^ 2)⁻¹ - (‖z'‖ ^ 2)⁻¹ =
      (‖z‖ ^ 2)⁻¹ * (‖z'‖ ^ 2)⁻¹ * (‖z'‖ ^ 2 - ‖z‖ ^ 2) := by
    field_simp
  have hP : (‖z‖ ^ 2)⁻¹ ≤ 1 / m ^ 2 := by
    rw [one_div]; exact inv_anti₀ hm2 (pow_le_pow_left₀ hm.le hz 2)
  have hP' : (‖z'‖ ^ 2)⁻¹ ≤ 1 / m ^ 2 := by
    rw [one_div]; exact inv_anti₀ hm2 (pow_le_pow_left₀ hm.le hz' 2)
  have hP0 : 0 ≤ (‖z‖ ^ 2)⁻¹ := by positivity
  have hP'0 : 0 ≤ (‖z'‖ ^ 2)⁻¹ := by positivity
  set S := ‖z - z'‖ + ‖g - g'‖ + |a - a'| with hS
  have hS1 : ‖z - z'‖ ≤ S := by
    rw [hS]; linarith [norm_nonneg (g - g'), abs_nonneg (a - a')]
  have hX : ‖cross z g + a • z‖ ≤ 2 * M ^ 2 := by
    calc ‖cross z g + a • z‖ ≤ ‖cross z g‖ + ‖a • z‖ := norm_add_le _ _
      _ ≤ ‖z‖ * ‖g‖ + |a| * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_cross_le_s z g
      _ ≤ M * M + M * M := by gcongr
      _ = 2 * M ^ 2 := by ring
  have hXX : ‖(cross z g + a • z) - (cross z' g' + a' • z')‖ ≤ 2 * M * S := by
    have h : (cross z g + a • z) - (cross z' g' + a' • z') =
        cross (z - z') g + cross z' (g - g') + (a - a') • z + a' • (z - z') := by
      rw [cross_sub_left, cross_sub_right', sub_smul, smul_sub]; abel
    rw [h]
    have h1 : ‖cross (z - z') g‖ ≤ ‖z - z'‖ * M :=
      (norm_cross_le_s _ _).trans (mul_le_mul_of_nonneg_left hgM (norm_nonneg _))
    have h2 : ‖cross z' (g - g')‖ ≤ M * ‖g - g'‖ :=
      (norm_cross_le_s _ _).trans (mul_le_mul_of_nonneg_right hz'M (norm_nonneg _))
    have h3 : ‖(a - a') • z‖ ≤ |a - a'| * M := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hzM (abs_nonneg _)
    have h4 : ‖a' • (z - z')‖ ≤ M * ‖z - z'‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ha'M (norm_nonneg _)
    calc _ ≤ ‖cross (z - z') g + cross z' (g - g') + (a - a') • z‖ + ‖a' • (z - z')‖ :=
          norm_add_le _ _
      _ ≤ ‖cross (z - z') g + cross z' (g - g')‖ + ‖(a - a') • z‖ + ‖a' • (z - z')‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖cross (z - z') g‖ + ‖cross z' (g - g')‖ + ‖(a - a') • z‖ + ‖a' • (z - z')‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z - z'‖ * M + M * ‖g - g'‖ + |a - a'| * M + M * ‖z - z'‖ := by
          linarith
      _ ≤ 2 * M * S := by
          rw [hS]; nlinarith [norm_nonneg (z - z'), norm_nonneg (g - g'), abs_nonneg (a - a')]
  have hPP : |(‖z‖ ^ 2)⁻¹ - (‖z'‖ ^ 2)⁻¹| ≤ 2 * M / m ^ 4 * ‖z - z'‖ := by
    have hd' : |‖z'‖ - ‖z‖| ≤ ‖z - z'‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le z z'
    have h1 : |‖z'‖ ^ 2 - ‖z‖ ^ 2| ≤ 2 * M * ‖z - z'‖ := by
      have h' : ‖z'‖ ^ 2 - ‖z‖ ^ 2 = (‖z'‖ - ‖z‖) * (‖z'‖ + ‖z‖) := by ring
      rw [h', abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z'‖ + ‖z‖)]
      calc _ ≤ ‖z - z'‖ * (M + M) :=
            mul_le_mul hd' (by linarith) (by positivity) (norm_nonneg _)
        _ = _ := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg hP'0]
    calc _ ≤ 1 / m ^ 2 * (1 / m ^ 2) * (2 * M * ‖z - z'‖) := by gcongr
      _ = 2 * M / m ^ 4 * ‖z - z'‖ := by field_simp
  have hsplit : (‖z‖ ^ 2)⁻¹ • (cross z g + a • z) - (‖z'‖ ^ 2)⁻¹ • (cross z' g' + a' • z') =
      ((‖z‖ ^ 2)⁻¹ - (‖z'‖ ^ 2)⁻¹) • (cross z g + a • z) +
        (‖z'‖ ^ 2)⁻¹ • ((cross z g + a • z) - (cross z' g' + a' • z')) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  have hc : 0 ≤ 4 * M ^ 3 / m ^ 4 := by positivity
  calc _ ≤ ‖((‖z‖ ^ 2)⁻¹ - (‖z'‖ ^ 2)⁻¹) • (cross z g + a • z)‖ +
        ‖(‖z'‖ ^ 2)⁻¹ • ((cross z g + a • z) - (cross z' g' + a' • z'))‖ := norm_add_le _ _
    _ = |(‖z‖ ^ 2)⁻¹ - (‖z'‖ ^ 2)⁻¹| * ‖cross z g + a • z‖ +
        (‖z'‖ ^ 2)⁻¹ * ‖(cross z g + a • z) - (cross z' g' + a' • z')‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP'0]
    _ ≤ (2 * M / m ^ 4 * ‖z - z'‖) * (2 * M ^ 2) + 1 / m ^ 2 * (2 * M * S) := by
        gcongr
    _ = 4 * M ^ 3 / m ^ 4 * ‖z - z'‖ + 2 * M / m ^ 2 * S := by ring
    _ ≤ 4 * M ^ 3 / m ^ 4 * S + 2 * M / m ^ 2 * S := by gcongr
    _ = _ := by ring

/-! ### The gradient of `Ψ - ψ` on the slab -/

theorem grad_diff_bound (d : FlatCollar) (hd : d.Valid) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, ∀ x ∈ d.slab τ,
      ‖gradient d.Ψ x - gradient d.mean x‖ ≤ C * d.F τ ^ (1 - γ) := by
  have hε := hd.width
  have hb := mean_bound_of_valid d hd
  obtain ⟨C, hC, η, hη, H⟩ := hb.2 1 γ hγ0 hγ1 (by linarith)
  obtain ⟨K, hK⟩ := periodic_bound hd.width hd.length
    (fun y hy => chartInv_smooth d hd (d.mem_box_of_abs_lt hy))
    (fun y hy => by
      rw [fderiv_chart_periodic d _ (fun z hz => chart_add_L d hd (d.mem_box_of_abs_lt hz)) hy])
    (fun y hy => by
      rw [fderiv_chart_periodic d _ (fun z hz => chart_add_two_pi d hd (d.mem_box_of_abs_lt hz))
        hy]) 0
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C * K', by positivity, min η (d.ε / 2),
    ⟨lt_min hη.1 (by linarith), (min_le_left _ _).trans hη.2⟩, fun τ hτ x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  have hτη : τ ∈ Ioc 0 η := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hp2 : p ∈ strip (d.ε / 2) := strip_mono' (hτ.2.trans (min_le_right _ _)) hp
  have hpb : p ∈ d.box := d.mem_box_of_strip hd (by linarith) hp2
  have hinv : ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p)‖ ≤ K' := by
    have := hK p hp2
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hF := Real.rpow_nonneg (F_nonneg_of_valid d hd τ ⟨hτ.1, hτη.2.trans hη.2⟩) (1 - γ)
  have hχW : d.χ p ∈ d.W := (hd.chart p hpb).2.2.1
  have hΨd : DifferentiableAt ℝ d.Ψ (d.χ p) :=
    (hd.primitive.smooth.contDiffAt (hd.frontier.band.label.isOpen.mem_nhds (hd.sub hχW))
      ).differentiableAt (by simp)
  have hmd : DifferentiableAt ℝ d.mean (d.χ p) :=
    ((mean_smooth d hd).contDiffAt (hd.op.mem_nhds hχW)).differentiableAt (by simp)
  set f : E3 → ℝ := fun y => d.Ψ y - d.mean y with hfdef
  have hfd : DifferentiableAt ℝ f (d.χ p) := hΨd.sub hmd
  have hχd : DifferentiableAt ℝ d.χ p := (hd.chart p hpb).1.differentiableAt (by simp)
  set g : ℝ × ℝ × ℝ → ℝ := fun z => f (d.χ z) with hgdef
  have hgd : DifferentiableAt ℝ g p := hfd.comp p hχd
  have hfs : fderiv ℝ f (d.χ p) = fderiv ℝ d.Ψ (d.χ p) - fderiv ℝ d.mean (d.χ p) :=
    fderiv_sub hΨd hmd
  have hgrad : gradient d.Ψ (d.χ p) - gradient d.mean (d.χ p) = gradient f (d.χ p) := by
    simp only [gradient]
    rw [← map_sub, hfs]
  have hnorm : ‖gradient f (d.χ p)‖ = ‖fderiv ℝ f (d.χ p)‖ := by simp [gradient]
  rw [hgrad, hnorm]
  -- the chart derivative is small
  have hsmall : ‖fderiv ℝ g p‖ ≤ C * d.F τ ^ (1 - γ) := by
    have h1 := H τ hτη _ rfl p hp 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    have hfun : (fun y => (((d.Ψ - d.mean) (d.χ y) : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := by
      funext z; simp [hgdef, hfdef]
    rw [hfun, (Complex.ofRealCLM.hasFDerivAt.comp p hgd.hasFDerivAt).fderiv] at h1
    refine le_trans ?_ h1
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    have := (Complex.ofRealCLM.comp (fderiv ℝ g p)).le_opNorm w
    simpa using this
  -- physical from chart
  obtain ⟨e, he⟩ := chart_equiv d hd hpb
  have hcomp : fderiv ℝ g p = (fderiv ℝ f (d.χ p)).comp (fderiv ℝ d.χ p) := fderiv_comp p hfd hχd
  have hphys : ∀ w, fderiv ℝ f (d.χ p) w =
      fderiv ℝ g p (ContinuousLinearMap.inverse (fderiv ℝ d.χ p) w) := by
    intro w
    rw [hcomp, ← he, ContinuousLinearMap.inverse_equiv]
    simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [hphys w]
  calc _ ≤ ‖fderiv ℝ g p‖ * ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p) w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * d.F τ ^ (1 - γ)) * (K' * ‖w‖) :=
        mul_le_mul hsmall ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = C * K' * d.F τ ^ (1 - γ) * ‖w‖ := by ring

/-! ### The reference field -/

/-- `B - B_* ∈ 𝔏`. -/
public theorem star_bound_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.VectorBound 1 (d.B - d.star) := by
  intro i
  have hε := hd.width
  have hV : IsOpen d.V := hd.frontier.band.label.isOpen
  have act := hd.frontier.translation.action
  have hBsm : ContDiffOn ℝ ∞ d.B d.V := hd.frontier.band.equilibrium.field_smooth
  have hBs : ContDiffOn ℝ ∞ (fun x => (((d.B - d.star) x i : ℝ) : ℂ)) d.W :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        ((hBsm.mono hd.sub).sub (star_smooth d hd)))
  show d.Bound 1 {fun y => (((d.B - d.star) (d.χ y) i : ℝ) : ℂ)}
  refine bound_one_of_order d hd
    (fun y hy => contDiffAt_comp_chart d hd hd.op subset_rfl hBs
      (d.mem_box_of_strip hd (by linarith) hy))
    (chart_bound d hd hd.op subset_rfl hBs) ?_
  intro γ hγ
  -- the compact core
  set Q : Set (ℝ × ℝ × ℝ) := Icc 0 (d.ε / 2) ×ˢ (Icc 0 d.L ×ˢ Icc 0 (2 * π)) with hQ
  set Kc : Set E3 := d.χ '' Q with hKcdef
  have hQbox : ∀ y ∈ Q, y ∈ d.box := fun y hy =>
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, trivial⟩
  have hχc : ContinuousOn d.χ Q := fun y hy =>
    ((hd.chart y (hQbox y hy)).1.continuousAt).continuousWithinAt
  have hKc : IsCompact Kc :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn hχc
  have hKW : Kc ⊆ d.W := by
    rintro _ ⟨y, hy, rfl⟩; exact (hd.chart y (hQbox y hy)).2.2.1
  have hKV : Kc ⊆ d.V := hKW.trans hd.sub
  have hQne : Q.Nonempty := ⟨(0, 0, 0), ⟨(show (0 : ℝ) ≤ 0 from le_rfl),
    (show (0 : ℝ) ≤ d.ε / 2 by linarith)⟩, ⟨(show (0 : ℝ) ≤ 0 from le_rfl), hd.length.le⟩,
    ⟨(show (0 : ℝ) ≤ 0 from le_rfl), two_pi_pos.le⟩⟩
  have hKne : Kc.Nonempty := hQne.image _
  -- `A` is Lipschitz on the interval `Ψ(Kc)`
  have hΨc : ContinuousOn d.Ψ d.V := hd.primitive.smooth.continuousOn
  set J : Set ℝ := d.Ψ '' Kc with hJ
  have hJc : IsCompact J := hKc.image_of_continuousOn (hΨc.mono hKV)
  have hJconv : Convex ℝ J := by
    have hpc : IsPreconnected J :=
      ((isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)).image _ hχc).image
        _ (hΨc.mono hKV)
    exact hpc.ordConnected.convex
  obtain ⟨KA, hKA⟩ := (hd.profile.mono (image_mono hKV)).exists_lipschitzOnWith (by simp) hJconv hJc
  -- bounds on the core
  have hRc : Continuous (rotationField d.o d.e) := (contDiff_rotationField d.o d.e).continuous
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne (hRc.norm.continuousOn)
  set m₀ := ‖rotationField d.o d.e x₀‖ with hm₀
  have hm₀pos : 0 < m₀ := norm_pos_iff.mpr (hd.off_axis x₀ (hKW hx₀))
  obtain ⟨MR, hMR⟩ := hKc.exists_bound_of_continuousOn hRc.continuousOn
  obtain ⟨MG, hMG⟩ := hKc.exists_bound_of_continuousOn
    ((contDiffOn_gradient hd.primitive.smooth hV).continuousOn.mono hKV)
  obtain ⟨Mg, hMg⟩ := hKc.exists_bound_of_continuousOn
    ((contDiffOn_gradient (mean_smooth d hd) hd.op).continuousOn.mono hKW)
  have hAΨ : ContinuousOn (fun x => d.A (d.Ψ x)) d.V :=
    hd.profile.continuousOn.comp hΨc (mapsTo_image _ _)
  obtain ⟨Ma, hMa⟩ := hKc.exists_bound_of_continuousOn (hAΨ.mono hKV)
  obtain ⟨Mb, hMb⟩ := hKc.exists_bound_of_continuousOn
    ((profile_mean_smooth d hd).continuousOn.mono hKW)
  set M := |MR| + 1 + |MG| + |Mg| + |Ma| + |Mb| with hM
  set m := m₀ / 2 with hm
  have hmpos : 0 < m := by positivity
  -- the small quantities
  obtain ⟨Cg, hCg, ηg, hηg, Hg⟩ := grad_diff_bound d hd hγ.1 hγ.2
  obtain ⟨C0, hC0, η0, hη0, H0⟩ := (mean_bound_of_valid d hd).2 0 γ hγ.1 hγ.2 hγ.2
  obtain ⟨Cf, hCf, hFf⟩ := departure_flat_of_valid d hd 1
  set c := min 1 m with hc
  have hc0 : 0 < c := lt_min one_pos hmpos
  set η := min (min ηg η0) (min (d.ε / 2) (c / Cf)) with hη
  have hηpos : 0 < η := lt_min (lt_min hηg.1 hη0.1) (lt_min (by linarith) (by positivity))
  set K₀ := 4 * M ^ 3 / m ^ 4 + 2 * M / m ^ 2 with hK₀
  refine ⟨K₀ * (1 + Cg + KA * C0), η, hηpos, fun τ hτ y hy => ?_⟩
  have hτg : τ ∈ Ioc 0 ηg := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hτ0 : τ ∈ Ioc 0 η0 := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hτ2 : τ ≤ d.ε / 2 := hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτε : τ ∈ Ioc 0 d.ε := ⟨hτ.1, by linarith⟩
  have hF0 : 0 ≤ d.F τ := F_nonneg_of_valid d hd τ hτε
  have hFc : d.F τ ≤ c := by
    have h1 := hFf τ hτε
    rw [pow_one] at h1
    have h2 : τ ≤ c / Cf := hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc d.F τ ≤ Cf * τ := h1
      _ ≤ Cf * (c / Cf) := mul_le_mul_of_nonneg_left h2 hCf.le
      _ = c := by field_simp
  have hF1 : d.F τ ≤ 1 := hFc.trans (min_le_left _ _)
  have hFm : d.F τ ≤ m := hFc.trans (min_le_right _ _)
  have hFr : 0 ≤ d.F τ ^ (1 - γ) := Real.rpow_nonneg hF0 _
  have hFF : d.F τ ≤ d.F τ ^ (1 - γ) := by
    have := Real.rpow_le_rpow_of_exponent_ge_of_imp hF0 hF1 (by linarith [hγ.1] :
      (1 : ℝ) - γ ≤ 1) (fun _ h => absurd h one_ne_zero)
    rwa [Real.rpow_one] at this
  -- the point and its orbit
  set x := d.χ y with hx
  have hxs : x ∈ d.slab τ := ⟨y, hy, rfl⟩
  have hxK : x ∈ Kc := slab_subset_core d hd hτ2 hxs
  have hxW : x ∈ d.W := hKW hxK
  have hxV : x ∈ d.V := hd.sub hxW
  have hT : ∀ u, rotatePoint d.o d.e u x ∈ d.slab τ := by
    intro u
    rw [hx, chart_rotate d hd ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩ u]
    exact ⟨y + (0, 0, u), ⟨by simpa using hy.1, trivial⟩, rfl⟩
  have hv : ‖d.departure x‖ ≤ d.F τ := (hd.maximum τ hτε).2 ⟨_, hxs, rfl⟩
  -- the bounds at `x`
  have hRx : m₀ ≤ ‖rotationField d.o d.e x‖ := isMinOn_iff.mp hmin x hxK
  have hRM : ‖rotationField d.o d.e x‖ ≤ M := by
    have := hMR x hxK
    rw [hM]; linarith [le_abs_self MR, abs_nonneg MG, abs_nonneg Mg, abs_nonneg Ma, abs_nonneg Mb]
  have hZR : d.Z x = rotationField d.o d.e x + d.departure x := by
    simp [departure]
  have hZm : m ≤ ‖d.Z x‖ := by
    rw [hZR]
    have := norm_sub_norm_le (rotationField d.o d.e x) (-d.departure x)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hZM : ‖d.Z x‖ ≤ M := by
    rw [hZR]
    have h1 := norm_add_le (rotationField d.o d.e x) (d.departure x)
    have := hMR x hxK
    rw [hM]
    linarith [le_abs_self MR, abs_nonneg MG, abs_nonneg Mg, abs_nonneg Ma, abs_nonneg Mb]
  have hGM : ‖gradient d.Ψ x‖ ≤ M := by
    have := hMG x hxK
    rw [hM]; linarith [le_abs_self MG, abs_nonneg MR, abs_nonneg Mg, abs_nonneg Ma, abs_nonneg Mb]
  have hgM : ‖gradient d.mean x‖ ≤ M := by
    have := hMg x hxK
    rw [hM]; linarith [le_abs_self Mg, abs_nonneg MR, abs_nonneg MG, abs_nonneg Ma, abs_nonneg Mb]
  have haM : |d.A (d.Ψ x)| ≤ M := by
    have := hMa x hxK
    rw [Real.norm_eq_abs] at this
    rw [hM]; linarith [le_abs_self Ma, abs_nonneg MR, abs_nonneg MG, abs_nonneg Mg, abs_nonneg Mb]
  have hbM : |d.A (d.mean x)| ≤ M := by
    have := hMb x hxK
    rw [Real.norm_eq_abs] at this
    rw [hM]; linarith [le_abs_self Mb, abs_nonneg MR, abs_nonneg MG, abs_nonneg Mg, abs_nonneg Ma]
  -- the three differences
  have hd1 : ‖d.Z x - rotationField d.o d.e x‖ ≤ d.F τ ^ (1 - γ) := hv.trans hFF
  have hd2 : ‖gradient d.Ψ x - gradient d.mean x‖ ≤ Cg * d.F τ ^ (1 - γ) := Hg τ hτg x hxs
  have hd3 : |d.A (d.Ψ x) - d.A (d.mean x)| ≤ KA * C0 * d.F τ ^ (1 - γ) := by
    have hΨJ : d.Ψ x ∈ J := ⟨x, hxK, rfl⟩
    obtain ⟨u, -, hu⟩ := mean_mem_orbit d hd hxW
    have hmJ : d.mean x ∈ J := ⟨_, slab_subset_core d hd hτ2 (hT u), hu⟩
    have h1 := hKA.dist_le_mul _ hΨJ _ hmJ
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 := H0 τ hτ0 _ rfl y hy 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h2
    have h3 : ‖(((d.Ψ - d.mean) (d.χ y) : ℝ) : ℂ)‖ = |d.Ψ x - d.mean x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]; rfl
    rw [h3] at h2
    calc _ ≤ KA * |d.Ψ x - d.mean x| := h1
      _ ≤ KA * (C0 * d.F τ ^ (1 - γ)) := mul_le_mul_of_nonneg_left h2 KA.2
      _ = KA * C0 * d.F τ ^ (1 - γ) := by ring
  -- assemble
  have hstar : d.star x = (‖rotationField d.o d.e x‖ ^ 2)⁻¹ •
      (cross (rotationField d.o d.e x) (gradient d.mean x) +
        d.A (d.mean x) • rotationField d.o d.e x) := rfl
  have hmain : ‖d.B x - d.star x‖ ≤ K₀ * (1 + Cg + KA * C0) * d.F τ ^ (1 - γ) := by
    rw [B_eq d hd hxV, hstar]
    have hRm : m ≤ ‖rotationField d.o d.e x‖ := by rw [hm]; linarith
    refine (phi_lip hmpos hZm hRm hZM hRM hGM hgM haM hbM).trans ?_
    have hK₀ : 0 ≤ K₀ := by
      have : 0 ≤ M := (norm_nonneg _).trans hRM
      positivity
    calc K₀ * (‖d.Z x - rotationField d.o d.e x‖ + ‖gradient d.Ψ x - gradient d.mean x‖ +
          |d.A (d.Ψ x) - d.A (d.mean x)|)
        ≤ K₀ * (d.F τ ^ (1 - γ) + Cg * d.F τ ^ (1 - γ) + KA * C0 * d.F τ ^ (1 - γ)) := by
          gcongr
      _ = K₀ * (1 + Cg + KA * C0) * d.F τ ^ (1 - γ) := by ring
  calc ‖(((d.B - d.star) (d.χ y) i : ℝ) : ℂ)‖ = |(d.B x - d.star x) i| := by
        rw [Complex.norm_real, Real.norm_eq_abs]; rfl
    _ ≤ ‖d.B x - d.star x‖ := by
        have := PiLp.norm_apply_le (d.B x - d.star x) i
        rwa [Real.norm_eq_abs] at this
    _ ≤ _ := hmain

end QS.FlatCollar
