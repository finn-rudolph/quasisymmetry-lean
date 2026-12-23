module

public import QS.Statements.IsodynamicJoinGeometry
import QS.Proofs.FamilyTranslation
import QS.Proofs.TranslationDefect
import QS.Proofs.PropagateFlat
import QS.Proofs.IsodynamicJoinGeometryCubic
import QS.Proofs.IsodynamicJoinGeometryLeaf
import QS.Proofs.IsodynamicJoinGeometryLocal
import QS.Proofs.IsodynamicJoinGeometryPlanar
import QS.Proofs.ZeroMomentBracketCross
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Proof of `QS.IsodynamicJoinGeometry`.

* On the join, `FamilyTranslation.proof` gives `B·Z = A(t₀)` and `B × Z = w(t₀) ∇s`. The match
  below gives `Z = R` to first order (`PropagateFlat`). By `TranslationDefect.proof`,
  `[Z, B] = σB` with `σ = 0` on the join since `F` is constant there.
* Differentiating in the label along the joint family gives `∇p = λ_p ∇s`, `∇F = λ_F ∇s` on the
  join with constant coefficients. Set `P = (λ_p + λ_F/2)/w`.
* The squared radius `x` varies. At the top of the leaf `⟨r⊥, ∇s⟩ = 0`, while constant `x` would
  force `r⊥ ∥ ∇s`. If `P = 0`, then `g = ⟨y - o, B⟩` has `Bg = F₀` at its maximum on the leaf.
  The first integral `⟨B, e⟩ - P x / 2` has zero derivative along `B` and `R`, which span the
  tangent plane.
* If `A = 0`, then `z + ν⟨G, e⟩ + μ⟨G, e⟩/x` has nonzero derivative along `B` on the leaf,
  impossible at its maximum (`pairing_ne_zero_of`).
* `IsodynamicJoinGeometryCubic` gives the roots and signs of the cubic. Use
  `turn_second_derivative` at each turn.
* The Boozer rows give `B = DX(u)β̂` and `R = DX(u)γ` with constant `β̂, γ`. Thus the meridian is
  the range of `t ↦ (x, z)(X(tβ̂))`, along which `x' = 2q`, `q' = c'(x)`, `z' = -U`
  (`meridian_two_graphs`).
* The one-variable step `planar_two_graphs` in `IsodynamicJoinGeometryPlanar` uses the existence
  of later turns, reflection at a turn by ODE uniqueness and closure from bounded height. -/

namespace QS.IsodynamicJoin

open Set Filter Topology
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
  {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}

/-! ### Open steps -/

/-! ### Inputs from the setting -/

theorem fderiv_chart_eq_zero {X₀ : ℝ × ℝ → E3} {f : E3 → ℝ} {u : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X₀ u) (hf : DifferentiableAt ℝ f (X₀ u))
    (hc : ∀ u', f (X₀ u') = f (X₀ u)) (v : ℝ × ℝ) : fderiv ℝ f (X₀ u) (fderiv ℝ X₀ u v) = 0 := by
  have h1 : fderiv ℝ (f ∘ X₀) u = (fderiv ℝ f (X₀ u)).comp (fderiv ℝ X₀ u) := fderiv_comp u hf hX
  have h2 : f ∘ X₀ = fun _ => f (X₀ u) := funext hc
  rw [h2, fderiv_const_apply] at h1
  have := congrArg (fun L => L v) h1
  simpa using this.symm

/-- `Z = R` and `DZ = DR` on the join, from the match on the leaves below. -/
public theorem rot_eq_on_join (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) :
    ∀ y ∈ leaf V s t₀, Z y = rotationField o e y ∧
      fderiv ℝ Z y = fderiv ℝ (rotationField o e) y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.band.label.interval_open t₀ h.mem
  have hmatch : MatchesRotationOn V s (Ioo (t₀ - ε) t₀) Z o e := by
    intro t ht
    refine hm t ⟨hball ?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hall := matchesRotationToAllOrders_of_below h.band.label.isOpen h.band.label.smooth
    h.band.label.regular h.translation.action.generator_smooth (by linarith : t₀ - ε < t₀) hmatch
  intro y hy
  have hZd : DifferentiableAt ℝ Z y :=
    diffAt_of_smooth h.band.label.isOpen h.translation.action.generator_smooth hy.1
  have hRd : DifferentiableAt ℝ (rotationField o e) y := (hasFDerivAt_rot o e y).differentiableAt
  constructor
  · have h0 := congrArg (fun L => L (fun _ => (0 : E3))) (hall y hy 0)
    simp only [iteratedFDeriv_zero_apply, Pi.sub_apply] at h0
    exact sub_eq_zero.1 (by simpa using h0)
  · ext1 ξ
    have h1 := congrArg (fun L => L (fun _ => ξ)) (hall y hy 1)
    simp only [iteratedFDeriv_one_apply] at h1
    rw [fderiv_sub hZd hRd] at h1
    simpa [sub_eq_zero] using h1

/-- The strength is constant on the join (order zero of the flux jet). -/
theorem strength_const (hj : HasFluxStrengthJet B X t₀ 1) (u u' : ℝ × ℝ) :
    strengthSq B (X t₀ u) = strengthSq B (X t₀ u') := by
  have := hj 0 (Nat.zero_le 1) u u'
  simpa [iteratedDeriv_zero] using this

/-- `[Z, B] = 0` on the join: `TranslationDefect` with `σ = Z log F = 0` there. -/
public theorem bracket_on_join (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hj : HasFluxStrengthJet B X t₀ 1) :
    ∀ y ∈ leaf V s t₀, fderiv ℝ B y (Z y) = fderiv ℝ Z y (B y) := by
  intro y hy
  have hTD := ((TranslationDefect.proof V B p s I h.band X M N Φ Z h.translation).1 y hy.1).1
  have hX := h.translation.family.chart t₀ h.mem
  obtain ⟨u, rfl⟩ := chart_surj hX hy
  have hXd : DifferentiableAt ℝ (X t₀) u := hX.contDiff.differentiable (by simp) u
  have hV := h.band.label.isOpen
  have hBd : DifferentiableAt ℝ B (X t₀ u) := diffAt_of_smooth hV h.band.equilibrium.field_smooth hy.1
  have hFd : DifferentiableAt ℝ (strengthSq B) (X t₀ u) := by
    have : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
    rw [this]; exact (hBd.hasFDerivAt.norm_sq).differentiableAt
  have hFne : strengthSq B (X t₀ u) ≠ 0 := by
    have := h.band.equilibrium.nonzero _ hy.1
    simp only [strengthSq]; positivity
  have hlogd : DifferentiableAt ℝ (fun y => Real.log (strengthSq B y)) (X t₀ u) := hFd.log hFne
  have hZ := ((h.translation.orbit t₀ h.mem) u).1
  have hσ : translationSigma B Z (X t₀ u) = 0 := by
    rw [translationSigma, hZ]
    exact fderiv_chart_eq_zero hXd hlogd (fun u' => by rw [strength_const hj u' u]) _
  rw [hσ, zero_smul, VectorField.lieBracket, sub_eq_zero] at hTD
  exact hTD

/-- At an extremum of `x` on the leaf, `∇s ⊥ e` (a turn). -/
theorem turn_of_extr (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V) (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    {X₀ : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t₀) B s X₀) (he : ‖e‖ = 1) {y : E3}
    (hy : y ∈ leaf V s t₀) (hR : rotationField o e y ≠ 0)
    (hext : (∀ y' ∈ leaf V s t₀, ‖rotationField o e y'‖ ^ 2 ≤ ‖rotationField o e y‖ ^ 2) ∨
      (∀ y' ∈ leaf V s t₀, ‖rotationField o e y‖ ^ 2 ≤ ‖rotationField o e y'‖ ^ 2)) :
    inner ℝ (gradient s y) e = 0 := by
  have hperp : ∀ ξ, inner ℝ (gradient s y) ξ = 0 → inner ℝ (rperp o e y) ξ = 0 := by
    intro ξ hξ
    have := lagrange hV hs hreg hX hy (differentiableAt_x o e y) hext hξ
    rw [fderiv_x_apply he] at this
    linarith
  have h1 := eq_smul_of_perp (hreg y hy.1) hperp
  have h2 := inner_rperp_axis (o := o) he y
  rw [h1, inner_smul_left] at h2
  have hc : inner ℝ (rperp o e y) (gradient s y) / ‖gradient s y‖ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h1
    have h3 := inner_rperp_self (o := o) he y
    rw [h1, inner_zero_left] at h3
    exact hR (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3.symm))
  simp only [conj_trivial] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

/-! ### The first integral -/

/-- `⟨e, B⟩ - (P/2)|R|²` is constant on the join: its derivative vanishes along `B` (force
balance) and along `R` (`[Z, B] = 0`, `DZ = DR`), and these span `∇s^⊥` since `B × R = w∇s ≠ 0`. -/
theorem first_integral (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0) {X₀ : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t₀) B s X₀)
    (he : ‖e‖ = 1) (hB : ContDiffOn ℝ ∞ B V) (hp : ContDiffOn ℝ ∞ p V)
    (hbal : ∀ x ∈ V, cross (curl B x) (B x) = gradient p x) (P w : ℝ) (hw : w ≠ 0)
    (hZR : ∀ y ∈ leaf V s t₀, Z y = rotationField o e y ∧
      fderiv ℝ Z y = fderiv ℝ (rotationField o e) y)
    (hbr : ∀ y ∈ leaf V s t₀, fderiv ℝ B y (Z y) = fderiv ℝ Z y (B y))
    (hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y)
    (hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y)) :
    ∀ y ∈ leaf V s t₀, ∀ y' ∈ leaf V s t₀,
      inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2 =
        inner ℝ e (B y') - P / 2 * ‖rotationField o e y'‖ ^ 2 := by
  -- the derivative
  have hf : ∀ y ∈ V, HasFDerivAt (fun y => inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2)
      ((innerSL ℝ e).comp (fderiv ℝ B y) -
        (P / 2) • (2 • (innerSL ℝ (rotationField o e y)).comp (crossLeftCLM e))) y := by
    intro y hy
    have h1 := (innerSL ℝ e).hasFDerivAt.comp y (diffAt_of_smooth hV hB hy).hasFDerivAt
    have h2 := (hasFDerivAt_x o e y).const_mul (P / 2)
    exact h1.sub h2
  have hD : ∀ y ∈ V, ∀ ξ, fderiv ℝ (fun y => inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2)
      y ξ = inner ℝ e (fderiv ℝ B y ξ) - P * inner ℝ (rperp o e y) ξ := by
    intro y hy ξ
    have hx' : (2 • (innerSL ℝ (rotationField o e y)).comp (crossLeftCLM e)) ξ =
        2 * inner ℝ (rperp o e y) ξ := by
      rw [← (hasFDerivAt_x o e y).fderiv]; exact fderiv_x_apply he y ξ
    rw [(hf y hy).fderiv, sub_apply, smul_apply, hx']
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  -- tangent directions
  have htan : ∀ y ∈ leaf V s t₀, ∀ ξ, inner ℝ (gradient s y) ξ = 0 →
      fderiv ℝ (fun y => inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2) y ξ = 0 := by
    intro y hy ξ hξ
    set D := fderiv ℝ (fun y => inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2) y with hDdef
    have hRy : rotationField o e y = cross e (y - o) := rfl
    have hBdB : D (B y) = 0 := by
      rw [hD y hy.1]
      have h1 : inner ℝ e (fderiv ℝ B y (B y)) =
          P * inner ℝ (cross (B y) (rotationField o e y)) e := by
        rw [real_inner_comm, accel_eq hV hB hp hbal hy.1, fderiv_eq_inner_gradient, hH y hy,
          (hZR y hy).1, inner_smul_left]
        simp
      rw [h1, hRy, inner_cross_rot_axis he, inner_rperp_eq, real_inner_comm (B y) (y - o),
        real_inner_comm (B y) e]
      ring
    have hBdR : D (rotationField o e y) = 0 := by
      rw [hD y hy.1, ← (hZR y hy).1, hbr y hy, (hZR y hy).2, fderiv_rot_apply, (hZR y hy).1,
        inner_rperp_rot, real_inner_comm]
      simp [inner_cross_self_left]
    have hN : cross (B y) (rotationField o e y) = w • gradient s y := by
      rw [← (hZR y hy).1]; exact hG y hy
    have hNξ : inner ℝ ξ (cross (B y) (rotationField o e y)) = 0 := by
      rw [hN, inner_smul_right, real_inner_comm, hξ, mul_zero]
    have hNne : ‖cross (B y) (rotationField o e y)‖ ^ 2 ≠ 0 := by
      rw [hN, norm_smul, mul_pow]
      exact mul_ne_zero (by positivity) (by have := hreg y hy.1; positivity)
    have hspan := span_identity (B y) (rotationField o e y) ξ
    rw [hNξ, zero_smul, add_zero] at hspan
    have := congrArg D hspan
    rw [map_smul, map_add, map_smul, map_smul, hBdB, hBdR, smul_zero, smul_zero, add_zero,
      smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hNne
  -- constancy through the chart
  have hXd : ∀ u, DifferentiableAt ℝ X₀ u := fun u => hX.contDiff.differentiable (by simp) u
  have hdiff : Differentiable ℝ
      ((fun y => inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2) ∘ X₀) := fun u =>
    (hf _ (chart_mem hX u).1).differentiableAt.comp u (hXd u)
  have hzero : ∀ u, fderiv ℝ
      ((fun y => inner ℝ e (B y) - P / 2 * ‖rotationField o e y‖ ^ 2) ∘ X₀) u = 0 := by
    intro u
    rw [fderiv_comp u (hf _ (chart_mem hX u).1).differentiableAt (hXd u)]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    apply htan _ (chart_mem hX u)
    rw [← fderiv_eq_inner_gradient]
    exact fderiv_chart_eq_zero (hXd u) (diffAt_of_smooth hV hs (chart_mem hX u).1)
      (fun u' => by rw [(chart_mem hX u').2, (chart_mem hX u).2]) v
  intro y hy y' hy'
  obtain ⟨u, rfl⟩ := chart_surj hX hy
  obtain ⟨u', rfl⟩ := chart_surj hX hy'
  exact is_const_of_fderiv_eq_zero hdiff hzero u u'

/-! ### The turns -/

/-- `⟨r⊥, R × G⟩ = |R|² ⟨G, e⟩` for a unit axis. -/
theorem inner_rperp_cross {o e : E3} (he : ‖e‖ = 1) (y G : E3) :
    inner ℝ (rperp o e y) (cross (rotationField o e y) G) =
      ‖rotationField o e y‖ ^ 2 * inner ℝ G e := by
  have he' := norm_sq_one he
  simp only [rperp, rotationField]
  generalize y - o = r
  simp only [inner_eq_sum3, norm_sq_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination
    (-((G 0 * e 0 + G 1 * e 1 + G 2 * e 2) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
      (G 0 * r 0 + G 1 * r 1 + G 2 * r 2) * (r 0 * e 0 + r 1 * e 1 + r 2 * e 2))) * he'

/-- At a turn, `T²ρ = ρ c'(x) / (x F₀ - A²)`. On a neighbourhood of the leaf point,
`Tρ = ⟨G, e⟩ / |G|`; at a turn only `⟨DG(T), e⟩ / |G|` survives, and `T = (ρ|G|)⁻¹(ρ²B - A R)`,
`⟨DG(B), e⟩ = P ρ² U + F₀ - U²`, `⟨DG(R), e⟩ = 0` with `U = K - P x / 2 = -⟨B, e⟩`. -/
theorem turn_second_derivative (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) (hj : HasFluxStrengthJet B X t₀ 1)
    (P A F₀ K : ℝ)
    (hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y))
    (hA : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A)
    (hF : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀)
    (hK : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2))
    (hGne : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) ≠ 0) :
    let R := rotationField o e
    let ρ := fun y => ‖R y‖
    let x := fun y => ρ y ^ 2
    let G := fun y => cross (B y) (Z y)
    let T := fun y => cross ((ρ y)⁻¹ • R y) (‖G y‖⁻¹ • G y)
    let Tρ := fun y => fderiv ℝ ρ y (T y)
    let c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2
    ∀ y ∈ leaf V s t₀, inner ℝ (G y) e = 0 →
      fderiv ℝ Tρ y (T y) = ρ y * deriv c (x y) / (x y * F₀ - A ^ 2) := by
  intro R ρ x G T Tρ c y hy hGz
  have hV : IsOpen V := h.band.label.isOpen
  have he : ‖e‖ = 1 := h.unit
  have hB : ContDiffOn ℝ ∞ B V := h.band.equilibrium.field_smooth
  have hp : ContDiffOn ℝ ∞ p V := h.band.equilibrium.pressure_smooth
  obtain ⟨hZy, hDZ⟩ := rot_eq_on_join h hm y hy
  have hbr := bracket_on_join h hj y hy
  have hRy : rotationField o e y ≠ 0 := hZy ▸ h.translation.action.nonzero y hy.1
  have hρy : 0 < ‖rotationField o e y‖ := norm_pos_iff.2 hRy
  have hBd : DifferentiableAt ℝ B y := diffAt_of_smooth hV hB hy.1
  have hZd : DifferentiableAt ℝ Z y :=
    diffAt_of_smooth hV h.translation.action.generator_smooth hy.1
  have hGd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) y :=
    ZeroMoment.differentiableAt_cross hBd hZd
  have hGy := hGne y hy
  -- Tρ = ⟨G, e⟩ / |G| near y
  have hev : ∀ᶠ y' in 𝓝 y, rotationField o e y' ≠ 0 :=
    (contDiff_rotationField o e).continuous.continuousAt.eventually_ne hRy
  have hTρ : Tρ =ᶠ[𝓝 y] fun y' => ‖cross (B y') (Z y')‖⁻¹ * inner ℝ (cross (B y') (Z y')) e := by
    filter_upwards [hev] with y' hy'
    show fderiv ℝ (fun y => ‖rotationField o e y‖) y'
        (cross ((‖rotationField o e y'‖)⁻¹ • rotationField o e y')
          (‖cross (B y') (Z y')‖⁻¹ • cross (B y') (Z y'))) = _
    rw [fderiv_rho_apply he hy', cross_smul_left, cross_smul_right, inner_smul_right,
      inner_smul_right, inner_rperp_cross he]
    have : 0 < ‖rotationField o e y'‖ := norm_pos_iff.2 hy'
    field_simp
  rw [hTρ.fderiv_eq]
  have hnd : DifferentiableAt ℝ (fun y' => ‖cross (B y') (Z y')‖⁻¹) y :=
    (hGd.norm ℝ hGy).inv (norm_ne_zero_iff.2 hGy)
  have hgd : DifferentiableAt ℝ (fun y' => inner ℝ (cross (B y') (Z y')) e) y :=
    hGd.inner ℝ (differentiableAt_const e)
  rw [fderiv_fun_mul hnd hgd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [show inner ℝ (cross (B y) (Z y)) e = 0 from hGz, zero_mul, add_zero,
    fderiv_inner_apply ℝ hGd (differentiableAt_const e)]
  simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
  set D := fderiv ℝ (fun y => cross (B y) (Z y)) y with hDdef
  have hDv : ∀ v, D v = cross (fderiv ℝ B y v) (Z y) + cross (B y) (fderiv ℝ Z y v) :=
    ZeroMoment.fderiv_cross_apply hBd hZd
  -- the data at y
  have hBB : fderiv ℝ B y (B y) = P • cross (B y) (Z y) := by
    apply ext_inner_right ℝ
    intro w
    rw [accel_eq hV hB hp h.band.equilibrium.balance hy.1, fderiv_eq_inner_gradient, hH y hy]
  have hBR : fderiv ℝ B y (rotationField o e y) = cross e (B y) := by
    rw [← hZy, hbr, hDZ, fderiv_rot_apply]
  have hGperp : inner ℝ (rperp o e y) (cross (B y) (Z y)) =
      ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
    have h1 := hK y hy
    rw [real_inner_comm, ← fderiv_eq_inner_gradient, fderiv_rho_apply he hRy] at h1
    field_simp at h1
    linear_combination h1 / 2
  have hBe : inner ℝ (B y) e = -(K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
    have h1 := inner_cross_rot_perp he (B y) (y - o)
    rw [← norm_cross_unit_sq he] at h1
    have h2 : inner ℝ (cross (B y) (cross e (y - o))) (rperp o e y) =
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
      rw [real_inner_comm, ← hGperp, hZy]; rfl
    rw [rperp] at h2
    rw [h2] at h1
    have hx : ‖rotationField o e y‖ ^ 2 ≠ 0 := by positivity
    change ‖rotationField o e y‖ ^ 2 * _ = -(‖rotationField o e y‖ ^ 2 * inner ℝ (B y) e) at h1
    apply mul_left_cancel₀ hx
    linear_combination h1
  have hBn : ‖B y‖ ^ 2 = F₀ := hF y hy
  have hRB : inner ℝ (rotationField o e y) (B y) = A := by
    rw [real_inner_comm, ← hZy]; exact hA y hy
  have hDB : inner ℝ (D (B y)) e =
      P * (‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2)) +
        (F₀ - (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2) := by
    rw [hDv, hBB, hDZ, fderiv_rot_apply, hZy, inner_add_left, cross_smul_left, inner_smul_left]
    have hRe : cross (rotationField o e y) e = rperp o e y := by
      rw [rotationField, cross_cross_eq_left, real_inner_self_eq_norm_sq, he, one_pow, one_smul]
      rfl
    have h1 : inner ℝ (cross (cross (B y) (rotationField o e y)) (rotationField o e y)) e =
        inner ℝ (rperp o e y) (cross (B y) (rotationField o e y)) := by
      rw [inner_cross_eq, hRe, real_inner_comm]
    have h2 : inner ℝ (cross (B y) (cross e (B y))) e = ‖B y‖ ^ 2 - inner ℝ (B y) e ^ 2 := by
      rw [cross_cross_eq, inner_sub_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he]
      simp only [conj_trivial, one_pow, mul_one]
      ring
    have hGperpR : inner ℝ (rperp o e y) (cross (B y) (rotationField o e y)) =
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
      have := hGperp; rw [hZy] at this; exact this
    rw [h1, h2, hGperpR, hBn, hBe]
    simp only [conj_trivial]
    ring
  have hDR : inner ℝ (D (rotationField o e y)) e = 0 := by
    rw [hDv, hBR, hDZ, fderiv_rot_apply, hZy, inner_add_left, cross_cross_eq_left,
      cross_cross_eq]
    simp only [inner_sub_left, inner_smul_left, conj_trivial]
    rw [real_inner_comm e (rotationField o e y)]
    ring
  -- T at y
  have hT : T y = ((‖rotationField o e y‖)⁻¹ * ‖cross (B y) (Z y)‖⁻¹) •
      (‖rotationField o e y‖ ^ 2 • B y - A • rotationField o e y) := by
    show cross ((‖rotationField o e y‖)⁻¹ • rotationField o e y)
      (‖cross (B y) (Z y)‖⁻¹ • cross (B y) (Z y)) = _
    rw [cross_smul_left, cross_smul_right, smul_smul, hZy, cross_cross_eq,
      real_inner_self_eq_norm_sq, hRB]
  rw [hT, map_smul, map_sub, map_smul, map_smul, inner_smul_left, inner_sub_left,
    inner_smul_left, inner_smul_left, hDB, hDR]
  -- the norm of G and the derivative of the cubic
  have hGn : ‖cross (B y) (Z y)‖ ^ 2 = ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 := by
    rw [hZy, norm_cross_sq_eq, hBn, real_inner_comm, hRB]; ring
  have hGpos : 0 < ‖cross (B y) (Z y)‖ := norm_pos_iff.2 hGy
  show _ = ‖rotationField o e y‖ *
      deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) (‖rotationField o e y‖ ^ 2) /
      (‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2)
  rw [deriv_cubic, ← hGn]
  simp only [conj_trivial]
  field_simp
  ring

/-! ### The pairing -/

/-- On the join: `⟨B, e⟩ = -U` and `⟨DG(B), e⟩ = P x U + F₀ - U²`, `U = K - P x / 2`. -/
public theorem inner_fderiv_G_B (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) (hj : HasFluxStrengthJet B X t₀ 1)
    (P F₀ K : ℝ)
    (hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y))
    (hF : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀)
    (hK : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2))
    {y : E3} (hy : y ∈ leaf V s t₀) :
    inner ℝ (B y) e = -(K - P * ‖rotationField o e y‖ ^ 2 / 2) ∧
      inner ℝ (fderiv ℝ (fun y => cross (B y) (Z y)) y (B y)) e =
        P * (‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2)) +
          (F₀ - (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2) := by
  have hV : IsOpen V := h.band.label.isOpen
  have he : ‖e‖ = 1 := h.unit
  have hB : ContDiffOn ℝ ∞ B V := h.band.equilibrium.field_smooth
  have hp : ContDiffOn ℝ ∞ p V := h.band.equilibrium.pressure_smooth
  obtain ⟨hZy, hDZ⟩ := rot_eq_on_join h hm y hy
  have hRy : rotationField o e y ≠ 0 := hZy ▸ h.translation.action.nonzero y hy.1
  have hBd : DifferentiableAt ℝ B y := diffAt_of_smooth hV hB hy.1
  have hZd : DifferentiableAt ℝ Z y :=
    diffAt_of_smooth hV h.translation.action.generator_smooth hy.1
  have hDv : ∀ v, fderiv ℝ (fun y => cross (B y) (Z y)) y v =
      cross (fderiv ℝ B y v) (Z y) + cross (B y) (fderiv ℝ Z y v) :=
    ZeroMoment.fderiv_cross_apply hBd hZd
  have hBB : fderiv ℝ B y (B y) = P • cross (B y) (Z y) := by
    apply ext_inner_right ℝ
    intro w
    rw [accel_eq hV hB hp h.band.equilibrium.balance hy.1, fderiv_eq_inner_gradient, hH y hy]
  have hGperp : inner ℝ (rperp o e y) (cross (B y) (Z y)) =
      ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
    have h1 := hK y hy
    rw [real_inner_comm, ← fderiv_eq_inner_gradient, fderiv_rho_apply he hRy] at h1
    have : 0 < ‖rotationField o e y‖ := norm_pos_iff.2 hRy
    field_simp at h1
    linear_combination h1 / 2
  have hBe : inner ℝ (B y) e = -(K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
    have h1 := inner_cross_rot_perp he (B y) (y - o)
    rw [← norm_cross_unit_sq he] at h1
    have h2 : inner ℝ (cross (B y) (cross e (y - o))) (rperp o e y) =
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
      rw [real_inner_comm, ← hGperp, hZy]; rfl
    rw [rperp] at h2
    rw [h2] at h1
    have hx : ‖rotationField o e y‖ ^ 2 ≠ 0 := by
      have : 0 < ‖rotationField o e y‖ := norm_pos_iff.2 hRy
      positivity
    change ‖rotationField o e y‖ ^ 2 * _ = -(‖rotationField o e y‖ ^ 2 * inner ℝ (B y) e) at h1
    apply mul_left_cancel₀ hx
    linear_combination h1
  have hBn : ‖B y‖ ^ 2 = F₀ := hF y hy
  refine ⟨hBe, ?_⟩
  rw [hDv, hBB, hDZ, fderiv_rot_apply, hZy, inner_add_left, cross_smul_left, inner_smul_left]
  have hRe : cross (rotationField o e y) e = rperp o e y := by
    rw [rotationField, cross_cross_eq_left, real_inner_self_eq_norm_sq, he, one_pow, one_smul]
    rfl
  have h1 : inner ℝ (cross (cross (B y) (rotationField o e y)) (rotationField o e y)) e =
      inner ℝ (rperp o e y) (cross (B y) (rotationField o e y)) := by
    rw [inner_cross_eq, hRe, real_inner_comm]
  have h2 : inner ℝ (cross (B y) (cross e (B y))) e = ‖B y‖ ^ 2 - inner ℝ (B y) e ^ 2 := by
    rw [cross_cross_eq, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he]
    simp only [conj_trivial, one_pow, mul_one]
    ring
  have hGperpR : inner ℝ (rperp o e y) (cross (B y) (rotationField o e y)) =
      ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := by
    have := hGperp; rw [hZy] at this; exact this
  rw [h1, h2, hGperpR, hBn, hBe]
  simp only [conj_trivial]
  ring

/-- If `A = 0`, then `q = ⟨G, e⟩ = ⟨B, r⊥⟩` has `q² = x (F₀ - U²)`, and
`H = z + ν q + μ q / x` (`ν = P / (2K² + 3P² + F₀ + 1)`, `μ = (1 - 2Kν) / P`) has a nonzero
derivative along `B` at every point of the leaf (`j13_algebra`). At a maximum of `H` on the
compact leaf that derivative vanishes (Lagrange, `B` is tangent). -/
theorem pairing_ne_zero_of (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) (hj : HasFluxStrengthJet B X t₀ 1)
    (P A F₀ K : ℝ) (hP : P ≠ 0) (hF₀ : 0 < F₀)
    (hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y))
    (hF : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀)
    (hK : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2))
    (hGz : ∀ y ∈ leaf V s t₀, inner ℝ (cross (B y) (Z y)) e ^ 2 =
      ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2) :
    A ≠ 0 := by
  intro hA0
  have hV : IsOpen V := h.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := h.band.label.smooth
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := h.band.label.regular
  have hX : IsJointChart (leaf V s t₀) B s (X t₀) := h.translation.family.chart t₀ h.mem
  have hcpt : IsCompact (leaf V s t₀) := h.band.label.compact t₀ h.mem
  have hne : (leaf V s t₀).Nonempty := ⟨X t₀ 0, chart_mem hX 0⟩
  have he : ‖e‖ = 1 := h.unit
  have hB : ContDiffOn ℝ ∞ B V := h.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := h.translation.action.generator_smooth
  have hZR := rot_eq_on_join h hm
  have hRne : ∀ y ∈ leaf V s t₀, rotationField o e y ≠ 0 := fun y hy =>
    (hZR y hy).1 ▸ h.translation.action.nonzero y hy.1
  have hxpos : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ ^ 2 := fun y hy => by
    have := norm_pos_iff.2 (hRne y hy); positivity
  set ν := P / (2 * K ^ 2 + 3 * P ^ 2 + F₀ + 1) with hν
  set μ := (1 - 2 * K * ν) / P with hμ
  let q : E3 → ℝ := fun y => inner ℝ (cross (B y) (Z y)) e
  let xf : E3 → ℝ := fun y => ‖rotationField o e y‖ ^ 2
  let H : E3 → ℝ := fun y => inner ℝ e (y - o) + ν * q y + μ * (q y * (xf y)⁻¹)
  have hxc : Continuous xf := (contDiff_rotationField o e).continuous.norm.pow 2
  have hqc : ContinuousOn q (leaf V s t₀) := by
    have hBc : ContinuousOn B (leaf V s t₀) := hB.continuousOn.mono fun y hy => hy.1
    have hZc : ContinuousOn Z (leaf V s t₀) := hZs.continuousOn.mono fun y hy => hy.1
    have hGc : ContinuousOn (fun y => cross (B y) (Z y)) (leaf V s t₀) := by
      have : Continuous (fun v : E3 × E3 => cross v.1 v.2) :=
        ZeroMoment.crossBilin.continuous₂.congr fun v => ZeroMoment.crossBilin_apply v.1 v.2
      exact this.comp_continuousOn (hBc.prodMk hZc)
    exact hGc.inner continuousOn_const
  have hHc : ContinuousOn H (leaf V s t₀) := by
    have hz : Continuous fun y : E3 => inner ℝ e (y - o) := by fun_prop
    have hinv : ContinuousOn (fun y => (xf y)⁻¹) (leaf V s t₀) :=
      hxc.continuousOn.inv₀ fun y hy => (hxpos y hy).ne'
    exact (hz.continuousOn.add (continuousOn_const.mul hqc)).add
      (continuousOn_const.mul (hqc.mul hinv))
  obtain ⟨y, hy, hmax⟩ := hcpt.exists_isMaxOn hne hHc
  -- the derivative of H at y
  have hBd : DifferentiableAt ℝ B y := diffAt_of_smooth hV hB hy.1
  have hZd : DifferentiableAt ℝ Z y := diffAt_of_smooth hV hZs hy.1
  have hGd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) y :=
    ZeroMoment.differentiableAt_cross hBd hZd
  have hqd : DifferentiableAt ℝ q y := hGd.inner ℝ (differentiableAt_const e)
  have hxd : DifferentiableAt ℝ xf y := differentiableAt_x o e y
  have hxne : xf y ≠ 0 := (hxpos y hy).ne'
  have hz : HasFDerivAt (fun y : E3 => inner ℝ e (y - o)) (innerSL ℝ e) y := by
    have := (innerSL ℝ e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have hinvF : HasFDerivAt (fun y => (xf y)⁻¹) ((-(xf y ^ 2)⁻¹) • fderiv ℝ xf y) y :=
    (hasDerivAt_inv hxne).comp_hasFDerivAt y hxd.hasFDerivAt
  have hHF : HasFDerivAt H (innerSL ℝ e + ν • fderiv ℝ q y +
      μ • (q y • ((-(xf y ^ 2)⁻¹) • fderiv ℝ xf y) + (xf y)⁻¹ • fderiv ℝ q y)) y :=
    (hz.add (hqd.hasFDerivAt.const_mul ν)).add ((hqd.hasFDerivAt.mul hinvF).const_mul μ)
  have hξ : inner ℝ (gradient s y) (B y) = 0 := by
    rw [real_inner_comm]; exact h.band.label.tangent y hy.1
  have h0 := lagrange hV hs hreg hX hy hHF.differentiableAt (Or.inl fun y' hy' => hmax hy') hξ
  rw [hHF.fderiv] at h0
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul] at h0
  -- the pieces
  obtain ⟨hBe, hDB⟩ := inner_fderiv_G_B h hm hj P F₀ K hH hF hK hy
  have hdq : fderiv ℝ q y (B y) =
      P * (xf y * (K - P * xf y / 2)) + (F₀ - (K - P * xf y / 2) ^ 2) := by
    show fderiv ℝ (fun y => inner ℝ (cross (B y) (Z y)) e) y (B y) = _
    rw [fderiv_inner_apply ℝ hGd (differentiableAt_const e)]
    simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
    exact hDB
  have hqr : q y = inner ℝ (rperp o e y) (B y) := by
    show inner ℝ (cross (B y) (Z y)) e = _
    have hRe : cross (rotationField o e y) e = rperp o e y := by
      rw [rotationField, cross_cross_eq_left, real_inner_self_eq_norm_sq, he, one_pow, one_smul]
      rfl
    rw [(hZR y hy).1, inner_cross_eq, hRe, real_inner_comm]
  have hdx : fderiv ℝ xf y (B y) = 2 * q y := by
    rw [hqr]; exact fderiv_x_apply he y (B y)
  have hq2 : q y ^ 2 = xf y * (F₀ - (K - P * xf y / 2) ^ 2) := by
    have := hGz y hy
    rw [hA0] at this
    show inner ℝ (cross (B y) (Z y)) e ^ 2 = _
    rw [this]; ring
  rw [hdq, hdx, real_inner_comm, hBe] at h0
  exact j13_algebra hP (hxpos y hy) hF₀ rfl hq2 rfl hν hμ (by linear_combination h0)

/-! ### Reduction to one variable -/

/-- A tangent vector in the frame `(B, R)`, from the two Boozer rows. -/
public theorem tangent_decomp {Bv R n v : E3} {w F₀ A b c : ℝ} (hw : w ≠ 0) (hn : n ≠ 0) (hF₀ : 0 < F₀)
    (hN : cross Bv R = w • n) (hBn : ‖Bv‖ ^ 2 = F₀) (hBR : inner ℝ Bv R = A)
    (hv : inner ℝ n v = 0) (hb : inner ℝ Bv v = b)
    (hc : inner ℝ n (cross Bv v) / ‖n‖ ^ 2 = c) :
    v = ((b - c / w * A) / F₀) • Bv + (c / w) • R := by
  have hsp := span_identity Bv R v
  rw [hN] at hsp
  have hn2 : 0 < ‖n‖ ^ 2 := by have := norm_pos_iff.2 hn; positivity
  have h1 : inner ℝ v (w • n) = 0 := by rw [inner_smul_right, real_inner_comm, hv, mul_zero]
  have h2 : inner ℝ (cross Bv v) (w • n) = w * c * ‖n‖ ^ 2 := by
    rw [inner_smul_right, real_inner_comm, ← hc]; field_simp
  rw [h1, zero_smul, add_zero, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsp
  set k := inner ℝ (cross v R) (w • n)
  have hwn : w ^ 2 * ‖n‖ ^ 2 ≠ 0 := by positivity
  have hv' : v = (k / (w ^ 2 * ‖n‖ ^ 2)) • Bv + (c / w) • R := by
    have h3 := congrArg (fun u => (w ^ 2 * ‖n‖ ^ 2)⁻¹ • u) hsp
    simp only [smul_smul, smul_add] at h3
    rw [inv_mul_cancel₀ hwn, one_smul] at h3
    rw [h3]
    congr 2
    · field_simp
    · field_simp
  have hα : k / (w ^ 2 * ‖n‖ ^ 2) = (b - c / w * A) / F₀ := by
    have h4 := congrArg (fun u => inner ℝ Bv u) hv'
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hBn, hBR, hb] at h4
    rw [eq_div_iff hF₀.ne']
    linarith
  conv_lhs => rw [hv']
  rw [hα]

/-- The reduction to one curve. The Boozer rows give `B = DX(u)β̂`, `R = DX(u)γ`
with constant `β̂, γ`. Along `t ↦ X(tβ̂)`: `x' = 2q`, `q' = c'(x)`, `z' = -U` (`q = ⟨G, e⟩`),
`z` is bounded, and `(x, z)` is constant along `γ`, so the meridian is the range of this one
curve. This also gives the curve used by `QS.JoinShear.meridian_closure`. -/
public theorem meridian_curve (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) (hj : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K : ℝ) (hw : w ≠ 0) (hF₀ : 0 < F₀)
    (hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y)
    (hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y))
    (hA : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A)
    (hF : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀)
    (hK : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2))
    (hGz : ∀ y ∈ leaf V s t₀, inner ℝ (cross (B y) (Z y)) e ^ 2 =
      ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2) :
    ∃ xf qf zf : ℝ → ℝ, (∀ t, HasDerivAt xf (2 * qf t) t) ∧
      (∀ t, HasDerivAt qf
        (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) (xf t)) t) ∧
      (∀ t, HasDerivAt zf (-(K - P * xf t / 2)) t) ∧
      (∀ t, qf t ^ 2 = xf t * F₀ - A ^ 2 - xf t * (K - P * xf t / 2) ^ 2) ∧
      (∀ t, 0 < xf t) ∧ (BddAbove (Set.range zf) ∧ BddBelow (Set.range zf)) ∧
      (fun y => (‖rotationField o e y‖ ^ 2, inner ℝ (y - o) e)) '' leaf V s t₀ =
        Set.range (fun t => (xf t, zf t)) := by
  have hV : IsOpen V := h.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := h.band.label.smooth
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := h.band.label.regular
  have hX : IsJointChart (leaf V s t₀) B s (X t₀) := h.translation.family.chart t₀ h.mem
  have hcpt : IsCompact (leaf V s t₀) := h.band.label.compact t₀ h.mem
  have he : ‖e‖ = 1 := h.unit
  have hB : ContDiffOn ℝ ∞ B V := h.band.equilibrium.field_smooth
  have hZs : ContDiffOn ℝ ∞ Z V := h.translation.action.generator_smooth
  have hZR := rot_eq_on_join h hm
  have hRne : ∀ y ∈ leaf V s t₀, rotationField o e y ≠ 0 := fun y hy =>
    (hZR y hy).1 ▸ h.translation.action.nonzero y hy.1
  have hBR : ∀ y ∈ leaf V s t₀, inner ℝ (B y) (rotationField o e y) = A := fun y hy => by
    rw [← (hZR y hy).1]; exact hA y hy
  have hN : ∀ y ∈ leaf V s t₀, cross (B y) (rotationField o e y) = w • gradient s y :=
    fun y hy => by rw [← (hZR y hy).1]; exact hG y hy
  have hXd : ∀ u, DifferentiableAt ℝ (X t₀) u := fun u => hX.contDiff.differentiable (by simp) u
  have htan : ∀ u v, inner ℝ (gradient s (X t₀ u)) (fderiv ℝ (X t₀) u v) = 0 := by
    intro u v
    rw [← fderiv_eq_inner_gradient]
    exact fderiv_chart_eq_zero (hXd u) (diffAt_of_smooth hV hs (chart_mem hX u).1)
      (fun u' => by rw [(chart_mem hX u').2, (chart_mem hX u).2]) v
  -- the chart directions in the frame (B, R)
  obtain ⟨bθ, bφ, cθ, cφ, hθ, hφ⟩ := hX.coefficients
  have hdir : ∀ (d : ℝ × ℝ) (bd cd : ℝ), HasBoozerCoefficients B s (X t₀) d bd cd → ∀ u,
      fderiv ℝ (X t₀) u d = ((bd - cd / w * A) / F₀) • B (X t₀ u) +
        (cd / w) • rotationField o e (X t₀ u) := fun d bd cd hd u =>
    tangent_decomp hw (hreg _ (chart_mem hX u).1) hF₀ (hN _ (chart_mem hX u))
      (hF _ (chart_mem hX u)) (hBR _ (chart_mem hX u)) (htan u d) (hd u).1 (hd u).2
  obtain ⟨αθ, hαθ⟩ : ∃ r : ℝ, r = (bθ - cθ / w * A) / F₀ := ⟨_, rfl⟩
  obtain ⟨βθ, hβθ⟩ : ∃ r : ℝ, r = cθ / w := ⟨_, rfl⟩
  obtain ⟨αφ, hαφ⟩ : ∃ r : ℝ, r = (bφ - cφ / w * A) / F₀ := ⟨_, rfl⟩
  obtain ⟨βφ, hβφ⟩ : ∃ r : ℝ, r = cφ / w := ⟨_, rfl⟩
  have hdθ : ∀ u, fderiv ℝ (X t₀) u (1, 0) =
      αθ • B (X t₀ u) + βθ • rotationField o e (X t₀ u) := by
    intro u; rw [hαθ, hβθ]; exact hdir _ _ _ hθ u
  have hdφ : ∀ u, fderiv ℝ (X t₀) u (0, 1) =
      αφ • B (X t₀ u) + βφ • rotationField o e (X t₀ u) := by
    intro u; rw [hαφ, hβφ]; exact hdir _ _ _ hφ u
  have hDX : ∀ u (v : ℝ × ℝ), fderiv ℝ (X t₀) u v =
      (v.1 * αθ + v.2 * αφ) • B (X t₀ u) + (v.1 * βθ + v.2 * βφ) • rotationField o e (X t₀ u) := by
    intro u v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hdθ u, hdφ u]
    module
  obtain ⟨D, hD⟩ : ∃ r : ℝ, r = αθ * βφ - αφ * βθ := ⟨_, rfl⟩
  have hdet : D ≠ 0 := by
    intro h0
    rw [hD] at h0
    have hinj := hX.immersion 0
    have hz : ∀ v : ℝ × ℝ, v.1 * αθ + v.2 * αφ = 0 → v.1 * βθ + v.2 * βφ = 0 → v = 0 := by
      intro v h1 h2
      apply hinj
      rw [map_zero, hDX, h1, h2, zero_smul, zero_smul, add_zero]
    by_cases hβ : βθ = 0 ∧ βφ = 0
    · by_cases hα : αθ = 0 ∧ αφ = 0
      · have := hz (1, 0) (by simp [hα.1]) (by simp [hβ.1])
        simp at this
      · have := hz (-αφ, αθ) (by show -αφ * αθ + αθ * αφ = 0; ring)
          (by show -αφ * βθ + αθ * βφ = 0; linear_combination h0)
        simp only [Prod.mk_eq_zero, neg_eq_zero] at this
        exact hα ⟨this.2, this.1⟩
    · have := hz (βφ, -βθ) (by show βφ * αθ + -βθ * αφ = 0; linear_combination h0)
        (by show βφ * βθ + -βθ * βφ = 0; ring)
      simp only [Prod.mk_eq_zero, neg_eq_zero] at this
      exact hβ ⟨this.2, this.1⟩
  obtain ⟨bh, hbh⟩ : ∃ v : ℝ × ℝ, v = (βφ / D, -βθ / D) := ⟨_, rfl⟩
  obtain ⟨gm, hgm⟩ : ∃ v : ℝ × ℝ, v = (-αφ / D, αθ / D) := ⟨_, rfl⟩
  have hDB : ∀ u, fderiv ℝ (X t₀) u bh = B (X t₀ u) := by
    intro u
    rw [hDX]
    have h1 : bh.1 * αθ + bh.2 * αφ = 1 := by
      have : bh.1 * αθ + bh.2 * αφ = (αθ * βφ - αφ * βθ) / D := by rw [hbh]; ring
      rw [this, ← hD, div_self hdet]
    have h2 : bh.1 * βθ + bh.2 * βφ = 0 := by rw [hbh]; ring
    rw [h1, h2, one_smul, zero_smul, add_zero]
  have hDR : ∀ u, fderiv ℝ (X t₀) u gm = rotationField o e (X t₀ u) := by
    intro u
    rw [hDX]
    have h1 : gm.1 * αθ + gm.2 * αφ = 0 := by rw [hgm]; ring
    have h2 : gm.1 * βθ + gm.2 * βφ = 1 := by
      have : gm.1 * βθ + gm.2 * βφ = (αθ * βφ - αφ * βθ) / D := by rw [hgm]; ring
      rw [this, ← hD, div_self hdet]
    rw [h1, h2, one_smul, zero_smul, zero_add]
  have hline : ∀ (u₀ d : ℝ × ℝ) (τ : ℝ),
      HasDerivAt (fun τ : ℝ => X t₀ (u₀ + τ • d)) (fderiv ℝ (X t₀) (u₀ + τ • d) d) τ := by
    intro u₀ d τ
    have h1 : HasDerivAt (fun τ : ℝ => u₀ + τ • d) d τ := by
      simpa using ((hasDerivAt_id τ).smul_const d).const_add u₀
    exact (hXd (u₀ + τ • d)).hasFDerivAt.comp_hasDerivAt τ h1
  -- the height and x along curves
  have hzder : ∀ {Y : ℝ → E3} {Y' : E3} {t : ℝ}, HasDerivAt Y Y' t →
      HasDerivAt (fun t => inner ℝ (Y t - o) e) (inner ℝ Y' e) t := by
    intro Y Y' t hY
    have := (hY.sub_const o).inner ℝ (hasDerivAt_const t e)
    simpa using this
  have hxder : ∀ {Y : ℝ → E3} {Y' : E3} {t : ℝ}, HasDerivAt Y Y' t →
      HasDerivAt (fun t => ‖rotationField o e (Y t)‖ ^ 2) (2 * inner ℝ (rperp o e (Y t)) Y') t := by
    intro Y Y' t hY
    have := (hasFDerivAt_x o e (Y t)).comp_hasDerivAt t hY
    rw [← fderiv_x_apply he, (hasFDerivAt_x o e (Y t)).fderiv]
    exact this
  -- the curve
  let Y : ℝ → E3 := fun t => X t₀ (t • bh)
  have hY : ∀ t, HasDerivAt Y (B (Y t)) t := by
    intro t
    have := hline 0 bh t
    simp only [zero_add] at this
    rw [hDB] at this
    exact this
  have hYS : ∀ t, Y t ∈ leaf V s t₀ := fun t => chart_mem hX _
  have hqr : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) e = inner ℝ (rperp o e y) (B y) := by
    intro y hy
    have hRe : cross (rotationField o e y) e = rperp o e y := by
      rw [rotationField, cross_cross_eq_left, real_inner_self_eq_norm_sq, he, one_pow, one_smul]
      rfl
    rw [(hZR y hy).1, inner_cross_eq, hRe, real_inner_comm]
  have hxf : ∀ t, HasDerivAt (fun t => ‖rotationField o e (Y t)‖ ^ 2)
      (2 * inner ℝ (cross (B (Y t)) (Z (Y t))) e) t := by
    intro t
    rw [hqr _ (hYS t)]
    exact hxder (hY t)
  have hqf : ∀ t, HasDerivAt (fun t => inner ℝ (cross (B (Y t)) (Z (Y t))) e)
      (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
        (‖rotationField o e (Y t)‖ ^ 2)) t := by
    intro t
    have hBd : DifferentiableAt ℝ B (Y t) := diffAt_of_smooth hV hB (hYS t).1
    have hZd : DifferentiableAt ℝ Z (Y t) := diffAt_of_smooth hV hZs (hYS t).1
    have hGd : DifferentiableAt ℝ (fun y => cross (B y) (Z y)) (Y t) :=
      ZeroMoment.differentiableAt_cross hBd hZd
    have hqd : DifferentiableAt ℝ (fun y => inner ℝ (cross (B y) (Z y)) e) (Y t) :=
      hGd.inner ℝ (differentiableAt_const e)
    have h1 := hqd.hasFDerivAt.comp_hasDerivAt t (hY t)
    have h2 : fderiv ℝ (fun y => inner ℝ (cross (B y) (Z y)) e) (Y t) (B (Y t)) =
        deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
          (‖rotationField o e (Y t)‖ ^ 2) := by
      rw [fderiv_inner_apply ℝ hGd (differentiableAt_const e)]
      simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
      rw [(inner_fderiv_G_B h hm hj P F₀ K hH hF hK (hYS t)).2, deriv_cubic]
      ring
    rw [h2] at h1
    exact h1
  have hzf : ∀ t, HasDerivAt (fun t => inner ℝ (Y t - o) e)
      (-(K - P * ‖rotationField o e (Y t)‖ ^ 2 / 2)) t := by
    intro t
    rw [← (inner_fderiv_G_B h hm hj P F₀ K hH hF hK (hYS t)).1]
    exact hzder (hY t)
  have hzb : BddAbove (Set.range fun t => inner ℝ (Y t - o) e) ∧
      BddBelow (Set.range fun t => inner ℝ (Y t - o) e) := by
    have hzc : Continuous fun y : E3 => inner ℝ (y - o) e := by fun_prop
    have hK' := hcpt.image hzc
    have hsub : (Set.range fun t => inner ℝ (Y t - o) e) ⊆
        (fun y : E3 => inner ℝ (y - o) e) '' leaf V s t₀ := by
      rintro _ ⟨t, rfl⟩; exact ⟨Y t, hYS t, rfl⟩
    exact ⟨hK'.bddAbove.mono hsub, hK'.bddBelow.mono hsub⟩
  refine ⟨fun t => ‖rotationField o e (Y t)‖ ^ 2,
    fun t => inner ℝ (cross (B (Y t)) (Z (Y t))) e, fun t => inner ℝ (Y t - o) e,
    hxf, hqf, hzf, fun t => hGz _ (hYS t),
    fun t => by have := norm_pos_iff.2 (hRne _ (hYS t)); positivity, hzb, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := chart_surj hX hy
    obtain ⟨t, ht⟩ : ∃ r : ℝ, r = u.1 * αθ + u.2 * αφ := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ r : ℝ, r = u.1 * βθ + u.2 * βφ := ⟨_, rfl⟩
    have hu : u = t • bh + τ • gm := by
      have hD' : (αθ * βφ - αφ * βθ) / D = 1 := by rw [← hD, div_self hdet]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [hbh, hgm, ht, hτ]
        dsimp only
        linear_combination (-u.1) * hD'
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [hbh, hgm, ht, hτ]
        dsimp only
        linear_combination (-u.2) * hD'
    refine ⟨t, ?_⟩
    have hR0 : ∀ τ', HasDerivAt (fun τ' : ℝ => X t₀ (t • bh + τ' • gm))
        (rotationField o e (X t₀ (t • bh + τ' • gm))) τ' := by
      intro τ'
      have := hline (t • bh) gm τ'
      rw [hDR] at this
      exact this
    have hc1 : ∀ τ', HasDerivAt (fun τ' : ℝ => ‖rotationField o e (X t₀ (t • bh + τ' • gm))‖ ^ 2)
        0 τ' := by
      intro τ'
      have := hxder (hR0 τ')
      rwa [inner_rperp_rot, mul_zero] at this
    have hc2 : ∀ τ', HasDerivAt (fun τ' : ℝ => inner ℝ (X t₀ (t • bh + τ' • gm) - o) e) 0 τ' := by
      intro τ'
      have := hzder (hR0 τ')
      rwa [rotationField, inner_cross_self_left] at this
    have e1 := is_const_of_deriv_eq_zero (fun τ' => (hc1 τ').differentiableAt)
      (fun τ' => (hc1 τ').deriv) τ 0
    have e2 := is_const_of_deriv_eq_zero (fun τ' => (hc2 τ').differentiableAt)
      (fun τ' => (hc2 τ').deriv) τ 0
    simp only [zero_smul, add_zero] at e1 e2
    conv_rhs => rw [hu]
    exact Prod.ext e1.symm e2.symm
  · rintro _ ⟨t, rfl⟩
    exact ⟨Y t, hYS t, rfl⟩

/-- The meridian curve (`meridian_curve`) traces two graphs (`planar_two_graphs`). -/
theorem meridian_two_graphs (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e) (hj : HasFluxStrengthJet B X t₀ 1)
    (w P A F₀ K : ℝ) (hw : w ≠ 0) (hP : P ≠ 0) (hA0 : A ≠ 0) (hF₀ : 0 < F₀)
    (hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w • gradient s y)
    (hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y))
    (hA : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A)
    (hF : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀)
    (hK : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2))
    (hGz : ∀ y ∈ leaf V s t₀, inner ℝ (cross (B y) (Z y)) e ^ 2 =
      ‖rotationField o e y‖ ^ 2 * F₀ - A ^ 2 -
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2)
    (x₀ a b : ℝ) (hx₀ : x₀ < 0) (ha : 0 < a) (hab' : a < b)
    (hroots : ∀ r, r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (hsign : ∀ r, 0 < r → (0 ≤ r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 ↔ a ≤ r ∧ r ≤ b))
    (hpos : ∀ r, a < r → r < b → 0 < r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
    (hsimple : ∀ r, r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 = 0 →
      deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) r ≠ 0)
    (hda : 0 < deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) a)
    (hdb : deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) b < 0)
    (hab : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b) :
    ∃ (zc : ℝ) (hf : ℝ → ℝ), ContinuousOn hf (Set.Icc a b) ∧ hf a = 0 ∧ hf b = 0 ∧
      (∀ r ∈ Set.Ioo a b, 0 < hf r) ∧
      (fun y => (‖rotationField o e y‖ ^ 2, inner ℝ (y - o) e)) '' leaf V s t₀ =
        {q : ℝ × ℝ | q.1 ∈ Set.Icc a b ∧ (q.2 = zc + hf q.1 ∨ q.2 = zc - hf q.1)} := by
  obtain ⟨xf, qf, zf, hxf, hqf, hzf, hE, hxp, hzb, hrange⟩ :=
    meridian_curve h hm hj w P A F₀ K hw hF₀ hG hH hA hF hK hGz
  obtain ⟨zc, hf, hcont, ha0, hb0, hpos', himg⟩ := planar_two_graphs hP hF₀ hx₀ ha hab' hroots
    hsign hpos hsimple hda hdb hxf hqf hzf hE hxp hzb
  exact ⟨zc, hf, hcont, ha0, hb0, hpos', hrange.trans himg⟩

/-! ### Assembly -/

theorem main : IsodynamicJoinGeometry := by
  intro V B p s I X M N Φ Z o e t₀ h hm hj
  intro S F R ρ x z G T Tρ
  have hV : IsOpen V := h.band.label.isOpen
  have hs : ContDiffOn ℝ ∞ s V := h.band.label.smooth
  have hreg : ∀ x ∈ V, gradient s x ≠ 0 := h.band.label.regular
  have hX : IsJointChart (leaf V s t₀) B s (X t₀) := h.translation.family.chart t₀ h.mem
  have hcpt : IsCompact (leaf V s t₀) := h.band.label.compact t₀ h.mem
  have hconn : IsConnected (leaf V s t₀) := h.band.label.connected t₀ h.mem
  have he : ‖e‖ = 1 := h.unit
  have hB : ContDiffOn ℝ ∞ B V := h.band.equilibrium.field_smooth
  have hp : ContDiffOn ℝ ∞ p V := h.band.equilibrium.pressure_smooth
  have hZR := rot_eq_on_join h hm
  have hbr := bracket_on_join h hj
  have hne : (leaf V s t₀).Nonempty := ⟨X t₀ 0, chart_mem hX 0⟩
  -- Pairing and flux speed
  obtain ⟨-, A, w, -, -, hAw, -⟩ :=
    (FamilyTranslation.proof V B p s I h.band X h.translation.family M N
      h.translation.coprime).2 Φ Z h.translation
  have hG : ∀ y ∈ leaf V s t₀, cross (B y) (Z y) = w t₀ • gradient s y := fun y hy => by
    have := (hAw y hy.1).2; rw [hy.2] at this; exact this
  have hA : ∀ y ∈ leaf V s t₀, angularPairing B Z y = A t₀ := fun y hy => by
    have := (hAw y hy.1).1; rw [hy.2] at this; exact this
  -- strength
  obtain ⟨F₀, hF₀def⟩ : ∃ F₀, F₀ = strengthSq B (X t₀ 0) := ⟨_, rfl⟩
  have hFS : ∀ y ∈ leaf V s t₀, strengthSq B y = F₀ := fun y hy => by
    obtain ⟨u, rfl⟩ := chart_surj hX hy; rw [hF₀def]; exact strength_const hj u 0
  have hF₀ : 0 < F₀ := by
    rw [← hFS _ (chart_mem hX 0)]
    have := h.band.equilibrium.nonzero _ (chart_mem hX 0).1
    simp only [strengthSq]; positivity
  have hRne : ∀ y ∈ leaf V s t₀, rotationField o e y ≠ 0 := fun y hy =>
    (hZR y hy).1 ▸ h.translation.action.nonzero y hy.1
  have hρ : ∀ y ∈ leaf V s t₀, 0 < ‖rotationField o e y‖ := fun y hy => norm_pos_iff.2 (hRne y hy)
  have hBR : ∀ y ∈ leaf V s t₀, inner ℝ (B y) (rotationField o e y) = A t₀ := fun y hy => by
    rw [← (hZR y hy).1]; exact hA y hy
  have hGnorm : ∀ y ∈ leaf V s t₀,
      ‖cross (B y) (Z y)‖ ^ 2 = F₀ * ‖rotationField o e y‖ ^ 2 - A t₀ ^ 2 := fun y hy => by
    rw [(hZR y hy).1, norm_cross_sq_eq, hBR y hy, ← hFS y hy]; rfl
  -- Nonzero speed
  have hw : w t₀ ≠ 0 := by
    intro hw0
    apply x_not_const (o := o) hV hs hreg hX hcpt he hRne (A t₀ ^ 2 / F₀)
    intro y hy
    have h1 : ‖cross (B y) (Z y)‖ ^ 2 = 0 := by rw [hG y hy, hw0, zero_smul, norm_zero]; norm_num
    rw [hGnorm y hy] at h1
    field_simp
    linarith
  -- normal derivatives of p and F
  have hFsm : ContDiffOn ℝ ∞ (strengthSq B) V := by
    have : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
    rw [this]; exact hB.norm_sq ℝ
  obtain ⟨lp, hlp⟩ := exists_gradient_const hV hs hreg h.band.label.interval_open h.mem
    h.translation.family hp
    (fun u u' => h.band.label.pressure t₀ h.mem _ (chart_mem hX u) _ (chart_mem hX u'))
    (fun u u' => by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [h.band.label.interval_open.mem_nhds h.mem] with t ht
      exact h.band.label.pressure t ht _ (chart_mem (h.translation.family.chart t ht) u) _
        (chart_mem (h.translation.family.chart t ht) u'))
  obtain ⟨lF, hlF⟩ := exists_gradient_const hV hs hreg h.band.label.interval_open h.mem
    h.translation.family hFsm (fun u u' => strength_const hj u u')
    (fun u u' => by simpa [iteratedDeriv_one] using hj 1 le_rfl u u')
  -- The force coefficient
  obtain ⟨P, hPdef⟩ : ∃ P, P = (lp + lF / 2) / w t₀ := ⟨_, rfl⟩
  have hHd : ∀ y ∈ V, ∀ ξ, fderiv ℝ (fun a => p a + strengthSq B a / 2) y ξ =
      fderiv ℝ p y ξ + fderiv ℝ (strengthSq B) y ξ / 2 := by
    intro y hy ξ
    have e1 : (fun a => p a + strengthSq B a / 2) =
        fun a => p a + (1 / 2 : ℝ) * strengthSq B a := by funext a; ring
    have hH : HasFDerivAt (fun a => p a + (1 / 2 : ℝ) * strengthSq B a) _ y :=
      (diffAt_of_smooth hV hp hy).hasFDerivAt.add
        ((diffAt_of_smooth hV hFsm hy).hasFDerivAt.const_mul (1 / 2 : ℝ))
    rw [e1, hH.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hH : ∀ y ∈ leaf V s t₀,
      gradient (fun a => p a + strengthSq B a / 2) y = P • cross (B y) (Z y) := by
    intro y hy
    apply ext_inner_right ℝ
    intro ξ
    rw [← fderiv_eq_inner_gradient, hHd y hy.1 ξ, fderiv_eq_inner_gradient p,
      fderiv_eq_inner_gradient (strengthSq B), hlp y hy, hlF y hy, hG y hy]
    simp only [inner_smul_left, conj_trivial, smul_smul]
    rw [hPdef]
    field_simp
  have hP : P ≠ 0 := by
    intro hP0
    have hgc : ContinuousOn (fun y : E3 => inner ℝ (y - o) (B y)) (leaf V s t₀) := by
      have hBc : ContinuousOn B (leaf V s t₀) := hB.continuousOn.mono fun y hy => hy.1
      exact ((continuous_id.sub continuous_const).continuousOn).inner hBc
    obtain ⟨y, hy, hmax⟩ := hcpt.exists_isMaxOn hne hgc
    have hBd := diffAt_of_smooth hV hB hy.1
    have hsub : DifferentiableAt ℝ (fun y : E3 => y - o) y := differentiableAt_id.sub_const o
    have hgd : DifferentiableAt ℝ (fun y : E3 => inner ℝ (y - o) (B y)) y := hsub.inner ℝ hBd
    have hξ : inner ℝ (gradient s y) (B y) = 0 := by
      rw [real_inner_comm]; exact h.band.label.tangent y hy.1
    have h0 := lagrange hV hs hreg hX hy hgd (Or.inl fun y' hy' => hmax hy') hξ
    rw [fderiv_inner_apply ℝ hsub hBd] at h0
    have h1 : inner ℝ (y - o) (fderiv ℝ B y (B y)) = 0 := by
      rw [real_inner_comm, accel_eq hV hB hp h.band.equilibrium.balance hy.1,
        fderiv_eq_inner_gradient, hH y hy, hP0, zero_smul, inner_zero_left]
    have h2 : fderiv ℝ (fun y : E3 => y - o) y = ContinuousLinearMap.id ℝ E3 :=
      ((hasFDerivAt_id y).sub_const o).fderiv
    rw [h1, h2, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, zero_add] at h0
    have h3 : ‖B y‖ ^ 2 = F₀ := hFS y hy
    linarith
  -- The first integral
  have hfi := first_integral hV hs hreg hX he hB hp h.band.equilibrium.balance P (w t₀) hw
    hZR hbr hG hH
  obtain ⟨K, hKdef⟩ : ∃ K, K = -(inner ℝ e (B (X t₀ 0)) -
      P / 2 * ‖rotationField o e (X t₀ 0)‖ ^ 2) := ⟨_, rfl⟩
  have hBe : ∀ y ∈ leaf V s t₀,
      inner ℝ (B y) e = -K + P / 2 * ‖rotationField o e y‖ ^ 2 := fun y hy => by
    have := hfi y hy _ (chart_mem hX 0)
    rw [real_inner_comm, hKdef]; linarith
  have hGperp : ∀ y ∈ leaf V s t₀, inner ℝ (cross (B y) (Z y)) (rperp o e y) =
      ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := fun y hy => by
    rw [(hZR y hy).1]
    have h1 := inner_cross_rot_perp he (B y) (y - o)
    rw [← norm_cross_unit_sq he] at h1
    change inner ℝ (cross (B y) (cross e (y - o))) (rperp o e y) = _
    rw [rperp, h1, hBe y hy]
    change -(‖cross e (y - o)‖ ^ 2 * _) = ‖cross e (y - o)‖ ^ 2 * _
    ring
  have hGρ : ∀ y ∈ leaf V s t₀,
      inner ℝ (cross (B y) (Z y)) (gradient (fun y => ‖rotationField o e y‖) y) =
        ‖rotationField o e y‖ * (K - P * ‖rotationField o e y‖ ^ 2 / 2) := fun y hy => by
    rw [real_inner_comm, ← fderiv_eq_inner_gradient, fderiv_rho_apply he (hRne y hy),
      real_inner_comm, hGperp y hy]
    have := hρ y hy
    field_simp
  -- G_z² = c(x)
  have hGz : ∀ y ∈ leaf V s t₀, inner ℝ (cross (B y) (Z y)) e ^ 2 =
      ‖rotationField o e y‖ ^ 2 * F₀ - A t₀ ^ 2 -
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2 := by
    intro y hy
    have hperpR : inner ℝ (cross (B y) (Z y)) (cross e (y - o)) = 0 := by
      rw [(hZR y hy).1]; exact inner_cross_self_right _ _
    have h1 := frame_identity_unit he (y - o) (cross (B y) (Z y)) hperpR
    have h2 := hGperp y hy
    rw [rperp] at h2
    rw [h2, hGnorm y hy] at h1
    change ‖rotationField o e y‖ ^ 2 * (F₀ * ‖rotationField o e y‖ ^ 2 - A t₀ ^ 2) =
      (‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2)) ^ 2 +
        ‖rotationField o e y‖ ^ 2 * inner ℝ (cross (B y) (Z y)) e ^ 2 at h1
    have hx : ‖rotationField o e y‖ ^ 2 ≠ 0 := by have := hρ y hy; positivity
    apply mul_left_cancel₀ hx
    linear_combination -h1
  -- the top of the leaf: U = 0 and c > 0 there
  obtain ⟨y₁, hy₁, htop⟩ := top_point (o := o) hV hs hreg hX hcpt he
  have hK₁ : K - P * ‖rotationField o e y₁‖ ^ 2 / 2 = 0 := by
    have h1 := hGperp y₁ hy₁
    rw [hG y₁ hy₁, inner_smul_left, real_inner_comm, htop] at h1
    have hx : ‖rotationField o e y₁‖ ^ 2 ≠ 0 := by have := hρ y₁ hy₁; positivity
    simp only [conj_trivial, mul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hx
  have hc₁ : 0 < ‖rotationField o e y₁‖ ^ 2 * F₀ - A t₀ ^ 2 -
      ‖rotationField o e y₁‖ ^ 2 * (K - P * ‖rotationField o e y₁‖ ^ 2 / 2) ^ 2 := by
    rw [hK₁]
    have h1 := hGnorm y₁ hy₁
    rw [hG y₁ hy₁, norm_smul, mul_pow] at h1
    have h2 : 0 < ‖w t₀‖ ^ 2 * ‖gradient s y₁‖ ^ 2 := by
      have := hreg y₁ hy₁.1
      have : w t₀ ≠ 0 := hw
      positivity
    nlinarith
  -- Nonzero pairing and the roots of the cubic
  have hA0 : A t₀ ≠ 0 := pairing_ne_zero_of h hm hj P (A t₀) F₀ K hP hF₀ hH hFS hGρ hGz
  have hx₁ : 0 < ‖rotationField o e y₁‖ ^ 2 := by have := hρ y₁ hy₁; positivity
  obtain ⟨x₀, a, b, hx₀, ha, haK, hKb, haF, hroots, hsimple, hsign, hpos, h7, hda, hdb⟩ :=
    cubic_roots hP hA0 hF₀ hx₁ hK₁ hc₁
  -- the image of x
  have hcx : ∀ y ∈ leaf V s t₀, 0 ≤ ‖rotationField o e y‖ ^ 2 * F₀ - A t₀ ^ 2 -
      ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2 :=
    fun y hy => by rw [← hGz y hy]; positivity
  have hxab : ∀ y ∈ leaf V s t₀, a ≤ ‖rotationField o e y‖ ^ 2 ∧ ‖rotationField o e y‖ ^ 2 ≤ b :=
    fun y hy => (hsign _ (by have := hρ y hy; positivity)).1 (hcx y hy)
  have hturn_root : ∀ y ∈ leaf V s t₀, inner ℝ (cross (B y) (Z y)) e = 0 →
      ‖rotationField o e y‖ ^ 2 = a ∨ ‖rotationField o e y‖ ^ 2 = b := by
    intro y hy h0
    have h1 := hGz y hy
    rw [h0] at h1
    have h3 : ‖rotationField o e y‖ ^ 2 * F₀ - A t₀ ^ 2 -
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2 = 0 := by
      rw [← h1]; ring
    rcases (hroots (‖rotationField o e y‖ ^ 2)).1 h3 with h2 | h2 | h2
    · have := hρ y hy; nlinarith
    · exact Or.inl h2
    · exact Or.inr h2
  have hturn_ext : ∀ y ∈ leaf V s t₀,
      ((∀ y' ∈ leaf V s t₀, ‖rotationField o e y'‖ ^ 2 ≤ ‖rotationField o e y‖ ^ 2) ∨
        (∀ y' ∈ leaf V s t₀, ‖rotationField o e y‖ ^ 2 ≤ ‖rotationField o e y'‖ ^ 2)) →
      ‖rotationField o e y‖ ^ 2 = a ∨ ‖rotationField o e y‖ ^ 2 = b := by
    intro y hy hext
    apply hturn_root y hy
    rw [hG y hy, inner_smul_left]
    simp [turn_of_extr hV hs hreg hX he hy (hRne y hy) hext]
  have hxc : Continuous (fun y => ‖rotationField o e y‖ ^ 2) :=
    (contDiff_rotationField o e).continuous.norm.pow 2
  obtain ⟨ym, hym, hmin⟩ := hcpt.exists_isMinOn hne hxc.continuousOn
  obtain ⟨yM, hyM, hmax⟩ := hcpt.exists_isMaxOn hne hxc.continuousOn
  have hm1 := hturn_ext ym hym (Or.inr fun y' hy' => hmin hy')
  have hM1 := hturn_ext yM hyM (Or.inl fun y' hy' => hmax hy')
  have hmM : ‖rotationField o e ym‖ ^ 2 ≠ ‖rotationField o e yM‖ ^ 2 := by
    intro heq
    apply x_not_const (o := o) hV hs hreg hX hcpt he hRne (‖rotationField o e ym‖ ^ 2)
    intro y hy
    have h1 : ‖rotationField o e ym‖ ^ 2 ≤ ‖rotationField o e y‖ ^ 2 := hmin hy
    have h2 : ‖rotationField o e y‖ ^ 2 ≤ ‖rotationField o e yM‖ ^ 2 := hmax hy
    linarith
  have hab : a < b := by linarith
  have hmle : ‖rotationField o e ym‖ ^ 2 ≤ ‖rotationField o e yM‖ ^ 2 := hmin hyM
  have hma : ‖rotationField o e ym‖ ^ 2 = a := by
    rcases hm1 with h1 | h1
    · exact h1
    · rcases hM1 with h2 | h2
      · exfalso; linarith
      · exact absurd (h1.trans h2.symm) hmM
  have hMb : ‖rotationField o e yM‖ ^ 2 = b := by
    rcases hM1 with h2 | h2
    · rcases hm1 with h1 | h1
      · exact absurd (h1.trans h2.symm) hmM
      · exfalso; linarith
    · exact h2
  have himage : (fun y => ‖rotationField o e y‖ ^ 2) '' leaf V s t₀ = Set.Icc a b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩; exact hxab y hy
    · have hpc := (hconn.image _ hxc.continuousOn).isPreconnected
      have := hpc.Icc_subset (mem_image_of_mem _ hym) (mem_image_of_mem _ hyM)
      rwa [hma, hMb] at this
  -- conclusion
  refine ⟨w t₀, P, A t₀, F₀, K, hw, hP, hA0, hF₀, h7, ?_⟩
  intro c
  refine ⟨fun y hy => ⟨hρ y hy, hG y hy, hH y hy, hA y hy, hFS y hy, hGρ y hy, hGz y hy⟩,
    x₀, a, b, hx₀, ha, haK, hKb, haF, hroots, hsimple, himage, fun y hy => ⟨?_, fun h0 => ?_⟩,
    meridian_two_graphs h hm hj (w t₀) P (A t₀) F₀ K hw hP hA0 hF₀ hG hH hA hFS
      hGρ hGz x₀ a b hx₀ ha hab hroots (fun r hr => hsign r hr)
      (fun r h1 h2 => hpos r h1 h2) hsimple hda hdb himage⟩
  · constructor
    · exact hturn_root y hy
    · intro hxy
      have h1 := hGz y hy
      have h2 : ‖rotationField o e y‖ ^ 2 * F₀ - A t₀ ^ 2 -
          ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2 = 0 :=
        (hroots _).2 (Or.inr hxy)
      rw [h2] at h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  · have hT := turn_second_derivative h hm hj P (A t₀) F₀ K hH hA hFS hGρ
      (fun y hy => by rw [hG y hy]; exact smul_ne_zero hw (hreg y hy.1)) y hy h0
    refine ⟨hT, ?_⟩
    rw [hT]
    have hroot : ‖rotationField o e y‖ ^ 2 * F₀ - A t₀ ^ 2 -
        ‖rotationField o e y‖ ^ 2 * (K - P * ‖rotationField o e y‖ ^ 2 / 2) ^ 2 = 0 := by
      rw [← hGz y hy, h0]; ring
    have hd := hsimple _ hroot
    have hq : 0 < ‖rotationField o e y‖ ^ 2 * F₀ - A t₀ ^ 2 := by
      have := (hxab y hy).1
      nlinarith
    exact div_ne_zero (mul_ne_zero (hρ y hy).ne' hd) hq.ne'

end QS.IsodynamicJoin

public theorem QS.IsodynamicJoinGeometry.proof : QS.IsodynamicJoinGeometry :=
  QS.IsodynamicJoin.main
