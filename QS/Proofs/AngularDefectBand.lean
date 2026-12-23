module

public import QS.Defs.ActionAverage
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.PeriodicMean
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AngularDefectCurrent
import QS.Lib.LevelDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The angular defect on a regular band.

The pointwise Cartan identity `ℒ_K B♭ = dA + (A/F) dp + λ dΨ`, its orbit average, the defect
`h = λ̄ - λ`, the weighted potential `r_h` and their identities on a regular band with a given
regular angular action. -/

public section

namespace QS

open scoped ContDiff

/-- Cartan's formula `ℒ_K B♭ = dA + (A/F) dp + λ dΨ` at one point, from force balance,
`K p = 0` and `∇Ψ = B × K`. -/
theorem lieMagneticForm_eq_cartan {B K : E3 → E3} {p Ψ : E3 → ℝ} {z : E3}
    (hBd : DifferentiableAt ℝ B z) (hKd : DifferentiableAt ℝ K z) (hBz : B z ≠ 0)
    (hbal : cross (curl B z) (B z) = gradient p z) (hKp : fderiv ℝ p z (K z) = 0)
    (hΨ : gradient Ψ z = cross (B z) (K z)) (w : E3) :
    lieMagneticForm B K z w = fderiv ℝ (angularPairing B K) z w +
      (angularPairing B K z / strengthSq B z) * fderiv ℝ p z w +
      parallelCurrentCoeff B z * fderiv ℝ Ψ z w := by
  have hA : fderiv ℝ (angularPairing B K) z w =
      inner ℝ (B z) (fderiv ℝ K z w) + inner ℝ (fderiv ℝ B z w) (K z) :=
    fderiv_inner_apply ℝ hBd hKd w
  have hcurl := inner_fderiv_sub_inner_fderiv B z (K z) w
  have key := congrArg (fun v => inner ℝ v w) (norm_sq_smul_cross_eq (curl B z) (B z) (K z))
  simp only [real_inner_smul_left, inner_add_left, inner_sub_left] at key
  rw [hbal] at key
  have hpK : inner ℝ (gradient p z) (K z) = 0 := by rw [← fderiv_eq_inner_gradient]; exact hKp
  rw [hpK, zero_mul, sub_zero] at key
  have hF : 0 < ‖B z‖ ^ 2 := by have := norm_pos_iff.2 hBz; positivity
  have hC : inner ℝ (cross (curl B z) (K z)) w =
      (inner ℝ (B z) (K z) / ‖B z‖ ^ 2) * inner ℝ (gradient p z) w +
        (inner ℝ (curl B z) (B z) / ‖B z‖ ^ 2) * inner ℝ (cross (B z) (K z)) w := by
    field_simp
    linarith
  rw [hA, fderiv_eq_inner_gradient p, fderiv_eq_inner_gradient Ψ, hΨ]
  unfold lieMagneticForm angularPairing parallelCurrentCoeff strengthSq
  linarith

/-! ### A regular band with a regular angular action -/

section Band

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {x : E3}

/-- A function constant along one orbit has zero derivative along the generator there. -/
theorem IsFreeCircleAction.fderiv_generator_eq_zero (hΦ : IsFreeCircleAction V Φ K)
    (hx : x ∈ V) {f : E3 → ℝ} (hf : DifferentiableAt ℝ f x) (hinv : ∀ v, f (Φ v x) = f x) :
    fderiv ℝ f x (K x) = 0 := by
  have h := hΦ.hasDerivAt_comp hx (t := 0) (f := f) (by rwa [hΦ.zero x hx])
  have hc : (fun t => f (Φ t x)) = fun _ => f x := funext hinv
  rw [hc, hΦ.zero x hx] at h
  exact h.unique (hasDerivAt_const 0 (f x))

theorem label_mem (hB : IsRegularBand V B p s I) (hx : x ∈ V) : s x ∈ I :=
  hB.label.image_eq ▸ Set.mem_image_of_mem s hx

theorem pressure_comp (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (v : ℝ) : p (Φ v x) = p x :=
  hB.label.pressure (s x) (label_mem hB hx) _ ⟨hR.action.mem hx v, hR.label_invariant x hx v⟩
    _ ⟨hx, rfl⟩

theorem pairing_comp (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (v : ℝ) :
    angularPairing B K (Φ v x) = angularPairing B K x := by
  rw [hR.pairing _ (hR.action.mem hx v), hR.pairing x hx, hR.label_invariant x hx v]

theorem primitive_comp (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (v : ℝ) :
    Ψ (Φ v x) = Ψ x := by
  obtain ⟨ψ, -, -, hψ⟩ := hR.radial
  rw [hψ _ (hR.action.mem hx v), hψ x hx, hR.label_invariant x hx v]

theorem pressure_deriv_generator (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) : fderiv ℝ p x (K x) = 0 :=
  hR.action.fderiv_generator_eq_zero hx (hB.equilibrium.differentiableAt_pressure hx)
    (pressure_comp hB hR hx)

/-- Cartan's formula at every point of the band. -/
theorem lie_cartan_of_band (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (w : E3) :
    lieMagneticForm B K x w = fderiv ℝ (angularPairing B K) x w +
      (angularPairing B K x / strengthSq B x) * fderiv ℝ p x w +
      parallelCurrentCoeff B x * fderiv ℝ Ψ x w :=
  lieMagneticForm_eq_cartan (hB.equilibrium.differentiableAt_field hx)
    (hR.action.differentiableAt_generator hB.label.isOpen hx) (hB.equilibrium.nonzero x hx)
    (hB.equilibrium.balance x hx) (pressure_deriv_generator hB hR hx)
    (hR.primitive.gradient_eq x hx) w

/-- Cartan's formula transported along an orbit: the invariant terms come back to `x`. -/
theorem lie_cartan_orbit (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (w : E3) (t : ℝ) :
    lieMagneticForm B K (Φ t x) (fderiv ℝ (Φ t) x w) = fderiv ℝ (angularPairing B K) x w +
      (angularPairing B K x / strengthSq B x) * fderiv ℝ p x w +
      parallelCurrentCoeff B (Φ t x) * fderiv ℝ Ψ x w := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hz := hΦ.mem hx t
  rw [lie_cartan_of_band hB hR hz]
  have hAd : DifferentiableAt ℝ (angularPairing B K) (Φ t x) :=
    differentiableAt_of_contDiffOn (contDiffOn_angularPairing hB.equilibrium.field_smooth
      hΦ.generator_smooth) hV hz
  have hΨd : DifferentiableAt ℝ Ψ (Φ t x) :=
    differentiableAt_of_contDiffOn hR.primitive.smooth hV hz
  rw [hΦ.fderiv_invariant hV (fun y hy => pairing_comp hR hy t) hx hAd,
    hΦ.fderiv_invariant hV (fun y hy => pressure_comp hB hR hy t) hx
      (hB.equilibrium.differentiableAt_pressure hz),
    hΦ.fderiv_invariant hV (fun y hy => primitive_comp hR hy t) hx hΨd,
    pairing_comp hR hx t, hR.strength_invariant x hx t]

/-- The orbit average of Cartan's formula: `dA + (A/F) dp + λ̄ dΨ = 0`. -/
theorem averaged_of_band (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (w : E3) :
    fderiv ℝ (angularPairing B K) x w + (angularPairing B K x / strengthSq B x) * fderiv ℝ p x w +
      actionMean Φ (parallelCurrentCoeff B) x * fderiv ℝ Ψ x w = 0 := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  set c1 := fderiv ℝ (angularPairing B K) x w +
    (angularPairing B K x / strengthSq B x) * fderiv ℝ p x w with hc1
  set c2 := fderiv ℝ Ψ x w with hc2
  set g : ℝ → ℝ := fun t => parallelCurrentCoeff B (Φ t x) with hg_def
  have hg : Continuous g := hΦ.continuous_comp hx hE.contDiffOn_parallelCurrentCoeff.continuousOn
  have hderiv : ∀ t, HasDerivAt (fun t => inner ℝ (B (Φ t x)) (fderiv ℝ (Φ t) x w))
      (c1 + g t * c2) t := by
    intro t
    have h := hΦ.hasDerivAt_pullback_form hV hE.field_smooth hx w t
    rw [lie_cartan_orbit hB hR hx w t] at h
    exact h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((continuous_const.add (hg.mul continuous_const)).intervalIntegrable 0 (2 * Real.pi))
  have hgi : IntervalIntegrable (fun t => g t * c2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg.mul continuous_const).intervalIntegrable _ _
  rw [hΦ.period hx, hΦ.fderiv_period hV hx, hΦ.zero x hx, hΦ.fderiv_zero hV hx, sub_self,
    intervalIntegral.integral_add intervalIntegrable_const hgi,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const] at hFTC
  have hmean : actionMean Φ (parallelCurrentCoeff B) x =
      (∫ t in (0 : ℝ)..2 * Real.pi, g t) / (2 * Real.pi) := rfl
  rw [hmean]
  simp only [sub_zero, smul_eq_mul] at hFTC
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  field_simp
  linarith

theorem currentDefect_eq (x : E3) :
    currentDefect B Φ x = actionMean Φ (parallelCurrentCoeff B) x - parallelCurrentCoeff B x :=
  rfl

/-- `ℒ_K B♭ = -h dΨ`. -/
theorem lie_eq_of_band (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (w : E3) :
    lieMagneticForm B K x w = -currentDefect B Φ x * fderiv ℝ Ψ x w := by
  rw [lie_cartan_of_band hB hR hx w, currentDefect_eq]
  have := averaged_of_band hB hR hx w
  linear_combination this

theorem contDiffOn_currentDefect {U : Set E3} {p : E3 → ℝ} (hE : IsEquilibrium U B p)
    (hΦ : IsFreeCircleAction U Φ K) : ContDiffOn ℝ ∞ (currentDefect B Φ) U :=
  (hΦ.contDiffOn_actionMean hE.isOpen hE.contDiffOn_parallelCurrentCoeff).sub
    hE.contDiffOn_parallelCurrentCoeff

theorem contDiffOn_defectPotential {U : Set E3} {p : E3 → ℝ} (hE : IsEquilibrium U B p)
    (hΦ : IsFreeCircleAction U Φ K) : ContDiffOn ℝ ∞ (defectPotential B Φ) U :=
  hΦ.contDiffOn_defectWeighted hE.isOpen (contDiffOn_currentDefect hE hΦ)

/-- The defect has zero orbit mean, on any open set with a free action. -/
theorem defect_mean_of_action {U : Set E3} {p : E3 → ℝ} (hE : IsEquilibrium U B p)
    (hΦ : IsFreeCircleAction U Φ K) (hx : x ∈ U) :
    actionMean Φ (currentDefect B Φ) x = 0 := by
  have hg : Continuous fun t => parallelCurrentCoeff B (Φ t x) :=
    hΦ.continuous_comp hx hE.contDiffOn_parallelCurrentCoeff.continuousOn
  have h1 : ∀ v, currentDefect B Φ (Φ v x) =
      actionMean Φ (parallelCurrentCoeff B) x - parallelCurrentCoeff B (Φ v x) := fun v => by
    rw [currentDefect_eq, hΦ.actionMean_comp hx]
  unfold actionMean at h1 ⊢
  simp_rw [h1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring

/-- The fluctuation `B♭ - mean = r_h dΨ`. -/
theorem fluctuation_of_band (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (w : E3) :
    inner ℝ (B x) w - meanMagneticForm B Φ x w = defectPotential B Φ x * fderiv ℝ Ψ x w := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  set hh : ℝ → ℝ := fun t => currentDefect B Φ (Φ t x) with hhh
  have hhc : Continuous hh := hΦ.continuous_comp hx (contDiffOn_currentDefect hE hΦ).continuousOn
  have hderiv : ∀ t, HasDerivAt (fun t => inner ℝ (B (Φ t x)) (fderiv ℝ (Φ t) x w))
      (-fderiv ℝ Ψ x w * hh t) t := by
    intro t
    have h := hΦ.hasDerivAt_pullback_form hV hE.field_smooth hx w t
    have hz := hΦ.mem hx t
    rw [lie_eq_of_band hB hR hz, hΦ.fderiv_invariant hV (fun y hy => primitive_comp hR hy t) hx
      (differentiableAt_of_contDiffOn hR.primitive.smooth hV hz)] at h
    convert h using 1; ring
  have hT : (fun t => inner ℝ (B (Φ t x)) (fderiv ℝ (Φ t) x w)) (2 * Real.pi) =
      (fun t => inner ℝ (B (Φ t x)) (fderiv ℝ (Φ t) x w)) 0 := by
    dsimp only
    rw [hΦ.period hx, hΦ.fderiv_period hV hx, hΦ.zero x hx, hΦ.fderiv_zero hV hx]
  have hI := integral_eq_of_hasDerivAt_period hderiv hhc hT
  rw [hΦ.zero x hx, hΦ.fderiv_zero hV hx] at hI
  have hm : meanMagneticForm B Φ x w =
      (∫ t in (0 : ℝ)..2 * Real.pi, inner ℝ (B (Φ t x)) (fderiv ℝ (Φ t) x w)) /
        (2 * Real.pi) := rfl
  have hr : defectPotential B Φ x = -(∫ t in (0 : ℝ)..2 * Real.pi, t * hh t) / (2 * Real.pi) :=
    rfl
  rw [hm, hr, hI]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring

/-- `K r_h = -h`, on any open set with a free action where the defect has zero mean. -/
theorem potential_deriv_of_action {U : Set E3} {p : E3 → ℝ} (hE : IsEquilibrium U B p)
    (hΦ : IsFreeCircleAction U Φ K) (hx : x ∈ U) :
    fderiv ℝ (defectPotential B Φ) x (K x) = -currentDefect B Φ x := by
  have hU := hE.isOpen
  set hh : ℝ → ℝ := fun t => currentDefect B Φ (Φ t x) with hhh
  have hhc : Continuous hh := hΦ.continuous_comp hx (contDiffOn_currentDefect hE hΦ).continuousOn
  have hmean : ∫ u in (0 : ℝ)..2 * Real.pi, hh u = 0 := by
    have := defect_mean_of_action hE hΦ hx
    unfold actionMean at this
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simpa [hpi] using this
  have hW := hasDerivAt_weighted_shift hhc (hΦ.periodic_comp hx _) hmean 0
  have hR : (fun t => defectPotential B Φ (Φ t x)) =
      fun t => -(∫ v in (0 : ℝ)..2 * Real.pi, v * hh (v + t)) / (2 * Real.pi) := by
    funext t
    have : ∀ v, currentDefect B Φ (Φ v (Φ t x)) = hh (v + t) := fun v => by
      simp only [hhh, hΦ.comp_apply hx]
    simp only [defectPotential, this]
  have h1 : HasDerivAt (fun t => defectPotential B Φ (Φ t x))
      (-(2 * Real.pi * hh 0) / (2 * Real.pi)) 0 := by
    rw [hR]; exact hW.neg.div_const _
  have hd0 : DifferentiableAt ℝ (defectPotential B Φ) (Φ 0 x) := by
    rw [hΦ.zero x hx]
    exact differentiableAt_of_contDiffOn (contDiffOn_defectPotential hE hΦ) hU hx
  have h2 := hΦ.hasDerivAt_comp hx (t := 0) (f := defectPotential B Φ) hd0
  rw [hΦ.zero x hx] at h2
  rw [h2.unique h1]
  simp only [hhh, hΦ.zero x hx]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- `r̄_h = 0`. -/
theorem potential_mean_of_action {U : Set E3} {p : E3 → ℝ} (hE : IsEquilibrium U B p)
    (hΦ : IsFreeCircleAction U Φ K) (hx : x ∈ U) :
    actionMean Φ (defectPotential B Φ) x = 0 := by
  have hU := hE.isOpen
  set hh : ℝ → ℝ := fun t => currentDefect B Φ (Φ t x) with hhh
  have hhc : Continuous hh := hΦ.continuous_comp hx (contDiffOn_currentDefect hE hΦ).continuousOn
  have hderiv : ∀ t, HasDerivAt (fun t => defectPotential B Φ (Φ t x)) (-1 * hh t) t := by
    intro t
    have hz := hΦ.mem hx t
    have h := hΦ.hasDerivAt_comp hx (t := t) (f := defectPotential B Φ)
      (differentiableAt_of_contDiffOn (contDiffOn_defectPotential hE hΦ) hU hz)
    rw [potential_deriv_of_action hE hΦ hz] at h
    convert h using 1; simp [hhh]
  have hT : (fun t => defectPotential B Φ (Φ t x)) (2 * Real.pi) =
      (fun t => defectPotential B Φ (Φ t x)) 0 := by
    dsimp only; rw [hΦ.period hx, hΦ.zero x hx]
  have hI := integral_eq_of_hasDerivAt_period hderiv hhc hT
  rw [hΦ.zero x hx] at hI
  have hr : defectPotential B Φ x = -(∫ t in (0 : ℝ)..2 * Real.pi, t * hh t) / (2 * Real.pi) :=
    rfl
  unfold actionMean
  rw [hI, hr]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring

theorem fderiv_primitive_eq (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V)
    (w : E3) : fderiv ℝ Ψ x w = a (s x) * fderiv ℝ s x w := by
  rw [fderiv_eq_inner_gradient, fderiv_eq_inner_gradient s, hR.speed x hx, real_inner_smul_left]

/-- `dA = A'(s) ds` on the band. -/
theorem fderiv_pairing_eq (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) {y : E3} (hy : y ∈ V) (w : E3) :
    fderiv ℝ (angularPairing B K) y w = deriv A (s y) * fderiv ℝ s y w := by
  have hV := hB.label.isOpen
  have hev : angularPairing B K =ᶠ[nhds y] A ∘ s :=
    Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => hR.pairing z hz
  have hAd : DifferentiableAt ℝ A (s y) :=
    differentiableAt_of_contDiffOn hR.pairing_smooth hB.label.interval_open (label_mem hB hy)
  have hsd : DifferentiableAt ℝ s y := differentiableAt_of_contDiffOn hB.label.smooth hV hy
  rw [hev.fderiv_eq, fderiv_comp y hAd hsd, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv,
    smul_eq_mul]
  ring

theorem pressure_level_const (hB : IsRegularBand V B p s I) :
    ∀ y ∈ V, ∀ z ∈ V, s y = s z → p y = p z := fun y hy z hz hyz =>
  hB.label.pressure (s y) (label_mem hB hy) y ⟨hy, rfl⟩ z ⟨hz, hyz.symm⟩

/-- Two points of one leaf with different strengths, from the nonconstant primitive phase. -/
theorem exists_two_strengths (hL : HasAngularLeaves V B s I) {t : ℝ} (ht : t ∈ I) :
    ∃ y₁ ∈ V, s y₁ = t ∧ ∃ y₂ ∈ V, s y₂ = t ∧ strengthSq B y₁ ≠ strengthSq B y₂ := by
  obtain ⟨X, M, N, b, hX, hcop, -, ⟨u, v, huv⟩, hb⟩ := hL t ht
  have hphase : ∀ r : ℝ, ∃ q : ℝ × ℝ, (M : ℝ) * q.1 - (N : ℝ) * q.2 = r := by
    intro r
    by_cases hM : M = 0
    · have hN : (N : ℝ) ≠ 0 := by
        intro h
        have hN0 : N = 0 := by exact_mod_cast h
        rw [hM, hN0] at hcop
        simp at hcop
      refine ⟨(0, -r / N), ?_⟩
      rw [hM]; push_cast; field_simp; ring
    · have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      refine ⟨(r / M, 0), ?_⟩
      rw [mul_zero, sub_zero]; field_simp
  obtain ⟨qu, hqu⟩ := hphase u
  obtain ⟨qv, hqv⟩ := hphase v
  have hmem : ∀ q, X q ∈ leaf V s t := fun q => hX.range_eq ▸ Set.mem_range_self q
  refine ⟨X qu, (hmem qu).1, (hmem qu).2, X qv, (hmem qv).1, (hmem qv).2, fun hF => huv ?_⟩
  have h1 := hb qu
  have h2 := hb qv
  rw [hqu] at h1
  rw [hqv] at h2
  rw [← h1, ← h2]
  unfold strengthSq at hF
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hF

theorem gradient_eq_zero_of_fderiv {f : E3 → ℝ} {y : E3} (h : fderiv ℝ f y = 0) :
    gradient f y = 0 := by
  simp [gradient, h]

/-- Zero speed: `dA = dp = 0` and `h = 0` at a point of a leaf with `a = 0`. -/
theorem zero_speed_of_band (hB : IsRegularBand V B p s I) (hL : HasAngularLeaves V B s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) (ha : a (s x) = 0) :
    fderiv ℝ (angularPairing B K) x = 0 ∧ fderiv ℝ p x = 0 ∧ currentDefect B Φ x = 0 := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  have ht : s x ∈ I := label_mem hB hx
  have hA0 : A (s x) ≠ 0 := (hR.no_common_zero _ ht).resolve_right (not_not.2 ha)
  have hleaf : ∀ y ∈ V, s y = s x → ∀ w, deriv A (s x) * fderiv ℝ s y w +
      (A (s x) / strengthSq B y) * fderiv ℝ p y w = 0 := by
    intro y hy hyt w
    have h := averaged_of_band hB hR hy w
    rw [fderiv_primitive_eq hR hy, fderiv_pairing_eq hB hR hy, hR.pairing y hy, hyt, ha,
      zero_mul, mul_zero, add_zero] at h
    exact h
  have hP : ∀ y ∈ V, s y = s x → deriv A (s x) + (A (s x) / strengthSq B y) *
      (fderiv ℝ p y (gradient s y) / ‖gradient s y‖ ^ 2) = 0 := by
    intro y hy hyt
    have h := hleaf y hy hyt (gradient s y)
    rw [fderiv_eq_inner_gradient s, real_inner_self_eq_norm_sq] at h
    have hn : ‖gradient s y‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.2 (hB.label.regular y hy); positivity
    have hFy := (hE.strengthSq_pos hy).ne'
    have e : deriv A (s x) + A (s x) / strengthSq B y *
        (fderiv ℝ p y (gradient s y) / ‖gradient s y‖ ^ 2) =
        (deriv A (s x) * ‖gradient s y‖ ^ 2 + A (s x) / strengthSq B y *
          fderiv ℝ p y (gradient s y)) / ‖gradient s y‖ ^ 2 := by
      rw [add_div, mul_div_cancel_right₀ _ hn, mul_div_assoc]
    rw [e, h, zero_div]
  obtain ⟨y₁, hy₁, hy₁t, y₂, hy₂, hy₂t, hF12⟩ := exists_two_strengths hL ht
  have hPeq := level_deriv_eq hV hB.label.smooth hB.label.regular
    (fun y hy => hE.differentiableAt_pressure hy) (pressure_level_const hB) hy₁ hy₂
    (hy₁t.trans hy₂t.symm)
  set P := fderiv ℝ p y₁ (gradient s y₁) / ‖gradient s y₁‖ ^ 2 with hPdef
  have e1 := hP y₁ hy₁ hy₁t
  rw [← hPdef] at e1
  have e2 := hP y₂ hy₂ hy₂t
  rw [← hPeq] at e2
  have hF1 := hE.strengthSq_pos hy₁
  have hF2 := hE.strengthSq_pos hy₂
  have hP0 : P = 0 := by
    by_contra hne
    apply hF12
    have h3 : A (s x) / strengthSq B y₁ * P = A (s x) / strengthSq B y₂ * P := by linarith
    have h4 : A (s x) / strengthSq B y₁ = A (s x) / strengthSq B y₂ := mul_right_cancel₀ hne h3
    rw [div_eq_div_iff hF1.ne' hF2.ne'] at h4
    exact (mul_left_cancel₀ hA0 h4).symm
  have hA' : deriv A (s x) = 0 := by rw [hP0, mul_zero, add_zero] at e1; exact e1
  have hdp0 : ∀ y ∈ V, s y = s x → fderiv ℝ p y = 0 := by
    intro y hy hyt
    ext w
    have h := hleaf y hy hyt w
    rw [hA', zero_mul, zero_add] at h
    have hne : A (s x) / strengthSq B y ≠ 0 := div_ne_zero hA0 (hE.strengthSq_pos hy).ne'
    simpa using (mul_eq_zero.1 h).resolve_left hne
  have hdA0 : fderiv ℝ (angularPairing B K) x = 0 := by
    ext w; simp [fderiv_pairing_eq hB hR hx, hA']
  refine ⟨hdA0, hdp0 x hx rfl, ?_⟩
  have hBlam : ∀ y ∈ V, s y = s x → fderiv ℝ (parallelCurrentCoeff B) y (B y) = 0 := by
    intro y hy hyt
    rw [hE.fderiv_parallelCurrentCoeff hy, gradient_eq_zero_of_fderiv (hdp0 y hy hyt),
      cross_zero_right, map_zero, zero_div]
  have hKB : ∀ y ∈ V, s y = s x → K y = (A (s x) / strengthSq B y) • B y := by
    intro y hy hyt
    have hd := hR.decomposition y hy
    rw [hyt, ha, zero_smul, add_zero] at hd
    have hFy := (hE.strengthSq_pos hy).ne'
    rw [div_eq_inv_mul, mul_smul, ← hd, smul_smul, inv_mul_cancel₀ hFy, one_smul]
  have hderiv : ∀ v, HasDerivAt (fun v => parallelCurrentCoeff B (Φ v x)) 0 v := by
    intro v
    have hz := hΦ.mem hx v
    have hzt : s (Φ v x) = s x := hR.label_invariant x hx v
    have h := hΦ.hasDerivAt_comp hx
      (differentiableAt_of_contDiffOn hE.contDiffOn_parallelCurrentCoeff hV hz)
    rw [hKB _ hz hzt, map_smul, hBlam _ hz hzt, smul_zero] at h
    exact h
  have horb : ∀ v, parallelCurrentCoeff B (Φ v x) = parallelCurrentCoeff B x := by
    intro v
    have := is_const_of_deriv_eq_zero (fun v => (hderiv v).differentiableAt)
      (fun v => (hderiv v).deriv) v 0
    rw [this, hΦ.zero x hx]
  rw [currentDefect_eq, IsFreeCircleAction.actionMean_of_orbit _ horb, sub_self]

/-- Off zero speed, `B λ = P A (B F) / (a F²)` with `P = dp(∇s)/|∇s|²`. -/
theorem fderiv_parallelCurrentCoeff_regular (hB : IsRegularBand V B p s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) {y : E3} (hy : y ∈ V) (ha : a (s y) ≠ 0) :
    fderiv ℝ (parallelCurrentCoeff B) y (B y) =
      (fderiv ℝ p y (gradient s y) / ‖gradient s y‖ ^ 2) * angularPairing B K y *
        fderiv ℝ (strengthSq B) y (B y) / (a (s y) * strengthSq B y ^ 2) := by
  have hE := hB.equilibrium
  set n := gradient s y with hn
  set P := fderiv ℝ p y n / ‖n‖ ^ 2 with hP
  have hn0 : ‖n‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 (hB.label.regular y hy); positivity
  have hBK : cross (B y) (K y) = a (s y) • n := by
    rw [← hR.primitive.gradient_eq y hy, hR.speed y hy]
  have hpB : inner ℝ (gradient p y) (B y) = 0 := by
    rw [← hE.balance y hy]; exact inner_cross_self_right _ _
  have hpK : inner ℝ (gradient p y) (K y) = 0 := by
    rw [← fderiv_eq_inner_gradient]; exact pressure_deriv_generator hB hR hy
  have h' : (a (s y) ^ 2 * ‖n‖ ^ 2) • gradient p y =
      inner ℝ (gradient p y) (a (s y) • n) • (a (s y) • n) := by
    have h := smul_of_inner_eq_zero hpB hpK
    rwa [hBK, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have hne : a (s y) ^ 2 * ‖n‖ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hn0
  have hgp : gradient p y = P • n := by
    calc gradient p y = (a (s y) ^ 2 * ‖n‖ ^ 2)⁻¹ • ((a (s y) ^ 2 * ‖n‖ ^ 2) • gradient p y) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = P • n := by
          rw [h', real_inner_smul_right, smul_smul, smul_smul, hP, fderiv_eq_inner_gradient]
          congr 1
          field_simp
  have hcr : a (s y) • cross (B y) n = angularPairing B K y • B y - strengthSq B y • K y := by
    have hd := hR.decomposition y hy
    rw [hR.pairing y hy, hd, cross_swap (B y) n, smul_neg]
    abel
  have hX : fderiv ℝ (strengthSq B) y (cross (B y) n) =
      angularPairing B K y * fderiv ℝ (strengthSq B) y (B y) / a (s y) := by
    have h1 := congrArg (fderiv ℝ (strengthSq B) y) hcr
    rw [map_smul, map_sub, map_smul, map_smul, hR.strength_deriv y hy, smul_zero, sub_zero,
      smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linarith
  rw [hE.fderiv_parallelCurrentCoeff hy, hgp, cross_smul_right, map_smul, smul_eq_mul, hX]
  have hF := (hE.strengthSq_pos hy).ne'
  field_simp

/-- `B λ` is constant along the orbits of the action. -/
theorem fderiv_parallelCurrentCoeff_comp (hB : IsRegularBand V B p s I)
    (hL : HasAngularLeaves V B s I) (hR : IsRegularAngularAction V B s I Φ K Ψ A a) {y : E3}
    (hy : y ∈ V) (v : ℝ) :
    fderiv ℝ (parallelCurrentCoeff B) (Φ v y) (B (Φ v y)) =
      fderiv ℝ (parallelCurrentCoeff B) y (B y) := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  have hz := hΦ.mem hy v
  have hzt : s (Φ v y) = s y := hR.label_invariant y hy v
  by_cases ha : a (s y) = 0
  · have h0 : ∀ z ∈ V, s z = s y → fderiv ℝ (parallelCurrentCoeff B) z (B z) = 0 := by
      intro z hz' hzt'
      have hdp := (zero_speed_of_band hB hL hR hz' (by rw [hzt']; exact ha)).2.1
      rw [hE.fderiv_parallelCurrentCoeff hz', gradient_eq_zero_of_fderiv hdp, cross_zero_right,
        map_zero, zero_div]
    rw [h0 _ hz hzt, h0 y hy rfl]
  · have ha' : a (s (Φ v y)) ≠ 0 := by rwa [hzt]
    rw [fderiv_parallelCurrentCoeff_regular hB hR hz ha',
      fderiv_parallelCurrentCoeff_regular hB hR hy ha]
    have hPeq := level_deriv_eq hV hB.label.smooth hB.label.regular
      (fun y hy => hE.differentiableAt_pressure hy) (pressure_level_const hB) hz hy hzt
    have hFd : DifferentiableAt ℝ (strengthSq B) (Φ v y) :=
      differentiableAt_of_contDiffOn hE.contDiffOn_strengthSq hV hz
    have hBF : fderiv ℝ (strengthSq B) (Φ v y) (B (Φ v y)) =
        fderiv ℝ (strengthSq B) y (B y) := by
      rw [← hR.field_invariant y hy v]
      exact hΦ.fderiv_invariant hV (fun z hz => hR.strength_invariant z hz v) hy hFd (B y)
    rw [hPeq, pairing_comp hR hy v, hzt, hR.strength_invariant y hy v, hBF]

/-- `B h = 0` on the band. -/
theorem defect_transport_of_band (hB : IsRegularBand V B p s I) (hL : HasAngularLeaves V B s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) (hx : x ∈ V) :
    fderiv ℝ (currentDefect B Φ) x (B x) = 0 := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  have hlam := hE.contDiffOn_parallelCurrentCoeff
  have hmean : fderiv ℝ (actionMean Φ (parallelCurrentCoeff B)) x (B x) =
      fderiv ℝ (parallelCurrentCoeff B) x (B x) := by
    rw [hΦ.fderiv_actionMean hV hlam hx]
    have : ∀ v, fderiv ℝ (parallelCurrentCoeff B) (Φ v x) (fderiv ℝ (Φ v) x (B x)) =
        fderiv ℝ (parallelCurrentCoeff B) x (B x) := fun v => by
      rw [hR.field_invariant x hx v, fderiv_parallelCurrentCoeff_comp hB hL hR hx v]
    simp_rw [this]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  have dm := differentiableAt_of_contDiffOn (hΦ.contDiffOn_actionMean hV hlam) hV hx
  have dl := differentiableAt_of_contDiffOn hlam hV hx
  have : currentDefect B Φ = fun y =>
      actionMean Φ (parallelCurrentCoeff B) y - parallelCurrentCoeff B y := rfl
  rw [this, fderiv_fun_sub dm dl, sub_apply, hmean, sub_self]

/-- `B r_h = 0` wherever `B h = 0` along the orbit and the action preserves `B`. -/
theorem potential_transport_of_action {U : Set E3} {p : E3 → ℝ} (hE : IsEquilibrium U B p)
    (hΦ : IsFreeCircleAction U Φ K)
    (hfield : ∀ y ∈ U, ∀ v : ℝ, fderiv ℝ (Φ v) y (B y) = B (Φ v y))
    (htr : ∀ y ∈ U, fderiv ℝ (currentDefect B Φ) y (B y) = 0) (hx : x ∈ U) :
    fderiv ℝ (defectPotential B Φ) x (B x) = 0 := by
  have hU := hE.isOpen
  have : defectPotential B Φ = fun y =>
      -(∫ v in (0 : ℝ)..2 * Real.pi, v * currentDefect B Φ (Φ v y)) / (2 * Real.pi) := rfl
  rw [this, hΦ.fderiv_defectWeighted hU (contDiffOn_currentDefect hE hΦ) hx]
  have h0 : ∀ v, v * fderiv ℝ (currentDefect B Φ) (Φ v x) (fderiv ℝ (Φ v) x (B x)) = 0 := by
    intro v; rw [hfield x hx v, htr _ (hΦ.mem hx v), mul_zero]
  simp [h0]

/-- The angular defect identities on a regular band. -/
theorem regularDefect_of_band (hB : IsRegularBand V B p s I) (hL : HasAngularLeaves V B s I)
    (hR : IsRegularAngularAction V B s I Φ K Ψ A a) : HasRegularDefect V B p s Φ K Ψ a := by
  have hV := hB.label.isOpen
  have hΦ := hR.action
  have hE := hB.equilibrium
  have hdef := contDiffOn_currentDefect hE hΦ
  have hs : ContDiffOn ℝ ∞ (fun y => a (s y)) V :=
    hR.speed_smooth.comp hB.label.smooth fun y hy => label_mem hB hy
  have htr := fun y (hy : y ∈ V) => defect_transport_of_band hB hL hR hy
  refine
    { identities :=
        { mean_smooth := hΦ.contDiffOn_actionMean hV hE.contDiffOn_parallelCurrentCoeff
          mean_form_smooth := hΦ.contDiffOn_meanMagneticForm hV hE.field_smooth
          defect_smooth := hdef
          potential_smooth := contDiffOn_defectPotential hE hΦ
          averaged := fun y hy w => averaged_of_band hB hR hy w
          lie_eq := fun y hy w => lie_eq_of_band hB hR hy w
          defect_transport := htr
          defect_mean := fun y hy => defect_mean_of_action hE hΦ hy
          potential_deriv := fun y hy => potential_deriv_of_action hE hΦ hy
          potential_transport := fun y hy =>
            potential_transport_of_action hE hΦ hR.field_invariant htr hy
          potential_mean := fun y hy => potential_mean_of_action hE hΦ hy
          fluctuation := fun y hy w => fluctuation_of_band hB hR hy w }
      label_smooth := hs.mul hdef
      label_lie_eq := fun y hy w => by
        rw [lie_eq_of_band hB hR hy, fderiv_primitive_eq hR hy, labelDefect]; ring
      label_transport := fun y hy => ?_
      zero_speed := fun y hy ha => zero_speed_of_band hB hL hR hy ha }
  have hsd : DifferentiableAt ℝ (fun y => a (s y)) y := differentiableAt_of_contDiffOn hs hV hy
  have hdd : DifferentiableAt ℝ (currentDefect B Φ) y := differentiableAt_of_contDiffOn hdef hV hy
  have hds : fderiv ℝ (fun y => a (s y)) y (B y) = 0 := by
    have hsd' : DifferentiableAt ℝ s y := differentiableAt_of_contDiffOn hB.label.smooth hV hy
    have had : DifferentiableAt ℝ a (s y) :=
      differentiableAt_of_contDiffOn hR.speed_smooth hB.label.interval_open (label_mem hB hy)
    rw [show (fun y => a (s y)) = a ∘ s from rfl, fderiv_comp y had hsd',
      ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient s, real_inner_comm,
      hB.label.tangent y hy, map_zero]
  have : labelDefect B s Φ a = fun y => a (s y) * currentDefect B Φ y := rfl
  rw [this, fderiv_fun_mul hsd hdd]
  simp [hds, htr y hy]

end Band

end QS
