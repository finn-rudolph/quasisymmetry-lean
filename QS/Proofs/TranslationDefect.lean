module

public import QS.Statements.TranslationDefect
import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.TranslationDefectCalc
import QS.Proofs.RegularActionLeaf
import QS.Proofs.RegularActionCalc
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.AngularDefectBand
import QS.Proofs.PropagateFlat
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The defect of a family translation (`statements/TranslationDefect.md`).

`TranslationDefectCalc` proves `[Z, B] = σ B` and `div Z = -σ`.

* **The coefficient λ.** The pressure is a smooth function of the label, `p = P ∘ s` with
  `P(t) = p(X_t 0)`. Cartan's formula of `AngularDefect` (`lieMagneticForm_eq_cartan`:
  `ℒ_Z B♭ = dA + (A/F) dp + λ_J dΨ` for any `Z` with `Zp = 0` and `∇Ψ = B × Z` at the point;
  take `Ψ` linear in `s`) then gives `ℒ_Z B♭ = λ ds` with the explicit
  `λ = A'(s) + A(s) P'(s)/F + λ_J a(s)` (`lam`), smooth on `V`. Its transport `Bλ` follows
  from `Bs = 0`, `B(F⁻¹) = -F⁻² BF` and `Bλ_J = dF(B × ∇p)/F²`
  (`IsEquilibrium.fderiv_parallelCurrentCoeff`); with `σ = ZF/F` and `Z = F⁻¹(A B + a ∇s × B)`
  this is `Bλ = -σ P'(s)`, i.e. `(Bλ) ∇s = -σ ∇p`. No differential forms and no commutator of
  Lie derivatives are needed.
* **Means.** `σ ∘ Φ_v = ∂_v log F(Φ_v x)` and `λ(Φ_v x)|∇s(x)|² = ∂_v ⟨B(Φ_v x), DΦ_v(x)∇s(x)⟩`
  (`hasDerivAt_pullback_form`), integrated over one period.
* **Difference from a rotation.** `DR = e × ·` is skew and `div R = 0`. -/

namespace QS.Translation

open scoped ContDiff Topology
open Filter JointBoozer RegularAction

/-- The pressure profile `P(t) = p(X_t 0)`. -/
noncomputable def presProf (p : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (t : ℝ) : ℝ := p (X t 0)

/-- `A P'`. -/
noncomputable def pairPres (B : E3 → E3) (p : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (t : ℝ) :
    ℝ :=
  pairProf B X M N t * deriv (presProf p X) t

/-- The coefficient `λ = A'(s) + A(s) P'(s)/F + λ_J a(s)` of `ℒ_Z B♭ = λ ds`. -/
noncomputable def lam (B : E3 → E3) (p s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (y : E3) :
    ℝ :=
  (deriv (pairProf B X M N) (s y) + pairPres B p X M N (s y) * (strengthSq B y)⁻¹) +
    parallelCurrentCoeff B y * speedProf B s X M N (s y)

/-- The derivative of a function of the label. -/
theorem fderiv_label {g : ℝ → ℝ} {s : E3 → ℝ} {x : E3} (hg : DifferentiableAt ℝ g (s x))
    (hs : DifferentiableAt ℝ s x) (w : E3) :
    fderiv ℝ (fun y => g (s y)) x w = deriv g (s x) * fderiv ℝ s x w := by
  have h := hg.hasDerivAt.comp_hasFDerivAt x hs.hasFDerivAt
  rw [show (fun y => g (s y)) = g ∘ s from rfl, h.fderiv]
  rfl

/-- `R = e × (x - o)` has derivative `w ↦ e × w` (see also `hasFDerivAt_rotationField`). -/
theorem hasFDerivAt_rotField (o e x : E3) :
    HasFDerivAt (rotationField o e) (crossLeftCLM e) x := by
  have h : rotationField o e = fun y => crossLeftCLM e (y - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  rw [h]
  have := (crossLeftCLM e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

theorem divergence_rotField (o e x : E3) : divergence (rotationField o e) x = 0 := by
  simp only [divergence, partialDeriv, (hasFDerivAt_rotField o e x).fderiv,
    crossLeftCLM_apply, Fin.sum_univ_three, cross_coord0, cross_coord1, cross_coord2]
  simp

theorem inner_cross_skew (e u w : E3) :
    inner ℝ (cross e u) w + inner ℝ u (cross e w) = 0 := by
  simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2]
  ring

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3}

section Band

variable (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X)
include hb

theorem differentiableAt_label {x : E3} (hx : x ∈ V) : DifferentiableAt ℝ s x :=
  (hb.label.smooth.contDiffAt (hb.label.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem differentiableAt_profile {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g I) {x : E3} (hx : x ∈ V) :
    DifferentiableAt ℝ g (s x) :=
  (hg.contDiffAt (hb.label.interval_open.mem_nhds (mem_I hb hx))).differentiableAt (by simp)

include hX

theorem pressure_eq {x : E3} (hx : x ∈ V) : p x = presProf p X (s x) :=
  hb.label.pressure (s x) (mem_I hb hx) x ⟨hx, rfl⟩ _ (chart_mem (hX.chart _ (mem_I hb hx)) 0)

theorem contDiffOn_presProf : ContDiffOn ℝ ∞ (presProf p X) I := fun t ht =>
  ((hb.equilibrium.pressure_smooth.contDiffAt
    (hb.label.isOpen.mem_nhds (chart_mem (hX.chart t ht) 0).1)).comp t
      (contDiffAt_base hb.label.interval_open hX ht 0)).contDiffWithinAt

theorem contDiffOn_pairPres : ContDiffOn ℝ ∞ (pairPres B p X M N) I :=
  (contDiffOn_pairProf hb hX).mul
    ((contDiffOn_presProf hb hX).deriv_of_isOpen hb.label.interval_open (le_of_eq rfl))

theorem pressure_eventually {x : E3} (hx : x ∈ V) :
    p =ᶠ[𝓝 x] fun y => presProf p X (s y) :=
  eventually_of_mem (hb.label.isOpen.mem_nhds hx) fun _ hy => pressure_eq hb hX hy

theorem fderiv_pressure {x : E3} (hx : x ∈ V) (w : E3) :
    fderiv ℝ p x w = deriv (presProf p X) (s x) * fderiv ℝ s x w := by
  rw [(pressure_eventually hb hX hx).fderiv_eq,
    fderiv_label (differentiableAt_profile hb (contDiffOn_presProf hb hX) hx)
      (differentiableAt_label hb hx) w]

theorem gradient_pressure {x : E3} (hx : x ∈ V) :
    gradient p x = deriv (presProf p X) (s x) • gradient s x := by
  have : gradient p x = gradient (fun y => presProf p X (s y)) x := by
    simp only [gradient, (pressure_eventually hb hX hx).fderiv_eq]
  rw [this, gradient_comp_label (differentiableAt_profile hb (contDiffOn_presProf hb hX) hx).hasDerivAt
    (differentiableAt_label hb hx)]

theorem contDiffOn_lam : ContDiffOn ℝ ∞ (lam B p s X M N) V := by
  have hIo := hb.label.interval_open
  have hst : Set.MapsTo s V I := fun y hy => mem_I hb hy
  have hs := hb.label.smooth
  have h1 : ContDiffOn ℝ ∞ (fun y => deriv (pairProf B X M N) (s y)) V :=
    ((contDiffOn_pairProf hb hX).deriv_of_isOpen hIo (le_of_eq rfl)).comp hs hst
  have h2 : ContDiffOn ℝ ∞ (fun y => pairPres B p X M N (s y)) V :=
    (contDiffOn_pairPres hb hX).comp hs hst
  have h3 : ContDiffOn ℝ ∞ (fun y => (strengthSq B y)⁻¹) V :=
    hb.equilibrium.contDiffOn_strengthSq.inv fun _ hy => (hb.equilibrium.strengthSq_pos hy).ne'
  have h5 : ContDiffOn ℝ ∞ (fun y => speedProf B s X M N (s y)) V :=
    (contDiffOn_speedProf hb hX).comp hs hst
  exact (h1.add (h2.mul h3)).add (hb.equilibrium.contDiffOn_parallelCurrentCoeff.mul h5)

end Band

section Translation

variable (hb : IsRegularBand V B p s I) (h : IsFamilyTranslation V B s I X M N Φ Z)
include hb h

/-- `ℒ_Z B♭ = λ ds`. -/
theorem lie_eq {x : E3} (hx : x ∈ V) (ξ : E3) :
    lieMagneticForm B Z x ξ = lam B p s X M N x * inner ℝ (gradient s x) ξ := by
  have hV := hb.label.isOpen
  have hX := h.family
  have hsd := differentiableAt_label hb hx
  have hAd := differentiableAt_profile hb (contDiffOn_pairProf hb hX (M := M) (N := N)) hx
  set a := speedProf B s X M N (s x) with ha
  have hΨ : gradient (fun y => a * s y) x = cross (B x) (Z x) := by
    rw [cross_eq hb h hx, gradient_comp_label (ψ := fun r => a * r)
      ((hasDerivAt_id' (s x)).const_mul a) hsd, mul_one]
  have hKp : fderiv ℝ p x (Z x) = 0 := by
    rw [fderiv_pressure hb hX hx, tangent hb h hx, mul_zero]
  have hcart := lieMagneticForm_eq_cartan (Ψ := fun y => a * s y)
    (hb.equilibrium.differentiableAt_field hx) (h.action.differentiableAt_generator hV hx)
    (hb.equilibrium.nonzero x hx) (hb.equilibrium.balance x hx) hKp hΨ ξ
  have hpair : fderiv ℝ (angularPairing B Z) x ξ =
      deriv (pairProf B X M N) (s x) * fderiv ℝ s x ξ := by
    have hev : angularPairing B Z =ᶠ[𝓝 x] fun y => pairProf B X M N (s y) :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy => pairing_eq hb h hy
    rw [hev.fderiv_eq, fderiv_label hAd hsd]
  have hΨd : fderiv ℝ (fun y => a * s y) x ξ = a * fderiv ℝ s x ξ := by
    rw [fderiv_const_mul hsd a]; rfl
  rw [hcart, hpair, pairing_eq hb h hx, fderiv_pressure hb hX hx, hΨd,
    ← fderiv_eq_inner_gradient]
  unfold lam pairPres
  ring

/-- `(Bλ) ∇s = -σ ∇p`. -/
theorem lam_transport {x : E3} (hx : x ∈ V) :
    fderiv ℝ (lam B p s X M N) x (B x) • gradient s x =
      (-translationSigma B Z x) • gradient p x := by
  have hV := hb.label.isOpen
  have hX := h.family
  have hE := hb.equilibrium
  have hIo := hb.label.interval_open
  have hsd := differentiableAt_label hb hx
  have hBn : inner ℝ (gradient s x) (B x) = 0 := by
    rw [real_inner_comm]; exact hb.label.tangent x hx
  have dA' : DifferentiableAt ℝ (deriv (pairProf B X M N)) (s x) :=
    differentiableAt_profile hb
      ((contDiffOn_pairProf hb hX).deriv_of_isOpen hIo (le_of_eq rfl)) hx
  have dPP : DifferentiableAt ℝ (pairPres B p X M N) (s x) :=
    differentiableAt_profile hb (contDiffOn_pairPres hb hX) hx
  have da : DifferentiableAt ℝ (speedProf B s X M N) (s x) :=
    differentiableAt_profile hb (contDiffOn_speedProf hb hX) hx
  have hFd : DifferentiableAt ℝ (strengthSq B) x :=
    differentiableAt_of_contDiffOn hE.contDiffOn_strengthSq hV hx
  have hF0 : strengthSq B x ≠ 0 := (hE.strengthSq_pos hx).ne'
  have dFi : DifferentiableAt ℝ (fun y => (strengthSq B y)⁻¹) x := hFd.inv hF0
  have dlam : DifferentiableAt ℝ (parallelCurrentCoeff B) x :=
    differentiableAt_of_contDiffOn hE.contDiffOn_parallelCurrentCoeff hV hx
  have d1 : DifferentiableAt ℝ (fun y => deriv (pairProf B X M N) (s y)) x := dA'.comp x hsd
  have d2 : DifferentiableAt ℝ (fun y => pairPres B p X M N (s y)) x := dPP.comp x hsd
  have d3 : DifferentiableAt ℝ (fun y => speedProf B s X M N (s y)) x := da.comp x hsd
  have hFi : fderiv ℝ (fun y => (strengthSq B y)⁻¹) x (B x) =
      -(strengthSq B x ^ 2)⁻¹ * fderiv ℝ (strengthSq B) x (B x) := by
    have hd := (hasDerivAt_inv hF0).comp_hasFDerivAt x hFd.hasFDerivAt
    rw [show (fun y => (strengthSq B y)⁻¹) = (fun r : ℝ => r⁻¹) ∘ strengthSq B from rfl,
      hd.fderiv]
    rfl
  have hl : fderiv ℝ (lam B p s X M N) x (B x) =
      pairPres B p X M N (s x) * (-(strengthSq B x ^ 2)⁻¹ * fderiv ℝ (strengthSq B) x (B x)) +
        speedProf B s X M N (s x) * fderiv ℝ (parallelCurrentCoeff B) x (B x) := by
    have e : lam B p s X M N = fun y =>
        (deriv (pairProf B X M N) (s y) + pairPres B p X M N (s y) * (strengthSq B y)⁻¹) +
          parallelCurrentCoeff B y * speedProf B s X M N (s y) := rfl
    have dT2 : DifferentiableAt ℝ (fun y => pairPres B p X M N (s y) * (strengthSq B y)⁻¹) x :=
      d2.mul dFi
    have dT12 : DifferentiableAt ℝ (fun y => deriv (pairProf B X M N) (s y) +
        pairPres B p X M N (s y) * (strengthSq B y)⁻¹) x := d1.add dT2
    have dT3 : DifferentiableAt ℝ
        (fun y => parallelCurrentCoeff B y * speedProf B s X M N (s y)) x := dlam.mul d3
    rw [e, fderiv_fun_add dT12 dT3, fderiv_fun_add d1 dT2, fderiv_fun_mul d2 dFi,
      fderiv_fun_mul dlam d3]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_comp_label dA' hsd hBn, fderiv_comp_label dPP hsd hBn,
      fderiv_comp_label da hsd hBn, hFi]
    ring
  have hgp := gradient_pressure hb hX hx
  have hcr : fderiv ℝ (strengthSq B) x (cross (B x) (gradient p x)) =
      deriv (presProf p X) (s x) * fderiv ℝ (strengthSq B) x (cross (B x) (gradient s x)) := by
    rw [hgp, cross_smul_right, map_smul, smul_eq_mul]
  have hZx : Z x = (strengthSq B x)⁻¹ • (pairProf B X M N (s x) • B x +
      speedProf B s X M N (s x) • cross (gradient s x) (B x)) := gen_eq hb h hx
  have hZF : fderiv ℝ (strengthSq B) x (Z x) = (strengthSq B x)⁻¹ *
      (pairProf B X M N (s x) * fderiv ℝ (strengthSq B) x (B x) -
        speedProf B s X M N (s x) * fderiv ℝ (strengthSq B) x (cross (B x) (gradient s x))) := by
    rw [hZx, map_smul, map_add, map_smul, map_smul, cross_swap (gradient s x) (B x), map_neg,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have key : fderiv ℝ (lam B p s X M N) x (B x) =
      -translationSigma B Z x * deriv (presProf p X) (s x) := by
    rw [hl, hE.fderiv_parallelCurrentCoeff hx, hcr, sigma_eq hb hx, hZF]
    unfold pairPres
    field_simp
    ring
  rw [key, hgp, smul_smul]

theorem continuousOn_sigma : ContinuousOn (translationSigma B Z) V := by
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (strengthSq B y)) V :=
    hb.equilibrium.contDiffOn_strengthSq.log fun y hy => (hb.equilibrium.strengthSq_pos hy).ne'
  exact (hlog.continuousOn_fderiv_of_isOpen hb.label.isOpen (by simp)).clm_apply
    h.action.generator_smooth.continuousOn

/-- The orbit mean of `σ` vanishes. -/
theorem mean_sigma {x : E3} (hx : x ∈ V) : actionMean Φ (translationSigma B Z) x = 0 := by
  have hV := hb.label.isOpen
  have hΦ := h.action
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (strengthSq B y)) V :=
    hb.equilibrium.contDiffOn_strengthSq.log fun y hy => (hb.equilibrium.strengthSq_pos hy).ne'
  have hderiv : ∀ t, HasDerivAt (fun t => Real.log (strengthSq B (Φ t x)))
      (translationSigma B Z (Φ t x)) t := fun t =>
    hΦ.hasDerivAt_comp hx (f := fun y => Real.log (strengthSq B y))
      (differentiableAt_of_contDiffOn hlog hV (hΦ.mem hx t))
  have hg : Continuous fun t => translationSigma B Z (Φ t x) :=
    hΦ.continuous_comp hx (continuousOn_sigma hb h)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hg.intervalIntegrable 0 (2 * Real.pi))
  unfold actionMean
  rw [hFTC, hΦ.period hx, hΦ.zero x hx, sub_self, zero_div]

/-- The orbit mean of `λ` vanishes. -/
theorem mean_lam {x : E3} (hx : x ∈ V) : actionMean Φ (lam B p s X M N) x = 0 := by
  have hV := hb.label.isOpen
  have hΦ := h.action
  have hc0 : inner ℝ (gradient s x) (gradient s x) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hb.label.regular x hx))
  have hlc : Continuous fun t => lam B p s X M N (Φ t x) :=
    hΦ.continuous_comp hx (contDiffOn_lam hb h.family).continuousOn
  have hderiv : ∀ t, HasDerivAt
      (fun t => inner ℝ (B (Φ t x)) (fderiv ℝ (Φ t) x (gradient s x)))
      (lam B p s X M N (Φ t x) * inner ℝ (gradient s x) (gradient s x)) t := by
    intro t
    have h1 := hΦ.hasDerivAt_pullback_form hV hb.equilibrium.field_smooth hx (gradient s x) t
    have hz := hΦ.mem hx t
    have hinv := hΦ.fderiv_invariant hV (fun y hy => (act_mem hb h hy t).2) hx
      (differentiableAt_label hb hz) (gradient s x)
    rw [lie_eq hb h hz, ← fderiv_eq_inner_gradient, hinv, fderiv_eq_inner_gradient] at h1
    exact h1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((hlc.mul continuous_const).intervalIntegrable 0 (2 * Real.pi))
  rw [hΦ.period hx, hΦ.fderiv_period hV hx, hΦ.zero x hx, hΦ.fderiv_zero hV hx, sub_self,
    intervalIntegral.integral_mul_const] at hFTC
  have h0 : (∫ t in (0 : ℝ)..2 * Real.pi, lam B p s X M N (Φ t x)) = 0 := by
    rcases mul_eq_zero.1 hFTC with h0 | h0
    · exact h0
    · exact absurd h0 hc0
  unfold actionMean
  rw [h0, zero_div]

/-- Divergence of the departure from rotation. -/
theorem departure_div (o e : E3) {x : E3} (hx : x ∈ V) :
    divergence (Z - rotationField o e) x = -translationSigma B Z x := by
  have hZd := h.action.differentiableAt_generator hb.label.isOpen hx
  have hRd := (hasFDerivAt_rotField o e x).differentiableAt
  have : divergence (Z - rotationField o e) x =
      divergence Z x - divergence (rotationField o e) x := by
    simp only [divergence, partialDeriv, fderiv_sub hZd hRd, sub_apply,
      PiLp.sub_apply, Finset.sum_sub_distrib]
  rw [this, divergence_rotField, sub_zero, divergence_eq hb h hx]

/-- Strain of the departure from rotation. -/
theorem departure_strain (o e : E3) {x : E3} (hx : x ∈ V) (ξ : E3) :
    inner ℝ (fderiv ℝ (Z - rotationField o e) x (B x)) ξ +
        inner ℝ (B x) (fderiv ℝ (Z - rotationField o e) x ξ) =
      lam B p s X M N x * inner ℝ (gradient s x) ξ - translationSigma B Z x * inner ℝ (B x) ξ := by
  have hZd := h.action.differentiableAt_generator hb.label.isOpen hx
  have hRd := (hasFDerivAt_rotField o e x).differentiableAt
  rw [fderiv_sub hZd hRd, (hasFDerivAt_rotField o e x).fderiv]
  simp only [sub_apply, crossLeftCLM_apply, inner_sub_left, inner_sub_right]
  have hk := inner_cross_skew e (B x) ξ
  have hl := lie_eq hb h hx ξ
  unfold lieMagneticForm at hl
  have hbr := lieBracket_eq hb h hx
  rw [VectorField.lieBracket] at hbr
  have hbr' : fderiv ℝ Z x (B x) = fderiv ℝ B x (Z x) - translationSigma B Z x • B x := by
    rw [← hbr]; abel
  rw [hbr', inner_sub_left, real_inner_smul_left]
  linarith

end Translation

end QS.Translation

open QS QS.Translation in
public theorem QS.TranslationDefect.proof : QS.TranslationDefect := by
  intro V B p s I hb X M N Φ Z h σ
  refine ⟨fun x hx => ⟨lieBracket_eq hb h hx, divergence_eq hb h hx⟩, lam B p s X M N,
    contDiffOn_lam hb h.family, fun x hx ξ => lie_eq hb h hx ξ,
    fun x hx => lam_transport hb h hx, fun x hx => ⟨mean_sigma hb h hx, mean_lam hb h hx⟩, ?_⟩
  intro o e v x hx
  exact ⟨departure_div hb h o e hx, fun ξ => departure_strain hb h o e hx ξ⟩
