module

public import QS.Proofs.ZeroJoinMeridianInputs
public import QS.Proofs.ZeroJoinDecay
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinReference
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Scalar modes differentiated in equivariant directions. We allow any real divisor
in the normalization, so all linear identities hold independently of its choice. -/

@[expose] public section

namespace QS.Meridian.Fixed

open Set Filter Topology Real MeasureTheory
open scoped ContDiff

noncomputable def dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E3 → E3) (u : E3 → E) (x : E3) := fderiv ℝ u x (W x)

noncomputable def coeff (f : Meridian) (n : ℤ) (M : ℝ) (g : E3 → ℝ) (x : E3) :=
  M⁻¹ • f.mode g x n

noncomputable def freq (n : ℤ) : ℂ := Complex.I * n

variable {f : Meridian} {n : ℤ} {M : ℝ} {g j : E3 → ℝ} {x : E3} {U : Set E3}

private noncomputable def integrand (f : Meridian) (n : ℤ) (g : E3 → ℝ) (x : E3) (φ : ℝ) : ℂ :=
  fourier (-n) (φ : AddCircle (2 * π)) * (g (rotatePoint f.o f.e φ x) : ℂ)

private theorem mode_eq :
    f.mode g x n = (1 / (2 * π) : ℝ) • ∫ φ in (0:ℝ)..2*π, integrand f n g x φ := by
  simp only [mode, fourierCoeffOn_eq_integral, integrand, smul_eq_mul, fourier_coe_apply, sub_zero]

private theorem smooth_integrand (h : f.Regular U) (hg : ContDiffOn ℝ ∞ g U) (n : ℤ) :
    ContDiffOn ℝ ∞ (Function.uncurry (integrand f n g)) (U ×ˢ uIcc 0 (2*π)) := by
  have hs : ContDiff ℝ ∞ fun q : E3 × ℝ => fourier (-n) (q.2 : AddCircle (2*π)) := by
    simp only [fourier_coe_apply]
    have hc : ContDiff ℝ ∞ fun q : E3 × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
    fun_prop
  exact hs.contDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hg.comp (contDiff_rotatePoint_uncurry f.o f.e).contDiffOn fun q hq => h.stable _ hq.1 _))

theorem smooth_coeff (h : f.Regular U) (hg : ContDiffOn ℝ ∞ g U) (n : ℤ) (M : ℝ) :
    ContDiffOn ℝ ∞ (coeff f n M g) U := by
  have hi := (smooth_integrand h hg n).parametric_intervalIntegral (μ := volume) h.isOpen
  exact ((hi.const_smul (1 / (2 * π) : ℝ)).const_smul (M⁻¹)).congr fun x _ => by
    simp only [coeff, mode_eq]

theorem coeff_dir (h : f.Regular U) (hg : ContDiffOn ℝ ∞ g U)
    (hx : x ∈ U) {W : E3 → E3} (hw : IsEquivariantAlong f.o f.e W x) :
    dir W (coeff f n M g) x = coeff f n M (along W g) x := by
  let F := integrand f n g
  let d := fun φ => fderiv ℝ (fun y => F y φ) x
  have hi : HasFDerivAt (fun y => ∫ φ in (0:ℝ)..2*π, F y φ)
      (∫ φ in (0:ℝ)..2*π, d φ) x :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (h.isOpen.mem_nhds hx)
      ((smooth_integrand h hg n).of_le (by simp))
  have hf : ∀ φ, d φ (W x) = integrand f n (along W g) x φ := by
    intro φ
    have hd := (h.diff hg (h.stable x hx φ)).hasFDerivAt.comp x
      (hasFDerivAt_rotatePoint f.o f.e φ x)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp x hd).const_mul
      (fourier (-n) (φ : AddCircle (2*π)))
    unfold d F
    rw [show (fun y => integrand f n g y φ) =
        (fun y => fourier (-n) (φ : AddCircle (2*π)) *
          (Complex.ofRealCLM ∘ g ∘ rotatePoint f.o f.e φ) y) from rfl, hc.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      rotateCLM_apply, ← hw φ]
    rfl
  have hd : IntervalIntegrable d volume 0 (2 * π) := by
    have hs := (smooth_integrand h hg n).of_le (show (0:ℕ∞ω) + 1 ≤ ∞ by simp)
    exact ((hs.fderiv_left h.isOpen).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun φ hφ => show (x,φ) ∈ U ×ˢ uIcc 0 (2 * π) from ⟨hx,hφ⟩)).intervalIntegrable
  have he : coeff f n M g =
      M⁻¹ • (1 / (2 * π) : ℝ) • (fun y => ∫ φ in (0:ℝ)..2*π, F y φ) := by
    funext y; rw [coeff, mode_eq]; rfl
  rw [dir, he, ((hi.const_smul (1 / (2 * π) : ℝ)).const_smul M⁻¹).fderiv,
    coeff, mode_eq]
  simp only [smul_apply, ContinuousLinearMap.intervalIntegral_apply hd, hf]

theorem coeff_R (h : f.Regular U) (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U)
    (hn : n ≠ 0) :
    coeff f n M (along f.R g) x = freq n * coeff f n M g x := by
  let y := rotatePoint f.o f.e
  have hd : ∀ φ, HasDerivAt (fun t => (g (y t x) : ℂ)) (along f.R g (y φ x) : ℂ) φ :=
    fun φ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ
      ((h.diff hg (h.stable x hx φ)).hasFDerivAt.comp_hasDerivAt φ
        (hasDerivAt_rotatePoint h.unit x φ))
  have hc := (h.smooth_along f.smooth_R.contDiffOn hg).continuousOn.comp_continuous
    (continuous_rotatePoint_angle f.o f.e x) (h.stable x hx)
  have hp : (g (y (2 * π) x) : ℂ) = g (y 0 x) := by
    have he := rotatePoint_add_two_pi f.o f.e 0 x
    rw [zero_add] at he
    exact congrArg (fun z => (g z : ℂ)) he
  have hh := fourierCoeffOn_two_pi_of_hasDerivAt hd (Complex.continuous_ofReal.comp hc) hp hn
  unfold coeff mode freq
  rw [← hh, Complex.real_smul, Complex.real_smul]
  ring

theorem coeff_congr (h : f.Regular U) (hx : x ∈ U) (he : EqOn g j U) :
    coeff f n M g x = coeff f n M j x := by
  unfold coeff mode
  congr 2
  funext φ
  rw [he (h.stable x hx φ)]

theorem coeff_add (h : f.Regular U) (hx : x ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hj : ContDiffOn ℝ ∞ j U) :
    coeff f n M (fun y => g y + j y) x = coeff f n M g x + coeff f n M j x := by
  have hc {u : E3 → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
      Continuous fun φ => (u (rotatePoint f.o f.e φ x) : ℂ) :=
    Complex.continuous_ofReal.comp (hu.continuousOn.comp_continuous
      (continuous_rotatePoint_angle _ _ _) (h.stable x hx))
  simp only [coeff, mode, Complex.ofReal_add, fourierCoeffOn_add_of_continuous (hc hg) (hc hj),
    smul_add]

theorem coeff_mul (hj : ∀ φ, j (rotatePoint f.o f.e φ x) = j x) :
    coeff f n M (fun y => j y * g y) x = (j x : ℂ) * coeff f n M g x := by
  simp only [coeff, mode, Complex.ofReal_mul, hj, fourierCoeffOn.const_mul, Complex.real_smul]
  ring

end QS.Meridian.Fixed
