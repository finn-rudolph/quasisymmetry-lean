module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.RegularActionLeaf
import QS.Proofs.RegularActionCalc
import QS.Proofs.RegularActionAlgebra
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AngularDefectCurrent
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The bracket and divergence of the translation generator (`statements/TranslationDefect.md`).

* `sigma_eq`: `σ = Z log F = ZF / F`.
* `fderiv_gen_Y`: `[Z, Y] = 0` for `Y = B/F`, the time derivative at `0` of
  `DΦ_v Y = Y ∘ Φ_v` (variational equation `IsFreeCircleAction.hasDerivAt_fderiv_apply`).
* `lieBracket_eq`: `[Z, B] = σ B`, from `B = F Y`.
* `divergence_eq`: `div Z = -σ`. This uses the explicit `Z = F⁻¹(A(s) B + a(s) ∇s × B)`
  (`gen_eq`), `div B = 0`, `div (∇s × B) = -∇s · curl B` and `∇s · curl B = 0` (as in
  `RegularAction.Setting.divergence_eq_zero`, where `ZF = 0`; here the term `F ⟨∇F⁻¹, Z⟩ = -σ`
  remains). -/

public section

namespace QS.Translation

open scoped ContDiff Topology
open Filter JointBoozer RegularAction

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3}

/-- The current is tangent to the leaves: `∇s · curl B = 0`
(`RegularAction.Setting.inner_gradient_curl`, with the family's chart). -/
theorem inner_gradient_curl (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X)
    {x : E3} (hx : x ∈ V) : inner ℝ (gradient s x) (curl B x) = 0 := by
  obtain ⟨t, ht, u, rfl⟩ := exists_chart hb hX hx
  have hF := frameHyp_of_band hb
  have hXc := hX.chart t ht
  have hB := hF.nonzero _ hx
  obtain ⟨w, hw1, hw2⟩ := exists_val hF hXc 0 (‖B (X t u)‖ ^ 2)
  have hZ : cross (gradient s (X t u)) (B (X t u)) = fderiv ℝ (X t) u w := by
    rw [chart_fderiv_val hF hXc, hw1, hw2]
    exact crossField_eq_frameField hB
  have hpd : DifferentiableAt ℝ p (X t u) :=
    (hb.equilibrium.pressure_smooth.contDiffAt (hF.isOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hconst : p ∘ X t = fun _ => p (X t u) := funext fun u' =>
    hb.label.pressure t ht _ (chart_mem hXc u') _ (chart_mem hXc u)
  have e := fderiv_comp u hpd (chart_differentiable hXc u)
  rw [hconst, fderiv_fun_const] at e
  have e' := congrArg (fun T => T w) e
  simp only [Pi.zero_apply, zero_apply, ContinuousLinearMap.comp_apply] at e'
  rw [← hZ, fderiv_eq_inner_gradient, ← hb.equilibrium.balance _ hx, inner_cross_cross] at e'
  have hBn := hF.tangent _ hx
  rw [hBn, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at e'
  have hF2 : ‖B (X t u)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  rw [real_inner_comm]
  exact (mul_eq_zero.1 e'.symm).resolve_right hF2

theorem contDiffOn_fieldY (hb : IsRegularBand V B p s I) :
    ContDiffOn ℝ ∞ (fun y => (strengthSq B y)⁻¹ • B y) V :=
  (hb.equilibrium.contDiffOn_strengthSq.inv fun _ hy =>
    (hb.equilibrium.strengthSq_pos hy).ne').smul hb.equilibrium.field_smooth

section Translation

variable (hb : IsRegularBand V B p s I) (h : IsFamilyTranslation V B s I X M N Φ Z)
include hb h

omit h in
/-- `σ = ZF / F`. -/
theorem sigma_eq' {K : E3 → E3} {x : E3} (hx : x ∈ V) :
    translationSigma B K x = fderiv ℝ (strengthSq B) x (K x) / strengthSq B x := by
  have hF := hb.equilibrium.strengthSq_pos hx
  have hFd : DifferentiableAt ℝ (strengthSq B) x :=
    differentiableAt_of_contDiffOn hb.equilibrium.contDiffOn_strengthSq hb.label.isOpen hx
  have hd : HasFDerivAt (fun y => Real.log (strengthSq B y))
      ((strengthSq B x)⁻¹ • fderiv ℝ (strengthSq B) x) x :=
    (Real.hasDerivAt_log hF.ne').comp_hasFDerivAt x hFd.hasFDerivAt
  unfold translationSigma
  rw [hd.fderiv, smul_apply, smul_eq_mul, div_eq_inv_mul]

omit h in
theorem sigma_eq {x : E3} (hx : x ∈ V) :
    translationSigma B Z x = fderiv ℝ (strengthSq B) x (Z x) / strengthSq B x :=
  sigma_eq' hb hx

/-- `DZ Y = DY Z`, i.e. `[Z, Y] = 0`. -/
theorem fderiv_gen_Y {x : E3} (hx : x ∈ V) :
    fderiv ℝ Z x ((strengthSq B x)⁻¹ • B x) =
      fderiv ℝ (fun y => (strengthSq B y)⁻¹ • B y) x (Z x) := by
  have hV := hb.label.isOpen
  have h1 := h.action.hasDerivAt_fderiv_apply hV hx ((strengthSq B x)⁻¹ • B x) 0
  rw [h.action.zero x hx, h.action.fderiv_zero hV hx] at h1
  have hfun : (fun t => fderiv ℝ (Φ t) x ((strengthSq B x)⁻¹ • B x)) =
      fun t => (fun y => (strengthSq B y)⁻¹ • B y) (Φ t x) :=
    funext fun t => field_inv hb h hx t
  rw [hfun] at h1
  have hYd : DifferentiableAt ℝ (fun y => (strengthSq B y)⁻¹ • B y) (Φ 0 x) := by
    rw [h.action.zero x hx]
    exact differentiableAt_of_contDiffOn (contDiffOn_fieldY hb) hV hx
  have h2 := h.action.hasDerivAt_comp hx (t := 0) hYd
  rw [h.action.zero x hx] at h2
  exact h1.unique h2

/-- `[Z, B] = σ B`. -/
theorem lieBracket_eq {x : E3} (hx : x ∈ V) :
    VectorField.lieBracket ℝ Z B x = translationSigma B Z x • B x := by
  have hV := hb.label.isOpen
  have hFne : ∀ y ∈ V, strengthSq B y ≠ 0 := fun y hy => (hb.equilibrium.strengthSq_pos hy).ne'
  have hBY : B =ᶠ[𝓝 x] fun y => strengthSq B y • ((strengthSq B y)⁻¹ • B y) :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy => by
      simp only [smul_smul, mul_inv_cancel₀ (hFne y hy), one_smul]
  have hFd : DifferentiableAt ℝ (strengthSq B) x :=
    differentiableAt_of_contDiffOn hb.equilibrium.contDiffOn_strengthSq hV hx
  have hYd : DifferentiableAt ℝ (fun y => (strengthSq B y)⁻¹ • B y) x :=
    differentiableAt_of_contDiffOn (contDiffOn_fieldY hb) hV hx
  have e1 : fderiv ℝ B x (Z x) =
      strengthSq B x • fderiv ℝ (fun y => (strengthSq B y)⁻¹ • B y) x (Z x) +
        fderiv ℝ (strengthSq B) x (Z x) • ((strengthSq B x)⁻¹ • B x) := by
    rw [hBY.fderiv_eq, fderiv_fun_smul hFd hYd]
    rfl
  have e2 : fderiv ℝ Z x (B x) =
      strengthSq B x • fderiv ℝ (fun y => (strengthSq B y)⁻¹ • B y) x (Z x) := by
    have hBx : B x = strengthSq B x • ((strengthSq B x)⁻¹ • B x) := by
      rw [smul_smul, mul_inv_cancel₀ (hFne x hx), one_smul]
    rw [← fderiv_gen_Y hb h hx, ← map_smul, ← hBx]
  rw [VectorField.lieBracket, e1, e2, sigma_eq hb hx, add_sub_cancel_left, smul_smul,
    div_eq_mul_inv]

/-- `div Z = -σ`. -/
theorem divergence_eq {x : E3} (hx : x ∈ V) : divergence Z x = -translationSigma B Z x := by
  have hV := hb.label.isOpen
  have hF := frameHyp_of_band hb
  set A := pairProf B X M N with hA
  set a := speedProf B s X M N with ha
  have hsx : ContDiffAt ℝ ∞ s x := hF.contDiffAt_label hx
  have hBx : ContDiffAt ℝ ∞ B x := hF.contDiffAt_field hx
  have hIx : I ∈ 𝓝 (s x) := hb.label.interval_open.mem_nhds (mem_I hb hx)
  have hAd : DifferentiableAt ℝ A (s x) :=
    ((contDiffOn_pairProf hb h.family).contDiffAt hIx).differentiableAt (by simp)
  have had : DifferentiableAt ℝ a (s x) :=
    ((contDiffOn_speedProf hb h.family).contDiffAt hIx).differentiableAt (by simp)
  have hsd : DifferentiableAt ℝ s x := hsx.differentiableAt (by simp)
  have hAs : DifferentiableAt ℝ (fun y => A (s y)) x := hAd.comp x hsd
  have has : DifferentiableAt ℝ (fun y => a (s y)) x := had.comp x hsd
  have hBd : DifferentiableAt ℝ B x := hBx.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (gradient s) x :=
    (contDiffAt_gradient (n := ∞) hsx).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ (fun y => cross (gradient s y) (B y)) x :=
    (contDiffAt_cross (contDiffAt_gradient hsx) hBx).differentiableAt (by simp)
  have hB0 := hF.nonzero x hx
  have hF0 : strengthSq B x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB0)
  have hFd : DifferentiableAt ℝ (strengthSq B) x :=
    differentiableAt_of_contDiffOn hb.equilibrium.contDiffOn_strengthSq hV hx
  have hfd : DifferentiableAt ℝ (fun y => (‖B y‖ ^ 2)⁻¹) x := hFd.inv hF0
  have hY1 : DifferentiableAt ℝ (fun y => A (s y) • B y) x := hAs.smul hBd
  have hY2 : DifferentiableAt ℝ (fun y => a (s y) • cross (gradient s y) (B y)) x := has.smul hZd
  have hY12 : DifferentiableAt ℝ
      (fun y => A (s y) • B y + a (s y) • cross (gradient s y) (B y)) x := hY1.add hY2
  have hZev : Z =ᶠ[𝓝 x] fun y => (‖B y‖ ^ 2)⁻¹ •
      (A (s y) • B y + a (s y) • cross (gradient s y) (B y)) :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy => gen_eq hb h hy
  have hfK : fderiv ℝ (fun y => (‖B y‖ ^ 2)⁻¹) x (Z x) =
      -(strengthSq B x ^ 2)⁻¹ * fderiv ℝ (strengthSq B) x (Z x) := by
    have hd := (hasDerivAt_inv hF0).comp_hasFDerivAt x hFd.hasFDerivAt
    rw [show (fun y => (‖B y‖ ^ 2)⁻¹) = (fun r : ℝ => r⁻¹) ∘ strengthSq B from rfl, hd.fderiv]
    rfl
  have hY : A (s x) • B x + a (s x) • cross (gradient s x) (B x) = ‖B x‖ ^ 2 • Z x := by
    rw [gen_eq hb h hx]; exact (normSq_smul_frameField hB0 _ _).symm
  have hBn : inner ℝ (gradient s x) (B x) = 0 := by
    rw [real_inner_comm]; exact hF.tangent x hx
  have hZn : inner ℝ (gradient s x) (cross (gradient s x) (B x)) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_left _ _
  rw [divergence_congr hZev, divergence_smul hfd hY12, divergence_add hY1 hY2,
    divergence_smul hAs hBd, divergence_smul has hZd, divergence_cross hgd hBd,
    curl_gradient_eq_zero (hsx.of_le (WithTop.coe_le_coe.2 le_top)),
    hb.equilibrium.solenoidal x hx, fderiv_comp_label hAd hsd hBn,
    fderiv_comp_label had hsd hZn, inner_gradient_curl hb h.family hx, hY, map_smul, hfK,
    sigma_eq hb hx]
  have e : ‖B x‖ ^ 2 = strengthSq B x := rfl
  simp only [inner_zero_right, smul_eq_mul, e]
  field_simp
  ring

end Translation

end QS.Translation
