module

public import QS.Defs.AngularAction
public import QS.Proofs.ResonantBandTwist
import QS.Proofs.ResonantBandPairing
import QS.Proofs.ResonantBandCurvature
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The Frenet frame of the field lines on a band of zero phase speed, for `ResonantAzimuthal`.

With `T = B/|B|` and `f = log |B| = ½ log F`: `|T| = 1`; `B·∇F = 0` (from `F K = c B` and
`K·∇F = 0`) gives `T ⊥ ∇f`; `∇f ≠ 0` is `strengthGrad_ne_zero`; `div T = 0`; and with `dp = 0`
the force balance gives `DB(B) = ∇F/2`, hence `∇_T T = ∇F/(2F) = ∇f`. This is
`frenetHyp_band`. By `FrenetHyp.toFrameHyp` (`ResonantBandTwist.lean`) the frame hypotheses of
the direct finish then follow from `x = τ = λ = 0`. Closure (`ResonantBandClosure.lean`, via
`ClosedFrenetCircle`) gives `τ = λ = 0` from `x = 0` and `y = τ - λ/2 = 0`, which is
`frenet_moment` (`ResonantBandMoment.lean`). -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- The unit tangent `T = B/|B|` of the field lines. -/
def unitField (B : E3 → E3) (y : E3) : E3 := ‖B y‖⁻¹ • B y

/-- `f = log |B| = ½ log F`. -/
def logStrength (B : E3 → E3) (y : E3) : ℝ := 2⁻¹ * Real.log (strengthSq B y)

theorem strengthSq_apply (y : E3) : strengthSq B y = ‖B y‖ ^ 2 := rfl

theorem unitField_apply (y : E3) : unitField B y = ‖B y‖⁻¹ • B y := by rw [unitField]

theorem logStrength_apply (y : E3) : logStrength B y = 2⁻¹ * Real.log (strengthSq B y) := by
  rw [logStrength]

/-- `B·∇F = 0` on the band over an open interval of zero speed. -/
theorem fderiv_strength_field_eq_zero (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {y : E3} (hy : y ∈ V)
    (hyD : s y ∈ D) : fderiv ℝ (strengthSq B) y (B y) = 0 := by
  obtain ⟨c, hc, hAc⟩ := pairing_eq_const hband hleaves hact hD hzero
  have hB0 : B y ≠ 0 := hband.equilibrium.nonzero y hy
  have hF0 : strengthSq B y ≠ 0 := by
    rw [strengthSq_apply]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hB0)
  have h1 := strength_smul_generator hact hy (hzero _ hyD)
  rw [hAc _ hyD] at h1
  have hK : K y = (c / strengthSq B y) • B y := by
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hF0, one_smul]
  have h0 := hact.strength_deriv y hy
  rw [hK, map_smul, smul_eq_mul] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (div_ne_zero hc hF0)
  · exact h

/-- With `dp = 0`, the force balance gives `DB(B) = ∇F/2`. -/
theorem fderiv_field_self (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V)
    (hp : fderiv ℝ p y = 0) :
    fderiv ℝ B y (B y) = (2 : ℝ)⁻¹ • gradient (strengthSq B) y := by
  have hBd : DifferentiableAt ℝ B y :=
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hFd : ∀ w, fderiv ℝ (strengthSq B) y w = 2 * inner ℝ (B y) (fderiv ℝ B y w) := by
    intro w
    have h := hBd.hasFDerivAt.norm_sq
    rw [show strengthSq B = fun z => ‖B z‖ ^ 2 from rfl, h.fderiv]
    simp
  have hgp : gradient p y = 0 := by simp [gradient, hp]
  apply ext_inner_right ℝ
  intro w
  have h1 := inner_fderiv_sub_inner_fderiv B y (B y) w
  rw [heq.balance y hy, hgp, inner_zero_left] at h1
  have h2 := hFd w
  rw [fderiv_eq_inner_gradient, real_inner_comm (fderiv ℝ B y w) (B y)] at h2
  rw [inner_smul_left, RCLike.conj_to_real]
  linarith

/-- The derivative of `T = B/|B|`. -/
theorem fderiv_unitField_apply (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V) (u : E3) :
    fderiv ℝ (unitField B) y u = ‖B y‖⁻¹ • fderiv ℝ B y u +
      (-(‖B y‖ ^ 2)⁻¹ * ((1 / (2 * ‖B y‖)) * fderiv ℝ (strengthSq B) y u)) • B y := by
  have hB : HasFDerivAt B (fderiv ℝ B y) y :=
    ((heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hF : HasFDerivAt (strengthSq B) (fderiv ℝ (strengthSq B) y) y :=
    hB.norm_sq.differentiableAt.hasFDerivAt
  have hF0 : strengthSq B y ≠ 0 := by rw [strengthSq_apply]; exact pow_ne_zero 2 hB0
  have hs : Real.sqrt (strengthSq B y) = ‖B y‖ := by
    rw [strengthSq_apply, Real.sqrt_sq (norm_nonneg _)]
  have hs0 : Real.sqrt (strengthSq B y) ≠ 0 := by rw [hs]; exact hB0
  have hinv := (hasDerivAt_inv hs0).comp_hasFDerivAt y (hF.sqrt hF0)
  have hev : unitField B =ᶠ[𝓝 y]
      fun z => ((fun x : ℝ => x⁻¹) ∘ fun z => Real.sqrt (strengthSq B z)) z • B z :=
    Filter.Eventually.of_forall fun z => by
      show unitField B z = (Real.sqrt (strengthSq B z))⁻¹ • B z
      rw [unitField, strengthSq_apply, Real.sqrt_sq (norm_nonneg _)]
  rw [((hinv.smul hB).congr_of_eventuallyEq hev).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, hs, smul_eq_mul]

/-- The gradient of `f = ½ log F` is `∇F/(2F)`. -/
theorem gradient_logStrength (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V) :
    gradient (logStrength B) y = (2 * strengthSq B y)⁻¹ • gradient (strengthSq B) y := by
  have hB : HasFDerivAt B (fderiv ℝ B y) y :=
    ((heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hF : HasFDerivAt (strengthSq B) (fderiv ℝ (strengthSq B) y) y :=
    hB.norm_sq.differentiableAt.hasFDerivAt
  have hF0 : strengthSq B y ≠ 0 := by rw [strengthSq_apply]; exact pow_ne_zero 2 hB0
  have hlog := (hF.log hF0).const_mul (2⁻¹ : ℝ)
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, inner_smul_left, RCLike.conj_to_real,
    ← fderiv_eq_inner_gradient,
    show logStrength B = fun z => 2⁻¹ * Real.log (strengthSq B z) from rfl, hlog.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- Along the field lines: `∇_T T = ∇f`. -/
theorem fderiv_unitField_self (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {y : E3} (hy : y ∈ V)
    (hyD : s y ∈ D) : fderiv ℝ (unitField B) y (unitField B y) = gradient (logStrength B) y := by
  have heq := hband.equilibrium
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hp := fderiv_pressure_eq_zero hband hleaves hact hy (hzero _ hyD)
  rw [fderiv_unitField_apply heq hy, gradient_logStrength heq hy, unitField, map_smul, map_smul,
    smul_eq_mul, fderiv_strength_field_eq_zero hband hleaves hact hD hzero hy hyD,
    fderiv_field_self heq hy hp, mul_zero, mul_zero, mul_zero, zero_smul, add_zero, smul_smul,
    smul_smul, strengthSq_apply]
  congr 1
  field_simp

/-- The derivative of `|B|⁻¹`. -/
theorem hasFDerivAt_inv_norm (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V) :
    HasFDerivAt (fun z => ‖B z‖⁻¹)
      ((-(‖B y‖ ^ 2)⁻¹ * (1 / (2 * ‖B y‖))) • fderiv ℝ (strengthSq B) y) y := by
  have hB : HasFDerivAt B (fderiv ℝ B y) y :=
    ((heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hF : HasFDerivAt (strengthSq B) (fderiv ℝ (strengthSq B) y) y :=
    hB.norm_sq.differentiableAt.hasFDerivAt
  have hF0 : strengthSq B y ≠ 0 := by rw [strengthSq_apply]; exact pow_ne_zero 2 hB0
  have hs : Real.sqrt (strengthSq B y) = ‖B y‖ := by
    rw [strengthSq_apply, Real.sqrt_sq (norm_nonneg _)]
  have hs0 : Real.sqrt (strengthSq B y) ≠ 0 := by rw [hs]; exact hB0
  have hinv := (hasDerivAt_inv hs0).comp_hasFDerivAt y (hF.sqrt hF0)
  have hev : (fun z => ‖B z‖⁻¹) =ᶠ[𝓝 y]
      ((fun x : ℝ => x⁻¹) ∘ fun z => Real.sqrt (strengthSq B z)) :=
    Filter.Eventually.of_forall fun z => by
      show ‖B z‖⁻¹ = (Real.sqrt (strengthSq B z))⁻¹
      rw [strengthSq_apply, Real.sqrt_sq (norm_nonneg _)]
  refine (hinv.congr_of_eventuallyEq hev).congr_fderiv ?_
  rw [hs, smul_smul]

/-- `div T = 0`: `div B = 0` and `B·∇|B| = 0`. -/
theorem divergence_unitField_eq_zero (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {y : E3} (hy : y ∈ V)
    (hyD : s y ∈ D) : divergence (unitField B) y = 0 := by
  have heq := hband.equilibrium
  have hBd : DifferentiableAt ℝ B y :=
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hn := hasFDerivAt_inv_norm heq hy
  have hfun : unitField B = fun z => ‖B z‖⁻¹ • B z := funext fun z => unitField_apply z
  rw [hfun, divergence_smul hn.differentiableAt hBd, hn.fderiv, heq.solenoidal y hy, mul_zero,
    add_zero, ContinuousLinearMap.smul_apply,
    fderiv_strength_field_eq_zero hband hleaves hact hD hzero hy hyD, smul_zero]

/-- On the band over an open interval of zero speed, `T = B/|B|` and `f = log |B|` satisfy the
Frenet hypotheses. -/
theorem frenetHyp_band (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) :
    FrenetHyp {y | y ∈ V ∧ s y ∈ D} (unitField B) (logStrength B) := by
  have heq := hband.equilibrium
  have hlab := hband.label
  have hWV : {y | y ∈ V ∧ s y ∈ D} ⊆ V := fun y hy => hy.1
  have hBW : ContDiffOn ℝ ∞ B {y | y ∈ V ∧ s y ∈ D} := heq.field_smooth.mono hWV
  have hB0 : ∀ y ∈ {y | y ∈ V ∧ s y ∈ D}, B y ≠ 0 := fun y hy => heq.nonzero y hy.1
  have hn0 : ∀ y ∈ {y | y ∈ V ∧ s y ∈ D}, ‖B y‖ ≠ 0 := fun y hy =>
    norm_ne_zero_iff.mpr (hB0 y hy)
  refine
    { isOpen := hlab.smooth.continuousOn.isOpen_inter_preimage hlab.isOpen hD.2.1
      T_smooth := ?_
      f_smooth := ?_
      unit := fun y hy => ?_
      orth := fun y hy => ?_
      along := fun y hy => fderiv_unitField_self hband hleaves hact hD hzero hy.1 hy.2
      curved := fun y hy => ?_
      solenoidal := fun y hy => divergence_unitField_eq_zero hband hleaves hact hD hzero hy.1 hy.2 }
  · exact ((hBW.norm (𝕜 := ℝ) hB0).inv hn0).smul hBW
  · exact contDiffOn_const.mul ((hBW.norm_sq (𝕜 := ℝ)).log fun y hy => pow_ne_zero 2 (hn0 y hy))
  · rw [unitField, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn0 y hy)]
  · rw [gradient_logStrength heq hy.1, unitField, inner_smul_left, inner_smul_right,
      real_inner_comm (gradient (strengthSq B) y) (B y), ← fderiv_eq_inner_gradient,
      fderiv_strength_field_eq_zero hband hleaves hact hD hzero hy.1 hy.2, mul_zero, mul_zero]
  · rw [gradient_logStrength heq hy.1]
    refine smul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero ?_))
      (strengthGrad_ne_zero hband hleaves hact hD hzero hy.1 hy.2)
    rw [strengthSq_apply]
    exact pow_ne_zero 2 (hn0 y hy)

end

end QS.ResonantBand
