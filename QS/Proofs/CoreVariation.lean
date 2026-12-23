module

public import QS.Defs.AngularAction
public import QS.Defs.ActionAverage
public import QS.Defs.RotationMatch
public import Mathlib.Analysis.Calculus.VectorField
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroMomentTraceCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The two variations near a circular core.

Shared by `BinormalTraceRotation`, `BinormalKernelRotation` and `ZeroHessianRotation`. The
comparison rotation `R = rotationField o e` is an arbitrary **fixed** affine field
`x ↦ e × (x - o)`: neither `e` nor `o` is differentiated, so a rotation fitted orbit by orbit
in `ZeroHessianRotation` is held fixed in every spatial derivative here. No unit length, no
relation of `R` with `K` and no binormal test is assumed.

Notation: `D = B·∇`, `M = DB`, `H = p + F/2`, `c = ∇H = DB B`, `A = B·K`,
`a = (B·R)/A`, `U = aK - R`, `V = [R, B] = DB R - DR B`, `u = UH`, `d = Du`.

* `Setting W B K p`: the local hypotheses on an open set `W` (smooth fields, `div B = 0`, force
  balance, `[K, B] = 0`, `div K = 0`, `KF = Kp = KA = 0`, `DA = 0`, `A ≠ 0`).
  `QS/Proofs/CoreVariationCore.lean` supplies it near the core from the data of
  `CoreActionExtension`.
* Vector identities including `fderiv_varU_field`, `fderiv_varV_field`, `inner_field_varU`,
  `inner_field_varV`, `pairing_mul_divergence_varU`, `divergence_varV`; also
  `fderiv_coeff_field` (`Da = -u/A`) and `field_accel` (`DB B = ∇H`).
* Scalar identities including `varu_eq`, `vard_eq`, `fderiv_vard_field`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-! ### The variations -/

/-- Total pressure `H = p + F/2`. -/
@[expose] noncomputable def totalPressure (B : E3 → E3) (p : E3 → ℝ) (x : E3) : ℝ :=
  p x + strengthSq B x / 2

/-- The coefficient `a = (B·R)/A`. -/
@[expose] noncomputable def coeff (B K : E3 → E3) (o e : E3) (x : E3) : ℝ :=
  inner ℝ (B x) (rotationField o e x) / angularPairing B K x

/-- The first variation `U = aK - R`. -/
@[expose] noncomputable def varU (B K : E3 → E3) (o e : E3) (x : E3) : E3 :=
  coeff B K o e x • K x - rotationField o e x

/-- The second variation `V = [R, B] = DB R - DR B`. -/
@[expose] noncomputable def varV (B : E3 → E3) (o e : E3) (x : E3) : E3 :=
  VectorField.lieBracket ℝ (rotationField o e) B x

/-- The scalar `u = UH`. -/
@[expose] noncomputable def varu (B K : E3 → E3) (p : E3 → ℝ) (o e : E3) (x : E3) : ℝ :=
  fderiv ℝ (totalPressure B p) x (varU B K o e x)

/-- The scalar `d = Du`. -/
@[expose] noncomputable def vard (B K : E3 → E3) (p : E3 → ℝ) (o e : E3) (x : E3) : ℝ :=
  fderiv ℝ (varu B K p o e) x (B x)

/-- The magnetic derivative `DH = B·∇H`. -/
@[expose] noncomputable def driftH (B : E3 → E3) (p : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ (totalPressure B p) x (B x)

/-- The local hypotheses for the variation identities on an open set `W`. -/
structure Setting (W : Set E3) (B K : E3 → E3) (p : E3 → ℝ) : Prop where
  isOpen : IsOpen W
  field_smooth : ContDiffOn ℝ ∞ B W
  pressure_smooth : ContDiffOn ℝ ∞ p W
  generator_smooth : ContDiffOn ℝ ∞ K W
  solenoidal : ∀ x ∈ W, divergence B x = 0
  balance : ∀ x ∈ W, cross (curl B x) (B x) = gradient p x
  commute : ∀ x ∈ W, VectorField.lieBracket ℝ K B x = 0
  generator_solenoidal : ∀ x ∈ W, divergence K x = 0
  strength_killed : ∀ x ∈ W, fderiv ℝ (strengthSq B) x (K x) = 0
  pressure_killed : ∀ x ∈ W, fderiv ℝ p x (K x) = 0
  pairing_killed : ∀ x ∈ W, fderiv ℝ (angularPairing B K) x (K x) = 0
  pairing_transport : ∀ x ∈ W, fderiv ℝ (angularPairing B K) x (B x) = 0
  pairing_ne : ∀ x ∈ W, angularPairing B K x ≠ 0

/-- The hypotheses restrict to open subsets. -/
theorem Setting.mono {W W' : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (h : Setting W B K p)
    (hW' : IsOpen W') (hsub : W' ⊆ W) : Setting W' B K p where
  isOpen := hW'
  field_smooth := h.field_smooth.mono hsub
  pressure_smooth := h.pressure_smooth.mono hsub
  generator_smooth := h.generator_smooth.mono hsub
  solenoidal x hx := h.solenoidal x (hsub hx)
  balance x hx := h.balance x (hsub hx)
  commute x hx := h.commute x (hsub hx)
  generator_solenoidal x hx := h.generator_solenoidal x (hsub hx)
  strength_killed x hx := h.strength_killed x (hsub hx)
  pressure_killed x hx := h.pressure_killed x (hsub hx)
  pairing_killed x hx := h.pairing_killed x (hsub hx)
  pairing_transport x hx := h.pairing_transport x (hsub hx)
  pairing_ne x hx := h.pairing_ne x (hsub hx)

/-! ### The fixed rotation -/

private theorem hasFDerivAt_rot (o e x : E3) :
    HasFDerivAt (rotationField o e) (crossLeftCLM e) x := by
  have h : rotationField o e = fun y => crossLeftCLM e (y - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  rw [h]
  exact (crossLeftCLM e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)

private theorem fderiv_rot (o e x : E3) : fderiv ℝ (rotationField o e) x = crossLeftCLM e :=
  (hasFDerivAt_rot o e x).fderiv

theorem fderiv_rot_apply (o e x w : E3) : fderiv ℝ (rotationField o e) x w = cross e w := by
  rw [fderiv_rot, crossLeftCLM_apply]

theorem differentiableAt_rot (o e x : E3) : DifferentiableAt ℝ (rotationField o e) x :=
  (hasFDerivAt_rot o e x).differentiableAt

theorem contDiff_rot (o e : E3) : ContDiff ℝ ∞ (rotationField o e) :=
  contDiff_rotationField o e

/-- Skewness of `w ↦ e × w`. -/
theorem inner_cross_skew (e v w : E3) : inner ℝ v (cross e w) = -inner ℝ w (cross e v) := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

theorem inner_cross_same (e v : E3) : inner ℝ v (cross e v) = 0 := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

theorem varV_eq (B : E3 → E3) (o e x : E3) :
    varV B o e x = fderiv ℝ B x (rotationField o e x) - cross e (B x) := by
  rw [varV, VectorField.lieBracket, fderiv_rot_apply]

/-! ### Calculus helpers -/

theorem hasFDerivAt_div' {c d : E3 → ℝ} {c' d' : E3 →L[ℝ] ℝ} {x : E3} (hc : HasFDerivAt c c' x)
    (hd : HasFDerivAt d d' x) (h0 : d x ≠ 0) :
    HasFDerivAt (fun y => c y / d y) ((d x)⁻¹ • c' - (c x / d x ^ 2) • d') x := by
  have hinv : HasFDerivAt (fun y => (d y)⁻¹) ((-(d x ^ 2)⁻¹) • d') x :=
    (hasDerivAt_inv h0).comp_hasFDerivAt x hd
  have h := hc.mul hinv
  have e : (fun y => c y / d y) = fun y => c y * (d y)⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [e]
  convert h using 1
  ext w
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The Hessian of a smooth function is symmetric. -/
theorem inner_fderiv_gradient_symm {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (v w : E3) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ (fderiv ℝ (gradient f) x w) v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (gradient f) x := by
    have : gradient f = fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f y) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt.comp x hd
  have key : ∀ a b : E3, inner ℝ (fderiv ℝ (gradient f) x a) b = fderiv ℝ (fderiv ℝ f) x a b := by
    intro a b
    have h1 : HasFDerivAt (fun y => inner ℝ (gradient f y) b)
        ((innerSL ℝ b).comp (fderiv ℝ (gradient f) x)) x := by
      have := (innerSL ℝ b).hasFDerivAt.comp x hg.hasFDerivAt
      convert this using 1
      funext y; simp [real_inner_comm]
    have h2 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    have h3 : (fun y => inner ℝ (gradient f y) b) = fun y => fderiv ℝ f y b := by
      funext y; rw [fderiv_eq_inner_gradient]
    rw [h3] at h1
    have := congrArg (fun T => T a) (h1.unique h2)
    rw [real_inner_comm]
    simpa using this
  rw [key, key]
  exact hf.isSymmSndFDerivAt (by simp) v w

/-- `dF(w) = 2 ⟨B, DB w⟩`. -/
theorem fderiv_strengthSq_apply' {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x) (w : E3) :
    fderiv ℝ (strengthSq B) x w = 2 * inner ℝ (B x) (fderiv ℝ B x w) := by
  have h := hB.hasFDerivAt.norm_sq
  have hF : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
  rw [hF, h.fderiv]
  simp

/-- `dA(w) = ⟨B, DK w⟩ + ⟨DB w, K⟩`. -/
theorem fderiv_pairing_apply {B K : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (hK : DifferentiableAt ℝ K x) (w : E3) :
    fderiv ℝ (angularPairing B K) x w =
      inner ℝ (B x) (fderiv ℝ K x w) + inner ℝ (fderiv ℝ B x w) (K x) := by
  have e : angularPairing B K = fun y => inner ℝ (B y) (K y) := rfl
  rw [e, fderiv_inner_apply ℝ hB hK]

/-- The rotation is divergence free. -/
theorem divergence_sub_rot {X : E3 → E3} {o e x : E3} (hX : DifferentiableAt ℝ X x) :
    divergence (fun y => X y - rotationField o e y) x = divergence X x := by
  simp only [divergence_eq_sum3, partialDeriv]
  rw [fderiv_fun_sub hX (differentiableAt_rot o e x)]
  simp [fderiv_rot_apply, cross_apply_zero, cross_apply_one, cross_apply_two]

/-! ### The setting -/

namespace Setting

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p) {x : E3}
include hS

theorem B_at (hx : x ∈ W) : ContDiffAt ℝ ∞ B x :=
  hS.field_smooth.contDiffAt (hS.isOpen.mem_nhds hx)

theorem K_at (hx : x ∈ W) : ContDiffAt ℝ ∞ K x :=
  hS.generator_smooth.contDiffAt (hS.isOpen.mem_nhds hx)

theorem p_at (hx : x ∈ W) : ContDiffAt ℝ ∞ p x :=
  hS.pressure_smooth.contDiffAt (hS.isOpen.mem_nhds hx)

theorem H_smooth : ContDiffOn ℝ ∞ (totalPressure B p) W := by
  have e : totalPressure B p = fun y => p y + ‖B y‖ ^ 2 / 2 := rfl
  rw [e]
  exact hS.pressure_smooth.add ((hS.field_smooth.norm_sq ℝ).div_const 2)

theorem H_at (hx : x ∈ W) : ContDiffAt ℝ ∞ (totalPressure B p) x :=
  hS.H_smooth.contDiffAt (hS.isOpen.mem_nhds hx)

theorem dB (hx : x ∈ W) : DifferentiableAt ℝ B x := (hS.B_at hx).differentiableAt (by simp)

theorem dK (hx : x ∈ W) : DifferentiableAt ℝ K x := (hS.K_at hx).differentiableAt (by simp)

theorem dp (hx : x ∈ W) : DifferentiableAt ℝ p x := (hS.p_at hx).differentiableAt (by simp)

theorem dH (hx : x ∈ W) : DifferentiableAt ℝ (totalPressure B p) x :=
  (hS.H_at hx).differentiableAt (by simp)

theorem dDB (hx : x ∈ W) : DifferentiableAt ℝ (fderiv ℝ B) x :=
  ((hS.B_at hx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

theorem dA (hx : x ∈ W) : DifferentiableAt ℝ (angularPairing B K) x := by
  have e : angularPairing B K = fun y => inner ℝ (B y) (K y) := rfl
  rw [e]; exact (hS.dB hx).inner ℝ (hS.dK hx)

/-- `dH(w) = dp(w) + ⟨B, DB w⟩`. -/
theorem fderiv_H (hx : x ∈ W) (w : E3) :
    fderiv ℝ (totalPressure B p) x w = fderiv ℝ p x w + inner ℝ (B x) (fderiv ℝ B x w) := by
  have e : totalPressure B p = p + (1 / 2 : ℝ) • strengthSq B := by
    funext y; simp only [totalPressure, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hF : DifferentiableAt ℝ (strengthSq B) x := ((hS.B_at hx).norm_sq ℝ).differentiableAt (by simp)
  have h := (hS.dp hx).hasFDerivAt.add (hF.hasFDerivAt.const_smul (1 / 2 : ℝ))
  rw [e, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_strengthSq_apply' (hS.dB hx)]
  ring

/-- `⟨B, DB K⟩ = KF/2 = 0`. -/
theorem inner_field_accel_generator (hx : x ∈ W) :
    inner ℝ (B x) (fderiv ℝ B x (K x)) = 0 := by
  have h := hS.strength_killed x hx
  rw [fderiv_strengthSq_apply' (hS.dB hx)] at h
  linarith

/-- `KH = 0`. -/
theorem H_killed (hx : x ∈ W) : fderiv ℝ (totalPressure B p) x (K x) = 0 := by
  rw [hS.fderiv_H hx, hS.pressure_killed x hx, hS.inner_field_accel_generator hx, add_zero]

/-- `DK = DB K` from `[K, B] = 0`. -/
theorem fderiv_generator_field (hx : x ∈ W) : fderiv ℝ K x (B x) = fderiv ℝ B x (K x) := by
  have h := hS.commute x hx
  rw [VectorField.lieBracket, sub_eq_zero] at h
  exact h.symm

/-- Force balance in the form `DB B = ∇H`. -/
theorem field_accel (hx : x ∈ W) : fderiv ℝ B x (B x) = gradient (totalPressure B p) x := by
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, hS.fderiv_H hx]
  have hanti := inner_fderiv_sub_inner_fderiv B x (B x) w
  rw [hS.balance x hx, ← fderiv_eq_inner_gradient,
    real_inner_comm (B x) (fderiv ℝ B x w)] at hanti
  linarith

/-! ### The coefficient `a` -/

theorem hasFDerivAt_coeff (o e : E3) (hx : x ∈ W) :
    HasFDerivAt (coeff B K o e)
      ((angularPairing B K x)⁻¹ • fderiv ℝ (fun y => inner ℝ (B y) (rotationField o e y)) x -
        (inner ℝ (B x) (rotationField o e x) / angularPairing B K x ^ 2) •
          fderiv ℝ (angularPairing B K) x) x := by
  have hN : DifferentiableAt ℝ (fun y => inner ℝ (B y) (rotationField o e y)) x :=
    (hS.dB hx).inner ℝ (differentiableAt_rot o e x)
  exact hasFDerivAt_div' hN.hasFDerivAt (hS.dA hx).hasFDerivAt (hS.pairing_ne x hx)

theorem dcoeff (o e : E3) (hx : x ∈ W) : DifferentiableAt ℝ (coeff B K o e) x :=
  (hS.hasFDerivAt_coeff o e hx).differentiableAt

/-- `A · da(w) = ⟨B, e × w⟩ + ⟨DB w, R⟩ - a dA(w)`. -/
theorem pairing_mul_fderiv_coeff (o e : E3) (hx : x ∈ W) (w : E3) :
    angularPairing B K x * fderiv ℝ (coeff B K o e) x w =
      inner ℝ (B x) (cross e w) + inner ℝ (fderiv ℝ B x w) (rotationField o e x) -
        coeff B K o e x * fderiv ℝ (angularPairing B K) x w := by
  rw [(hS.hasFDerivAt_coeff o e hx).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ (hS.dB hx) (differentiableAt_rot o e x), fderiv_rot_apply]
  have h0 := hS.pairing_ne x hx
  simp only [coeff]
  field_simp

/-- `u = UH = -RH`. -/
theorem varu_eq (o e : E3) (hx : x ∈ W) :
    varu B K p o e x = -fderiv ℝ (totalPressure B p) x (rotationField o e x) := by
  rw [varu, varU, map_sub, map_smul, hS.H_killed hx, smul_zero, zero_sub]

/-- `Da = -u/A`. -/
theorem fderiv_coeff_field (o e : E3) (hx : x ∈ W) :
    fderiv ℝ (coeff B K o e) x (B x) = -varu B K p o e x / angularPairing B K x := by
  have h := hS.pairing_mul_fderiv_coeff o e hx (B x)
  rw [inner_cross_same, hS.pairing_transport x hx, hS.field_accel hx,
    ← fderiv_eq_inner_gradient] at h
  rw [hS.varu_eq o e hx, neg_neg]
  have h0 := hS.pairing_ne x hx
  field_simp
  linarith

/-- `A Ka = K(B·R)`. -/
theorem pairing_mul_fderiv_coeff_generator (o e : E3) (hx : x ∈ W) :
    angularPairing B K x * fderiv ℝ (coeff B K o e) x (K x) =
      inner ℝ (B x) (cross e (K x)) + inner ℝ (fderiv ℝ B x (K x)) (rotationField o e x) := by
  rw [hS.pairing_mul_fderiv_coeff o e hx (K x), hS.pairing_killed x hx, mul_zero, sub_zero]

/-! ### Equations for the variations -/

/-- `B·U = 0`. -/
theorem inner_field_varU (o e : E3) (hx : x ∈ W) : inner ℝ (B x) (varU B K o e x) = 0 := by
  have h0 := hS.pairing_ne x hx
  have hA : inner ℝ (B x) (K x) = angularPairing B K x := rfl
  rw [varU, inner_sub_right, inner_smul_right, hA, coeff, div_mul_cancel₀ _ h0, sub_self]

theorem dsmulK (o e : E3) (hx : x ∈ W) :
    DifferentiableAt ℝ (fun y => coeff B K o e y • K y) x :=
  (hS.dcoeff o e hx).smul (hS.dK hx)

theorem dvarU (o e : E3) (hx : x ∈ W) : DifferentiableAt ℝ (varU B K o e) x :=
  (hS.dsmulK o e hx).sub (differentiableAt_rot o e x)

/-- `dU(w) = da(w) K + a DK w - e × w`. -/
theorem fderiv_varU_apply (o e : E3) (hx : x ∈ W) (w : E3) :
    fderiv ℝ (varU B K o e) x w =
      fderiv ℝ (coeff B K o e) x w • K x + coeff B K o e x • fderiv ℝ K x w - cross e w := by
  have e1 : varU B K o e = fun y => coeff B K o e y • K y - rotationField o e y := rfl
  rw [e1, fderiv_fun_sub (hS.dsmulK o e hx) (differentiableAt_rot o e x),
    fderiv_fun_smul (hS.dcoeff o e hx) (hS.dK hx)]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [fderiv_rot_apply]
  abel

/-- `DU = MU + V - (u/A) K`. -/
theorem fderiv_varU_field (o e : E3) (hx : x ∈ W) :
    fderiv ℝ (varU B K o e) x (B x) =
      fderiv ℝ B x (varU B K o e x) + varV B o e x -
        (varu B K p o e x / angularPairing B K x) • K x := by
  rw [hS.fderiv_varU_apply o e hx, hS.fderiv_coeff_field o e hx, hS.fderiv_generator_field hx,
    varV_eq, varU, map_sub, map_smul, neg_div, neg_smul]
  abel

/-- `B·V = -UF/2`. -/
theorem inner_field_varV (o e : E3) (hx : x ∈ W) :
    inner ℝ (B x) (varV B o e x) = -fderiv ℝ (strengthSq B) x (varU B K o e x) / 2 := by
  rw [varV_eq, inner_sub_right, inner_cross_same, sub_zero,
    fderiv_strengthSq_apply' (hS.dB hx), varU, map_sub, map_smul, inner_sub_right,
    inner_smul_right, hS.inner_field_accel_generator hx]
  ring

/-- `A div U = K·V + UA - (L_K B♭)(U)`. -/
theorem pairing_mul_divergence_varU (o e : E3) (hx : x ∈ W) :
    angularPairing B K x * divergence (varU B K o e) x =
      inner ℝ (K x) (varV B o e x) + fderiv ℝ (angularPairing B K) x (varU B K o e x) -
        lieMagneticForm B K x (varU B K o e x) := by
  have e1 : varU B K o e = fun y => coeff B K o e y • K y - rotationField o e y := rfl
  have hdiv : divergence (varU B K o e) x = fderiv ℝ (coeff B K o e) x (K x) := by
    rw [e1, divergence_sub_rot (X := fun y => coeff B K o e y • K y) (hS.dsmulK o e hx),
      divergence_smul (hS.dcoeff o e hx) (hS.dK hx), hS.generator_solenoidal x hx, mul_zero,
      add_zero]
  rw [hdiv, hS.pairing_mul_fderiv_coeff_generator o e hx,
    fderiv_pairing_apply (hS.dB hx) (hS.dK hx), lieMagneticForm, varV_eq]
  have hskew := inner_cross_skew e (K x) (B x)
  rw [varU]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (K x) (fderiv ℝ B x (rotationField o e x))]
  linear_combination hskew

end Setting

end QS.CoreVariation
