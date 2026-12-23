module

public import QS.Proofs.CoreVariation
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroMomentTraceCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The second-order rows for V and the scalar identities.

For the fixed rotation `R = rotationField o e` and `x` in the open set of a `Setting`:
* `fderiv_varV_field`: `DV = -MV - ∇u`, the linearized force equation;
* `divergence_varV`: `div V = 0`;
* `driftH_killed`: `K(DH) = 0`;
* `vard_eq`: `d = U(DH) + VH`;
* `fderiv_vard_field`: `Dd = G·U + P·V - c·∇u` with `G·U = U(D²H)`, `P = 2 Dc`, `c = ∇H`.
The gradient of `u` is `gradient_varu`: `∇u = -Dc R + e × c`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- The second magnetic derivative `D²H = B·∇(DH)`. -/
@[expose] noncomputable def drift2H (B : E3 → E3) (p : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ (driftH B p) x (B x)

namespace Setting

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p) {x : E3}
include hS

theorem c_smooth : ContDiffOn ℝ ∞ (gradient (totalPressure B p)) W :=
  contDiffOn_gradient hS.H_smooth hS.isOpen

theorem dc (hx : x ∈ W) : DifferentiableAt ℝ (gradient (totalPressure B p)) x :=
  (hS.c_smooth.contDiffAt (hS.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem driftH_smooth : ContDiffOn ℝ ∞ (driftH B p) W := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (totalPressure B p)) W :=
    hS.H_smooth.fderiv_of_isOpen hS.isOpen (by simp)
  exact hD.clm_apply hS.field_smooth

theorem driftH_at (hx : x ∈ W) : ContDiffAt ℝ ∞ (driftH B p) x :=
  hS.driftH_smooth.contDiffAt (hS.isOpen.mem_nhds hx)

theorem ddriftH (hx : x ∈ W) : DifferentiableAt ℝ (driftH B p) x :=
  (hS.driftH_at hx).differentiableAt (by simp)

theorem dg (hx : x ∈ W) : DifferentiableAt ℝ (gradient (driftH B p)) x :=
  ((contDiffOn_gradient hS.driftH_smooth hS.isOpen).contDiffAt
    (hS.isOpen.mem_nhds hx)).differentiableAt (by simp)

/-- `DH = ⟨∇H, B⟩`. -/
theorem driftH_eq_inner (y : E3) :
    driftH B p y = inner ℝ (gradient (totalPressure B p) y) (B y) := by
  rw [driftH, fderiv_eq_inner_gradient]

/-- `d(DH)(w) = ⟨∇H, DB w⟩ + ⟨Dc w, B⟩`. -/
theorem fderiv_driftH_apply (hx : x ∈ W) (w : E3) :
    fderiv ℝ (driftH B p) x w =
      inner ℝ (gradient (totalPressure B p) x) (fderiv ℝ B x w) +
        inner ℝ (fderiv ℝ (gradient (totalPressure B p)) x w) (B x) := by
  have e : driftH B p = fun y => inner ℝ (gradient (totalPressure B p) y) (B y) :=
    funext (driftH_eq_inner hS)
  rw [e, fderiv_inner_apply ℝ (hS.dc hx) (hS.dB hx)]

/-- `KH = 0` as `⟨∇H, K⟩ = 0`. -/
theorem inner_c_generator (hx : x ∈ W) :
    inner ℝ (gradient (totalPressure B p) x) (K x) = 0 := by
  rw [← fderiv_eq_inner_gradient, hS.H_killed hx]

/-- `K(DH) = 0`. -/
theorem driftH_killed (hx : x ∈ W) : fderiv ℝ (driftH B p) x (K x) = 0 := by
  have hev : (fun y => inner ℝ (gradient (totalPressure B p) y) (K y)) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hS.inner_c_generator hy
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L (B x)) hev.fderiv_eq
  simp only [fderiv_const_apply, zero_apply] at h
  rw [fderiv_inner_apply ℝ (hS.dc hx) (hS.dK hx), hS.fderiv_generator_field hx] at h
  rw [hS.fderiv_driftH_apply hx,
    inner_fderiv_gradient_symm (hS.H_at hx) (K x) (B x)]
  linarith

/-! ### The gradient of `u` -/

theorem varu_eventually (o e : E3) (hx : x ∈ W) :
    varu B K p o e =ᶠ[𝓝 x]
      fun y => -inner ℝ (gradient (totalPressure B p) y) (rotationField o e y) :=
  Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => by
    rw [hS.varu_eq o e hy, fderiv_eq_inner_gradient]

/-- `du(w) = -⟨∇H, e × w⟩ - ⟨Dc w, R⟩`. -/
theorem fderiv_varu_apply (o e : E3) (hx : x ∈ W) (w : E3) :
    fderiv ℝ (varu B K p o e) x w =
      -(inner ℝ (gradient (totalPressure B p) x) (cross e w) +
        inner ℝ (fderiv ℝ (gradient (totalPressure B p)) x w) (rotationField o e x)) := by
  rw [(hS.varu_eventually o e hx).fderiv_eq, fderiv_fun_neg, neg_apply,
    fderiv_inner_apply ℝ (hS.dc hx) (differentiableAt_rot o e x), fderiv_rot_apply]

/-- `∇u = -Dc R + e × c`. -/
theorem gradient_varu (o e : E3) (hx : x ∈ W) :
    gradient (varu B K p o e) x =
      -fderiv ℝ (gradient (totalPressure B p)) x (rotationField o e x) +
        cross e (gradient (totalPressure B p) x) := by
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, hS.fderiv_varu_apply o e hx, inner_add_left, inner_neg_left,
    inner_fderiv_gradient_symm (hS.H_at hx) w (rotationField o e x),
    inner_cross_skew e (gradient (totalPressure B p) x) w]
  have h1 := real_inner_comm w (cross e (gradient (totalPressure B p) x))
  linarith

/-! ### The derivative of `V` -/

/-- `dV(w) = D²B(w)(R) + DB(e × w) - e × DB w`. -/
theorem fderiv_varV_apply (o e : E3) (hx : x ∈ W) (w : E3) :
    fderiv ℝ (varV B o e) x w =
      fderiv ℝ (fderiv ℝ B) x w (rotationField o e x) + fderiv ℝ B x (cross e w) -
        cross e (fderiv ℝ B x w) := by
  have e1 : varV B o e = fun y => fderiv ℝ B y (rotationField o e y) - crossLeftCLM e (B y) := by
    funext y; rw [varV_eq, crossLeftCLM_apply]
  have h1 := (hS.dDB hx).hasFDerivAt.clm_apply (differentiableAt_rot o e x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => crossLeftCLM e (B y)) ((crossLeftCLM e).comp (fderiv ℝ B x)) x :=
    (crossLeftCLM e).hasFDerivAt.comp x (hS.dB hx).hasFDerivAt
  have h3 : HasFDerivAt (fun y => fderiv ℝ B y (rotationField o e y) - crossLeftCLM e (B y))
      (((fderiv ℝ B x).comp (fderiv ℝ (rotationField o e) x) +
        (fderiv ℝ (fderiv ℝ B) x).flip (rotationField o e x)) -
          (crossLeftCLM e).comp (fderiv ℝ B x)) x := h1.sub h2
  rw [e1, h3.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, crossLeftCLM_apply, fderiv_rot_apply]
  abel

theorem dvarV (o e : E3) (hx : x ∈ W) : DifferentiableAt ℝ (varV B o e) x := by
  have e1 : varV B o e = fun y => fderiv ℝ B y (rotationField o e y) - crossLeftCLM e (B y) := by
    funext y; rw [varV_eq, crossLeftCLM_apply]
  have h1 := (hS.dDB hx).hasFDerivAt.clm_apply (differentiableAt_rot o e x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => crossLeftCLM e (B y)) ((crossLeftCLM e).comp (fderiv ℝ B x)) x :=
    (crossLeftCLM e).hasFDerivAt.comp x (hS.dB hx).hasFDerivAt
  have h3 : HasFDerivAt (fun y => fderiv ℝ B y (rotationField o e y) - crossLeftCLM e (B y))
      (((fderiv ℝ B x).comp (fderiv ℝ (rotationField o e) x) +
        (fderiv ℝ (fderiv ℝ B) x).flip (rotationField o e x)) -
          (crossLeftCLM e).comp (fderiv ℝ B x)) x := h1.sub h2
  rw [e1]
  exact h3.differentiableAt

/-- The derivative of force balance along `w`: `D²B(w)(B) + DB(DB w) = Dc w`. -/
theorem fderiv_accel_apply (hx : x ∈ W) (w : E3) :
    fderiv ℝ (fderiv ℝ B) x w (B x) + fderiv ℝ B x (fderiv ℝ B x w) =
      fderiv ℝ (gradient (totalPressure B p)) x w := by
  have hev : (fun y => fderiv ℝ B y (B y)) =ᶠ[𝓝 x] gradient (totalPressure B p) :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hS.field_accel hy
  have h := congrArg (fun L : E3 →L[ℝ] E3 => L w) hev.fderiv_eq
  rw [fderiv_clm_apply (hS.dDB hx) (hS.dB hx)] at h
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h
  rw [← h]
  abel

/-- `DV = -MV - ∇u`. -/
theorem fderiv_varV_field (o e : E3) (hx : x ∈ W) :
    fderiv ℝ (varV B o e) x (B x) =
      -fderiv ℝ B x (varV B o e x) - gradient (varu B K p o e) x := by
  have hsym := (hS.B_at hx).isSymmSndFDerivAt (by simp) (B x) (rotationField o e x)
  have hacc := hS.fderiv_accel_apply hx (rotationField o e x)
  rw [hS.fderiv_varV_apply o e hx, hsym, hS.gradient_varu o e hx, varV_eq, map_sub,
    hS.field_accel hx, ← hacc]
  abel

/-- `div V = 0`. -/
theorem divergence_varV (o e : E3) (hx : x ∈ W) : divergence (varV B o e) x = 0 := by
  have hdivB : fderiv ℝ (divergence B) x = 0 := by
    have hev : divergence B =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hS.solenoidal y hy
    rw [hev.fderiv_eq, fderiv_const_apply]
  have htr := congrArg (fun L : E3 →L[ℝ] ℝ => L (rotationField o e x))
    ((ZeroMoment.hasFDerivAt_divergence (hS.dDB hx)).fderiv.symm.trans hdivB)
  simp only [ContinuousLinearMap.comp_apply, zero_apply, ZeroMoment.traceCLM_apply] at htr
  have hsym : ∀ w, fderiv ℝ (fderiv ℝ B) x w (rotationField o e x) =
      fderiv ℝ (fderiv ℝ B) x (rotationField o e x) w := fun w =>
    (hS.B_at hx).isSymmSndFDerivAt (by simp) w (rotationField o e x)
  rw [divergence_eq_sum3]
  simp only [partialDeriv, hS.fderiv_varV_apply o e hx, hsym, PiLp.sub_apply, PiLp.add_apply]
  set M := fderiv ℝ B x
  rw [E3.endo_apply_eq M (cross e (EuclideanSpace.single 0 1)) 0,
    E3.endo_apply_eq M (cross e (EuclideanSpace.single 1 1)) 1,
    E3.endo_apply_eq M (cross e (EuclideanSpace.single 2 1)) 2]
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two]
  simp
  linear_combination htr

/-! ### The scalar variations -/

/-- `d = U(DH) + VH`. -/
theorem vard_eq (o e : E3) (hx : x ∈ W) :
    vard B K p o e x =
      fderiv ℝ (driftH B p) x (varU B K o e x) +
        fderiv ℝ (totalPressure B p) x (varV B o e x) := by
  have hk := hS.driftH_killed hx
  rw [hS.fderiv_driftH_apply hx] at hk
  rw [vard, hS.fderiv_varu_apply o e hx, hS.fderiv_driftH_apply hx, fderiv_eq_inner_gradient,
    varV_eq, varU]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [inner_fderiv_gradient_symm (hS.H_at hx) (B x) (rotationField o e x)]
  linear_combination (-coeff B K o e x) * hk

/-- `d(D²H)(w) = ⟨∇(DH), DB w⟩ + ⟨D∇(DH) w, B⟩`. -/
theorem fderiv_drift2H_apply (hx : x ∈ W) (w : E3) :
    fderiv ℝ (drift2H B p) x w =
      inner ℝ (gradient (driftH B p) x) (fderiv ℝ B x w) +
        inner ℝ (fderiv ℝ (gradient (driftH B p)) x w) (B x) := by
  have e : drift2H B p = fun y => inner ℝ (gradient (driftH B p) y) (B y) := by
    funext y; rw [drift2H, fderiv_eq_inner_gradient]
  rw [e, fderiv_inner_apply ℝ (hS.dg hx) (hS.dB hx)]

/-- `Dd = G·U + P·V - c·∇u`, with `G·U = U(D²H)`, `P = 2 Dc` and `c·∇u = du(c)`. -/
theorem fderiv_vard_field (o e : E3) (hx : x ∈ W) :
    fderiv ℝ (vard B K p o e) x (B x) =
      fderiv ℝ (drift2H B p) x (varU B K o e x) +
        2 * inner ℝ (fderiv ℝ (gradient (totalPressure B p)) x (B x)) (varV B o e x) -
          fderiv ℝ (varu B K p o e) x (gradient (totalPressure B p) x) := by
  have hev : vard B K p o e =ᶠ[𝓝 x]
      fun y => inner ℝ (gradient (driftH B p) y) (varU B K o e y) +
        inner ℝ (gradient (totalPressure B p) y) (varV B o e y) :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => by
      rw [hS.vard_eq o e hy, fderiv_eq_inner_gradient, fderiv_eq_inner_gradient]
  -- `⟨g, K⟩ = K(DH) = 0` and `⟨g, V⟩ = d(DH)(V)`
  have hgK : inner ℝ (gradient (driftH B p) x) (K x) = 0 := by
    rw [← fderiv_eq_inner_gradient]; exact hS.driftH_killed hx
  have hgV : inner ℝ (gradient (driftH B p) x) (varV B o e x) =
      inner ℝ (gradient (totalPressure B p) x) (fderiv ℝ B x (varV B o e x)) +
        inner ℝ (fderiv ℝ (gradient (totalPressure B p)) x (varV B o e x)) (B x) := by
    rw [← fderiv_eq_inner_gradient]; exact hS.fderiv_driftH_apply hx _
  have hgsym := inner_fderiv_gradient_symm (hS.driftH_at hx) (B x) (varU B K o e x)
  have hcsym := inner_fderiv_gradient_symm (hS.H_at hx) (varV B o e x) (B x)
  have hcgrad : inner ℝ (gradient (totalPressure B p) x) (gradient (varu B K p o e) x) =
      fderiv ℝ (varu B K p o e) x (gradient (totalPressure B p) x) := by
    rw [fderiv_eq_inner_gradient, real_inner_comm]
  rw [hev.fderiv_eq, fderiv_fun_add ((hS.dg hx).inner ℝ (hS.dvarU o e hx))
      ((hS.dc hx).inner ℝ (hS.dvarV o e hx)), add_apply,
    fderiv_inner_apply ℝ (hS.dg hx) (hS.dvarU o e hx),
    fderiv_inner_apply ℝ (hS.dc hx) (hS.dvarV o e hx),
    hS.fderiv_varU_field o e hx, hS.fderiv_varV_field o e hx, hS.fderiv_drift2H_apply hx]
  simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
  linear_combination hgV - (varu B K p o e x / angularPairing B K x) * hgK + hgsym - hcgrad +
    hcsym

end Setting

end QS.CoreVariation
