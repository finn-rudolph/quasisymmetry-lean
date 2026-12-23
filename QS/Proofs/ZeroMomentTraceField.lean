module

public import QS.Defs.Equilibrium
public import QS.Defs.PhysicalMoments
public import QS.Proofs.ZeroMomentTraceCalculus
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentBracketIdentity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Field identities for the trace and moment equations.

For a smooth equilibrium on an open `U` (`div B = 0`, `curl B × B = ∇p`), with
`β = D_B B = DB·B` (`fieldAccel`), at every point of `U`:
* `inner_fieldAccel`: `⟨β, v⟩ = dF(v)/2 + dp(v)`, i.e. `β = ∇(F/2 + p)`
  (`fieldAccel_eq_gradient`); hence `Dβ` is self-adjoint (`inner_fderiv_fieldAccel_symm`).
* `fderiv_fieldAccel_apply`: `Dβ u = D²B(u, B) + DB(DB u)`.
* `traceCLM_fderiv_divergence_free`: `tr D²B(v) = d(div B)(v) = 0`.
* `traceCLM_fderiv_fieldAccel`: `tr Dβ = tr (DB)²`.
* `inner_fieldAccel_field`: `⟨β, B⟩ = BF/2`. None uses the core. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- `β = D_B B`, the derivative of `B` along itself. -/
@[expose] noncomputable def fieldAccel (B : E3 → E3) (z : E3) : E3 := fderiv ℝ B z (B z)

/-- `F/2 + p`, whose gradient is `β` in an equilibrium. -/
@[expose] noncomputable def accelPotential (B : E3 → E3) (p : E3 → ℝ) (z : E3) : ℝ :=
  (1 / 2 : ℝ) * strengthSq B z + p z

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}

section Equilibrium

variable (hE : IsEquilibrium U B p)
include hE

theorem contDiffOn_fieldAccel : ContDiffOn ℝ ∞ (fieldAccel B) U :=
  contDiffOn_dir hE.field_smooth hE.field_smooth hE.isOpen

theorem contDiffOn_accelPotential : ContDiffOn ℝ ∞ (accelPotential B p) U :=
  (contDiffOn_const.mul hE.contDiffOn_strengthSq).add hE.pressure_smooth

theorem contDiffAt_of_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E3 → F}
    (hh : ContDiffOn ℝ ∞ h U) {z : E3} (hz : z ∈ U) : ContDiffAt ℝ ∞ h z :=
  hh.contDiffAt (hE.isOpen.mem_nhds hz)

/-- `⟨B, D_B B⟩ = BF/2`. -/
theorem inner_fieldAccel_field {z : E3} (hz : z ∈ U) :
    inner ℝ (fieldAccel B z) (B z) = magneticDerivative B (strengthSq B) z / 2 := by
  have h := Axial.fderiv_strengthSq_apply (hE.differentiableAt_field hz) (B z)
  rw [magneticDerivative, h, fieldAccel, real_inner_comm]
  ring

/-- Force balance: `⟨D_B B, v⟩ = dF(v)/2 + dp(v)`. -/
theorem inner_fieldAccel {z : E3} (hz : z ∈ U) (v : E3) :
    inner ℝ (fieldAccel B z) v = fderiv ℝ (strengthSq B) z v / 2 + fderiv ℝ p z v := by
  have hB := hE.differentiableAt_field hz
  have hbal := inner_fderiv_sub_inner_fderiv B z (B z) v
  rw [hE.balance z hz, ← fderiv_eq_inner_gradient] at hbal
  have hF := Axial.fderiv_strengthSq_apply hB v
  rw [real_inner_comm] at hF
  unfold fieldAccel
  linarith

/-- `β = ∇(F/2 + p)`. -/
theorem fieldAccel_eq_gradient {z : E3} (hz : z ∈ U) :
    fieldAccel B z = gradient (accelPotential B p) z := by
  have hF := (hE.contDiffOn_strengthSq.contDiffAt (hE.isOpen.mem_nhds hz)).differentiableAt
    (by simp)
  have hp := hE.differentiableAt_pressure hz
  have hd : HasFDerivAt (accelPotential B p)
      ((1 / 2 : ℝ) • fderiv ℝ (strengthSq B) z + fderiv ℝ p z) z :=
    (hF.hasFDerivAt.const_mul (1 / 2 : ℝ)).add hp.hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  rw [← fderiv_eq_inner_gradient, hd.fderiv, inner_fieldAccel hE hz]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `Dβ` is self-adjoint. -/
theorem inner_fderiv_fieldAccel_symm {z : E3} (hz : z ∈ U) (a c : E3) :
    inner ℝ (fderiv ℝ (fieldAccel B) z a) c = inner ℝ (fderiv ℝ (fieldAccel B) z c) a := by
  have he : fieldAccel B =ᶠ[𝓝 z] gradient (accelPotential B p) := by
    filter_upwards [hE.isOpen.mem_nhds hz] with y hy
    exact fieldAccel_eq_gradient hE hy
  have hΦ : ContDiffAt ℝ ∞ (accelPotential B p) z :=
    contDiffAt_of_on hE (contDiffOn_accelPotential hE) hz
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ (accelPotential B p)) z :=
    (hΦ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [he.fderiv_eq, inner_fderiv_gradient hdΦ, inner_fderiv_gradient hdΦ,
    hΦ.isSymmSndFDerivAt (by simp) a c]

/-- `Dβ u = D²B(u, B) + DB(DB u)`. -/
theorem fderiv_fieldAccel_apply {z : E3} (hz : z ∈ U) (u : E3) :
    fderiv ℝ (fieldAccel B) z u = fderiv ℝ (fderiv ℝ B) z u (B z) + fderiv ℝ B z (fderiv ℝ B z u) := by
  have hBz : ContDiffAt ℝ ∞ B z := contDiffAt_of_on hE hE.field_smooth hz
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h : fderiv ℝ (fieldAccel B) z =
      (fderiv ℝ B z).comp (fderiv ℝ B z) + (fderiv ℝ (fderiv ℝ B) z).flip (B z) :=
    fderiv_clm_apply hdD (hE.differentiableAt_field hz)
  rw [h]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

/-- `tr D²B(v) = d(div B)(v) = 0`. -/
theorem traceCLM_fderiv_divergence_free {z : E3} (hz : z ∈ U) (v : E3) :
    traceCLM (fderiv ℝ (fderiv ℝ B) z v) = 0 := by
  have hBz : ContDiffAt ℝ ∞ B z := contDiffAt_of_on hE hE.field_smooth hz
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h0 : divergence B =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hE.isOpen.mem_nhds hz] with y hy
    exact hE.solenoidal y hy
  have h1 := (hasFDerivAt_divergence hdD).congr_of_eventuallyEq h0.symm
  have h2 := h1.unique (hasFDerivAt_const (0 : ℝ) z)
  have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h2
  simpa using h3

/-- `tr Dβ = tr (DB)²`, since `tr D²B(·, B) = d(div B)(B) = 0`. -/
theorem traceCLM_fderiv_fieldAccel {z : E3} (hz : z ∈ U) :
    traceCLM (fderiv ℝ (fieldAccel B) z) = traceCLM ((fderiv ℝ B z).comp (fderiv ℝ B z)) := by
  have hBz : ContDiffAt ℝ ∞ B z := contDiffAt_of_on hE hE.field_smooth hz
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h : fderiv ℝ (fieldAccel B) z =
      (fderiv ℝ B z).comp (fderiv ℝ B z) + (fderiv ℝ (fderiv ℝ B) z).flip (B z) :=
    fderiv_clm_apply hdD (hE.differentiableAt_field hz)
  have hs : (fderiv ℝ (fderiv ℝ B) z).flip (B z) = fderiv ℝ (fderiv ℝ B) z (B z) := by
    ext1 u
    rw [ContinuousLinearMap.flip_apply, hBz.isSymmSndFDerivAt (by simp) u (B z)]
  rw [h, map_add, hs, traceCLM_fderiv_divergence_free hE hz, add_zero]

end Equilibrium

end QS.ZeroMoment
