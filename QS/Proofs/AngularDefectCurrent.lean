module

public import QS.Defs.ActionAverage
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-! The current of a smooth equilibrium.

`J = λ B + F⁻¹ (B × ∇p)` with `λ = J·B/F`, and from `div J = 0` the transport of the parallel
coefficient, `B λ = dF(B × ∇p)/F²`. -/

public section

namespace QS

open scoped ContDiff

/-! ### An equilibrium on an open set -/

section Equilibrium

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {x : E3}

theorem IsEquilibrium.strengthSq_pos (hE : IsEquilibrium U B p) (hx : x ∈ U) :
    0 < strengthSq B x := by
  unfold strengthSq
  have := norm_pos_iff.2 (hE.nonzero x hx)
  positivity

theorem IsEquilibrium.contDiffOn_strengthSq (hE : IsEquilibrium U B p) :
    ContDiffOn ℝ ∞ (strengthSq B) U :=
  (contDiff_norm_sq ℝ).comp_contDiffOn hE.field_smooth

theorem IsEquilibrium.contDiffOn_parallelCurrentCoeff (hE : IsEquilibrium U B p) :
    ContDiffOn ℝ ∞ (parallelCurrentCoeff B) U := by
  have : parallelCurrentCoeff B = fun x => inner ℝ (curl B x) (B x) / strengthSq B x := rfl
  rw [this]
  exact ((contDiffOn_curl hE.field_smooth hE.isOpen).inner ℝ hE.field_smooth).div
    hE.contDiffOn_strengthSq fun x hx => (hE.strengthSq_pos hx).ne'

theorem IsEquilibrium.differentiableAt_field (hE : IsEquilibrium U B p) (hx : x ∈ U) :
    DifferentiableAt ℝ B x :=
  (hE.field_smooth.contDiffAt (hE.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem IsEquilibrium.differentiableAt_pressure (hE : IsEquilibrium U B p) (hx : x ∈ U) :
    DifferentiableAt ℝ p x :=
  (hE.pressure_smooth.contDiffAt (hE.isOpen.mem_nhds hx)).differentiableAt (by simp)

end Equilibrium

theorem contDiffOn_angularPairing {U : Set E3} {B K : E3 → E3} (hB : ContDiffOn ℝ ∞ B U)
    (hK : ContDiffOn ℝ ∞ K U) : ContDiffOn ℝ ∞ (angularPairing B K) U :=
  hB.inner ℝ hK

theorem differentiableAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) {x : E}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

section Current

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {x : E3}

/-- The decomposition `J = λ B + F⁻¹ (B × ∇p)` of the current. -/
theorem IsEquilibrium.curl_eq (hE : IsEquilibrium U B p) (hx : x ∈ U) :
    curl B x = parallelCurrentCoeff B x • B x +
      (strengthSq B x)⁻¹ • cross (B x) (gradient p x) := by
  have hF := hE.strengthSq_pos hx
  have key : strengthSq B x • curl B x =
      inner ℝ (curl B x) (B x) • B x + cross (B x) (gradient p x) := by
    rw [← hE.balance x hx, cross_swap (B x) (cross (curl B x) (B x)), cross_cross_eq_left,
      real_inner_self_eq_norm_sq]
    unfold strengthSq
    abel
  have : curl B x = (strengthSq B x)⁻¹ • (strengthSq B x • curl B x) := by
    rw [smul_smul, inv_mul_cancel₀ hF.ne', one_smul]
  rw [this, key, smul_add, smul_smul]
  unfold parallelCurrentCoeff
  rw [div_eq_inv_mul]

/-- `B λ = dF(B × ∇p)/F²`, from `div J = 0`. -/
theorem IsEquilibrium.fderiv_parallelCurrentCoeff (hE : IsEquilibrium U B p) (hx : x ∈ U) :
    fderiv ℝ (parallelCurrentCoeff B) x (B x) =
      fderiv ℝ (strengthSq B) x (cross (B x) (gradient p x)) / strengthSq B x ^ 2 := by
  have hU := hE.isOpen
  have hF := hE.strengthSq_pos hx
  have hB2 : ContDiffAt ℝ 2 B x := (hE.field_smooth.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hp2 : ContDiffAt ℝ 2 p x :=
    (hE.pressure_smooth.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hgp := contDiffOn_gradient hE.pressure_smooth hU
  have hC := contDiffOn_cross hE.field_smooth hgp
  have hFi : ContDiffOn ℝ ∞ (fun y => (strengthSq B y)⁻¹) U :=
    hE.contDiffOn_strengthSq.inv fun y hy => (hE.strengthSq_pos hy).ne'
  have dlam := differentiableAt_of_contDiffOn hE.contDiffOn_parallelCurrentCoeff hU hx
  have dB := differentiableAt_of_contDiffOn hE.field_smooth hU hx
  have dFi := differentiableAt_of_contDiffOn hFi hU hx
  have dC := differentiableAt_of_contDiffOn hC hU hx
  have dgp := differentiableAt_of_contDiffOn hgp hU hx
  have dF := differentiableAt_of_contDiffOn hE.contDiffOn_strengthSq hU hx
  have hdiv0 : divergence (curl B) x = 0 := divergence_curl_eq_zero hB2
  have hev : curl B =ᶠ[nhds x] fun y => parallelCurrentCoeff B y • B y +
      (strengthSq B y)⁻¹ • cross (B y) (gradient p y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hE.curl_eq hy
  rw [divergence_congr hev,
    divergence_add (X := fun y => parallelCurrentCoeff B y • B y)
      (Y := fun y => (strengthSq B y)⁻¹ • cross (B y) (gradient p y)) (dlam.smul dB) (dFi.smul dC),
    divergence_smul dlam dB, divergence_smul dFi dC, divergence_cross dB dgp,
    curl_gradient_eq_zero hp2, hE.solenoidal x hx] at hdiv0
  have hpJ : inner ℝ (gradient p x) (curl B x) = 0 := by
    rw [← hE.balance x hx]; exact inner_cross_self_left _ _
  have hinv : fderiv ℝ (fun y => (strengthSq B y)⁻¹) x (cross (B x) (gradient p x)) =
      -(strengthSq B x ^ 2)⁻¹ * fderiv ℝ (strengthSq B) x (cross (B x) (gradient p x)) := by
    have h := (hasDerivAt_inv hF.ne').comp_hasFDerivAt x dF.hasFDerivAt
    rw [show (fun y => (strengthSq B y)⁻¹) = (fun y : ℝ => y⁻¹) ∘ strengthSq B from rfl, h.fderiv]
    rfl
  rw [hinv, hpJ, inner_zero_right] at hdiv0
  simp only [mul_zero, add_zero, sub_self] at hdiv0
  have h' : fderiv ℝ (parallelCurrentCoeff B) x (B x) =
      (strengthSq B x ^ 2)⁻¹ * fderiv ℝ (strengthSq B) x (cross (B x) (gradient p x)) := by
    linarith
  rw [h', div_eq_inv_mul]

end Current

end QS
