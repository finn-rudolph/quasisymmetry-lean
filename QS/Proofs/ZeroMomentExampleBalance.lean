module

public import QS.Proofs.ZeroMomentExampleField
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleResonant
import QS.Proofs.FillingExampleGeometry
import QS.Proofs.RotationExampleAction
import QS.Proofs.JointBoozerFrame
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! Current, force balance and divergence of the signed witness field
`B = rankOneField (ε v²)` on the domain of a signed label:
`curl B = 16 ε v K`, `curl B × B = ∇(p₀ - 32 v³/3)` for `ε = ±1`, `div B = 0`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample Real
open scoped ContDiff

theorem curl_congr' {F G : E3 → E3} {x : E3} (h : F =ᶠ[nhds x] G) : curl F x = curl G x := by
  simp [curl, partialDeriv, h.fderiv_eq]

theorem curl_lincomb {F G : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) (a b : ℝ) :
    curl (fun y => a • F y + b • G y) x = a • curl F x + b • curl G x := by
  have hd : HasFDerivAt (fun y => a • F y + b • G y) (a • fderiv ℝ F x + b • fderiv ℝ G x) x :=
    (hF.hasFDerivAt.const_smul a).add (hG.hasFDerivAt.const_smul b)
  simp only [curl, partialDeriv, hd.fderiv]
  apply ext3 <;> simp <;> ring

/-- The resonant field `K / R²` is curl free and solenoidal off the vertical axis. -/
theorem curl_resonant_of {x : E3} (hq : q x ≠ 0) : curl resonant x = 0 := by
  show curl (fun y : E3 => !₂[-y 1 / q y, y 0 / q y, 0]) x = 0
  rw [curl_vec3 (d3_div (d3_neg (hasFDerivAt_coord1 x)) (hasFDerivAt_q x) hq)
    (d3_div (hasFDerivAt_coord0 x) (hasFDerivAt_q x) hq) (hasFDerivAt_lin3_const 0 x),
    vec3_eq_zero_iff]
  refine ⟨by ring, by ring, ?_⟩
  have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  field_simp
  rw [this]; ring

theorem resonant_eq (y : E3) : resonant y = (q y)⁻¹ • cross north y := by
  rw [cross_north_apply]
  apply ext3 <;> simp [resonant] <;> ring

theorem differentiableAt_resonant {x : E3} (hq : q x ≠ 0) : DifferentiableAt ℝ resonant x := by
  have h1 : DifferentiableAt ℝ (fun y => (q y)⁻¹ • cross north y) x :=
    (((contDiff_q 1).differentiable (by norm_num)) x |>.inv hq).smul
      (contDiff_cross_north.differentiable (by simp) x)
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall resonant_eq)

theorem curl_cross_north (x : E3) : curl (cross north) x = (2 : ℝ) • north := by
  have e : cross north = fun y : E3 => (!₂[-y 1, y 0, 0] : E3) := funext cross_north_apply
  rw [e, curl_vec3 (d3_neg (hasFDerivAt_coord1 x)) (hasFDerivAt_coord0 x)
    (hasFDerivAt_lin3_const 0 x)]
  apply ext3 <;> simp [north] <;> norm_num

/-- `div (rankOneField Ψ) = 0` off the vertical axis for every `C²` primitive. -/
theorem divergence_rankOneField {Ψ : E3 → ℝ} {x : E3} (hq : q x ≠ 0) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    divergence (rankOneField Ψ) x = 0 := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ Ψ) x := hΨ.fderiv_right (by norm_num)
  let T : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : gradient Ψ = fun y => T (fderiv ℝ Ψ y) := rfl
  have hgd : DifferentiableAt ℝ (gradient Ψ) x := by
    rw [hg]; exact T.differentiableAt.comp x (hD.differentiableAt (by norm_num))
  have hKd : DifferentiableAt ℝ (cross north) x := contDiff_cross_north.differentiable (by simp) x
  have hqd : DifferentiableAt ℝ (fun y => (q y)⁻¹) x :=
    ((contDiff_q 1).differentiable (by norm_num)) x |>.inv hq
  have hCd : DifferentiableAt ℝ (fun y => cross (cross north y) (gradient Ψ y)) x := by
    have := (JointBoozer.contDiffAt_cross (n := 1) (contDiff_cross_north.contDiffAt.of_le (by simp))
      (JointBoozer.contDiffAt_gradient (n := 1) hΨ))
    exact this.differentiableAt (by norm_num)
  have e : rankOneField Ψ = fun y => (q y)⁻¹ • cross (cross north y) (gradient Ψ y) + resonant y := by
    funext y
    rw [resonant_eq, rankOneField, smul_add]
  have hX : DifferentiableAt ℝ (fun y => (q y)⁻¹ • cross (cross north y) (gradient Ψ y)) x :=
    hqd.smul hCd
  rw [e, divergence_add (X := fun y => (q y)⁻¹ • cross (cross north y) (gradient Ψ y)) hX
      (differentiableAt_resonant hq),
    divergence_smul hqd hCd, divergence_cross hKd hgd, curl_cross_north,
    curl_gradient_eq_zero hΨ]
  have hres : divergence resonant x = 0 := by
    show divergence (fun y : E3 => !₂[-y 1 / q y, y 0 / q y, 0]) x = 0
    rw [divergence_vec3 (d3_div (d3_neg (hasFDerivAt_coord1 x)) (hasFDerivAt_q x) hq)
      (d3_div (hasFDerivAt_coord0 x) (hasFDerivAt_q x) hq) (hasFDerivAt_lin3_const 0 x)]
    field_simp; ring
  rw [hres, (d3_inv (hasFDerivAt_q x) hq).fderiv, lin3_apply]
  simp only [cross_apply0, cross_apply1, cross_apply2, cross_north_apply, inner_zero_right,
    sub_zero, add_zero, inner_smul_right, inner_eq3, north]
  simp
  have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  field_simp
  rw [this]; ring

namespace IsSignedLabel

variable {W : Set E3} {v : E3 → ℝ} (h : IsSignedLabel W v)
include h

theorem field_decomp (ε : ℝ) {y : E3} (hy : y ∈ W) :
    rankOneField (prim ε v) y =
      ε • rankOneField (fun z => v z ^ 2) y + (1 - ε) • resonant y := by
  have e1 : (fun z => v z ^ 2) = prim 1 v := by funext z; simp [prim]
  rw [e1, h.field_eq ε hy, h.field_eq 1 hy, resonant_eq, cross_smul_right, cross_smul_right]
  module

/-- **The current** `curl B = 16 ε v K`. -/
theorem curl_field (ε : ℝ) {x : E3} (hx : x ∈ W) :
    curl (rankOneField (prim ε v)) x = (16 * ε * v x) • cross north x := by
  have e1 : (fun z => v z ^ 2) = prim 1 v := by funext z; simp [prim]
  have hF : DifferentiableAt ℝ (rankOneField fun z => v z ^ 2) x := by
    rw [e1]
    exact ((h.field_smooth 1).contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [curl_congr' (Filter.eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => h.field_decomp ε hy),
    curl_lincomb hF (differentiableAt_resonant (h.q_ne hx)), h.current x hx,
    curl_resonant_of (h.q_ne hx), smul_zero, add_zero, smul_smul]
  congr 1
  ring

theorem cross_north_field (ε : ℝ) {x : E3} (hx : x ∈ W) :
    cross (cross north x) (rankOneField (prim ε v) x) = -((2 * ε * v x) • gradient v x) := by
  rw [h.field_eq ε hx, cross_smul_right', cross_add_right', cross_self_eq_zero, add_zero,
    cross_cross_eq]
  have hK : inner ℝ (cross north x) (cross north x) = q x := by
    rw [real_inner_self_eq_norm_sq, norm_sq_eq3, cross_north_apply]; simp [q]; ring
  rw [hK, inner_smul_right, h.inner_cross_north_gradient hx, mul_zero, zero_smul, zero_sub,
    smul_neg, smul_smul, inv_mul_cancel₀ (h.q_ne hx), one_smul]

theorem pres_smooth (p₀ : ℝ) : ContDiffOn ℝ ∞ (pres p₀ v) W :=
  contDiffOn_const.sub ((contDiffOn_const.mul (h.smooth.pow 3)).div_const 3)

theorem gradient_pres (p₀ : ℝ) {x : E3} (hx : x ∈ W) :
    gradient (pres p₀ v) x = -((32 * v x ^ 2) • gradient v x) := by
  have h1 : HasFDerivAt (pres p₀ v) (-((32 * v x ^ 2) • fderiv ℝ v x)) x := by
    have h2 := (((h.differentiableAt hx).hasFDerivAt.pow 3).const_mul (32 / 3 : ℝ)).const_sub p₀
    have e : pres p₀ v = fun y => p₀ - 32 / 3 * v y ^ 3 := by funext y; simp only [pres]; ring
    rw [e]
    refine h2.congr_fderiv ?_
    congr 1
    rw [smul_smul]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  rw [map_neg, map_smulₛₗ, toDual_gradient]
  simpa using h1

/-- **Force balance** for `ε = ±1`. -/
theorem balance {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) {x : E3} (hx : x ∈ W) :
    cross (curl (rankOneField (prim ε v)) x) (rankOneField (prim ε v) x) =
      gradient (pres p₀ v) x := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  rw [h.curl_field ε hx, cross_smul_left', h.cross_north_field ε hx, h.gradient_pres p₀ hx,
    smul_neg, smul_smul]
  congr 2
  linear_combination (32 * v x ^ 2) * hε2

theorem divergence_field (ε : ℝ) {x : E3} (hx : x ∈ W) :
    divergence (rankOneField (prim ε v)) x = 0 :=
  divergence_rankOneField (h.q_ne hx)
    (((h.prim_smooth ε).contDiffAt (h.isOpen.mem_nhds hx)).of_le (by simp))

/-- The equilibrium on any open `V ⊆ W`. -/
theorem isEquilibrium {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) {V : Set E3} (hV : IsOpen V)
    (hVW : V ⊆ W) : IsEquilibrium V (rankOneField (prim ε v)) (pres p₀ v) where
  isOpen := hV
  field_smooth := (h.field_smooth ε).mono hVW
  pressure_smooth := (h.pres_smooth p₀).mono hVW
  nonzero := fun x hx => h.field_ne_zero ε (hVW hx)
  solenoidal := fun x hx => h.divergence_field ε (hVW hx)
  balance := fun x hx => h.balance hε p₀ (hVW hx)

end IsSignedLabel

end QS.ZeroMomentExample
