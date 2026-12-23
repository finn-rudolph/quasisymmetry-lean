module

public import QS.Proofs.CoreVariation
public import QS.Defs.NormalJets
public import QS.Defs.RotationJets
public import QS.Defs.Rotation
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.ZeroMomentBracketCross
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination

/-! The frame at a core point with binormal kernel.

At a point `x` of the circle `Γ` with center `o`, unit normal `e` and radius `r`, write
`n = o - x` (so `N = n/r` is the inward normal, `L = e` the binormal, `T ∥ e × (x - o)`),
`M = DB(x)` and `H = p + |B|²/2`. From the first jet of `K = R`, `B ∥ K` on the core,
`[K, B] = 0`, force balance, `dp = 0` on the core, `∇Ψ = B × K`, and the hypothesis of
`BinormalKernelRotation` (rank one with `Hess Ψ e = 0`), `isKernelFrame` derives:

* `c = ∇H = c₀² n` with `B = c₀ R` on the core (`c₀ = F₀/A₀` for the data of
  `CoreActionExtension`);
* `M e = 0`: the whole column of `L` vanishes (this includes `T·ML = 0`);
* `⟨n, M n⟩ = 0` and `⟨e, M n⟩ ≠ 0`: the transverse block is `[[0,0],[δ,0]]`, `δ ≠ 0`;
* `Hess Ψ (w) = (⟨e, M n⟩⟨w, n⟩/r²) n`, i.e. `Hess Ψ = r δ N ⊗ N`, either sign.

The identity `hessian_apply` uses `A/b` times the `L` row and `-A/b` times the `N` row. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

/-- Kernel frame at a core point `x`, with `n = o - x` and `B = c R` there. -/
structure IsKernelFrame (B K : E3 → E3) (p Ψ : E3 → ℝ) (o e : E3) (r c : ℝ) (x : E3) :
    Prop where
  generator_eq : K x = rotationField o e x
  fderiv_generator : ∀ w : E3, fderiv ℝ K x w = cross e w
  field_eq : B x = c • rotationField o e x
  gradient_total : gradient (totalPressure B p) x = c ^ 2 • (o - x)
  strain_binormal : fderiv ℝ B x e = 0
  strain_normal : inner ℝ (o - x) (fderiv ℝ B x (o - x)) = 0
  shear_ne : inner ℝ e (fderiv ℝ B x (o - x)) ≠ 0
  hessian_eq : ∀ w : E3, primitiveHessian Ψ x w =
    (inner ℝ e (fderiv ℝ B x (o - x)) * inner ℝ w (o - x) / r ^ 2) • (o - x)

section Frame

variable {W Γ : Set E3} {B K : E3 → E3} {p Ψ : E3 → ℝ} {o e : E3} {r c : ℝ} {x : E3}

/-- Order zero of the flat agreement. -/
theorem generator_eq_of_matches (hM : MatchesRotationToAllOrders Γ K o e) (hx : x ∈ Γ) :
    K x = rotationField o e x := by
  have h := congrArg (fun T => T 0) (hM x hx 0)
  simp only [iteratedFDeriv_zero_apply, zero_apply, Pi.sub_apply,
    sub_eq_zero] at h
  exact h

/-- Order one of the flat agreement. -/
theorem fderiv_generator_of_matches (hM : MatchesRotationToAllOrders Γ K o e) (hx : x ∈ Γ)
    (hK : DifferentiableAt ℝ K x) (w : E3) : fderiv ℝ K x w = cross e w := by
  have h := congrArg (fun T => T (fun _ => w)) (hM x hx 1)
  simp only [iteratedFDeriv_one_apply, zero_apply] at h
  rw [fderiv_sub hK (differentiableAt_rot o e x), sub_apply,
    fderiv_rot_apply, sub_eq_zero] at h
  exact h

/-- A vector orthogonal to `e` and to `e × (x - o)` is a multiple of `x - o`. -/
theorem smul_eq_of_inner_eq_zero (he : ‖e‖ = 1) (hex : inner ℝ e (x - o) = 0) {v : E3}
    (h1 : inner ℝ v e = 0) (h2 : inner ℝ v (rotationField o e x) = 0) :
    ‖x - o‖ ^ 2 • v = inner ℝ v (o - x) • (o - x) := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hcc : cross e (rotationField o e x) = o - x := by
    rw [rotationField, cross_cross_eq, hex, hee, zero_smul, one_smul, zero_sub, neg_sub]
  have h := smul_of_inner_eq_zero h1 h2
  rwa [hcc, norm_sub_rev] at h

theorem isKernelFrame (hS : Setting W B K p) (hxW : x ∈ W) (hΓ : IsAxisCircle Γ o e r)
    (hx : x ∈ Γ) (hM : MatchesRotationToAllOrders Γ K o e) (hBK : B x = c • K x)
    (hp : fderiv ℝ p x = 0) (hΨ : ContDiffAt ℝ ∞ Ψ x)
    (hgrad : gradient Ψ =ᶠ[𝓝 x] fun y => cross (B y) (K y))
    (hrank : primitiveRank Ψ x = 1) (hker : primitiveHessian Ψ x e = 0) :
    IsKernelFrame B K p Ψ o e r c x := by
  obtain ⟨he, hr, hΓeq⟩ := hΓ
  have hxΓ : inner ℝ (x - o) e = 0 ∧ ‖x - o‖ = r := by
    rw [hΓeq] at hx; exact hx
  have hK0 := generator_eq_of_matches hM hx
  have hfK := fderiv_generator_of_matches hM hx (hS.dK hxW)
  have hRx : rotationField o e x = cross e (x - o) := rfl
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hex : inner ℝ e (x - o) = 0 := by rw [real_inner_comm]; exact hxΓ.1
  have hnorm : ‖x - o‖ ^ 2 = r ^ 2 := by rw [hxΓ.2]
  have hcc : cross e (cross e (x - o)) = o - x := by
    rw [cross_cross_eq, hex, hee, zero_smul, one_smul, zero_sub, neg_sub]
  -- B is a nonzero multiple of K
  have hA := hS.pairing_ne x hxW
  have hKne : K x ≠ 0 := by
    intro h0; apply hA; simp [angularPairing, h0]
  have hc : c ≠ 0 := by
    rintro rfl; apply hA; simp [angularPairing, hBK]
  have hKe : inner ℝ (K x) e = 0 := by rw [hK0, hRx]; exact inner_cross_self_left e (x - o)
  have hKn : inner ℝ (K x) (o - x) = 0 := by
    rw [hK0, hRx, ← neg_sub x o, inner_neg_right, inner_cross_self_right, neg_zero]
  have hBe : inner ℝ (B x) e = 0 := by rw [hBK, inner_smul_left, hKe, mul_zero]
  have hBn : inner ℝ (B x) (o - x) = 0 := by rw [hBK, inner_smul_left, hKn, mul_zero]
  -- `c = DB B = c₀² n`
  have hMK : fderiv ℝ B x (K x) = cross e (B x) := by
    rw [← hS.fderiv_generator_field hxW, hfK]
  have hMB : fderiv ℝ B x (B x) = c ^ 2 • (o - x) := by
    rw [hBK, map_smul, hMK, hBK, cross_smul_right', hK0, hRx, hcc, smul_smul, sq]
  have hgradH : gradient (totalPressure B p) x = c ^ 2 • (o - x) := by
    rw [← hS.field_accel hxW, hMB]
  -- the Hessian at the core
  have hHw : ∀ w : E3, primitiveHessian Ψ x w =
      cross (fderiv ℝ B x w) (K x) + cross (B x) (cross e w) := by
    intro w
    rw [primitiveHessian, hgrad.fderiv_eq,
      QS.ZeroMoment.fderiv_cross_apply (hS.dB hxW) (hS.dK hxW), hfK]
  have hsymm : ∀ v w : E3, inner ℝ (primitiveHessian Ψ x v) w =
      inner ℝ (primitiveHessian Ψ x w) v := fun v w => inner_fderiv_gradient_symm hΨ v w
  -- `M e = 0`
  have hBMe : inner ℝ (B x) (fderiv ℝ B x e) = 0 := by
    have h := hS.fderiv_H hxW e
    rw [hp, zero_apply, zero_add, fderiv_eq_inner_gradient, hgradH,
      inner_smul_left, ← neg_sub, inner_neg_left, real_inner_comm, hex] at h
    simp only [neg_zero, mul_zero] at h
    exact h.symm
  have hKMe : inner ℝ (fderiv ℝ B x e) (K x) = 0 := by
    rw [hBK, inner_smul_left, real_inner_comm] at hBMe
    simpa [hc] using hBMe
  have hcrossMe : cross (fderiv ℝ B x e) (K x) = 0 := by
    have h := hHw e
    rw [hker, cross_self_eq_zero, cross_zero_right, add_zero] at h
    exact h.symm
  have hMe : fderiv ℝ B x e = 0 := by
    have h := norm_cross_sq_eq (fderiv ℝ B x e) (K x)
    rw [hcrossMe, hKMe, norm_zero] at h
    have hK2 : ‖K x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hKne)
    have : ‖fderiv ℝ B x e‖ ^ 2 = 0 := by
      have h' : ‖fderiv ℝ B x e‖ ^ 2 * ‖K x‖ ^ 2 = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd h'' hK2
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  -- the Hessian kills the tangent
  have hHK : primitiveHessian Ψ x (K x) = 0 := by
    rw [hHw, hMK, hBK]
    simp only [cross_smul_left', cross_smul_right']
    rw [cross_swap (cross e (K x)) (K x), smul_neg, neg_add_cancel]
  -- every value of the Hessian is a multiple of `n`
  have hHe' : ∀ w : E3, inner ℝ (primitiveHessian Ψ x w) e = 0 := fun w => by
    rw [hsymm, hker, inner_zero_left]
  have hHK' : ∀ w : E3, inner ℝ (primitiveHessian Ψ x w) (rotationField o e x) = 0 :=
    fun w => by rw [← hK0, hsymm, hHK, inner_zero_left]
  have hpar : ∀ w : E3, r ^ 2 • primitiveHessian Ψ x w =
      inner ℝ (primitiveHessian Ψ x w) (o - x) • (o - x) := fun w => by
    rw [← hnorm]; exact smul_eq_of_inner_eq_zero he hex (hHe' w) (hHK' w)
  -- the normal column
  have hHn : primitiveHessian Ψ x (o - x) = cross (fderiv ℝ B x (o - x)) (K x) := by
    rw [hHw, cross_cross_eq, hBn, hBe, zero_smul, zero_smul, sub_zero, add_zero]
  have hKxe : cross (K x) e = x - o := by
    rw [hK0, hRx, cross_cross_eq_left, hee, hxΓ.1, one_smul, zero_smul, sub_zero]
  have hKxn : cross (K x) (o - x) = r ^ 2 • e := by
    rw [hK0, hRx, cross_cross_eq_left, ← neg_sub x o, inner_neg_right, inner_neg_right, hex,
      real_inner_self_eq_norm_sq, hnorm, neg_zero, zero_smul, zero_sub, neg_smul, neg_neg]
  have hHnn : inner ℝ (primitiveHessian Ψ x (o - x)) (o - x) =
      r ^ 2 * inner ℝ e (fderiv ℝ B x (o - x)) := by
    rw [hHn, inner_cross_eq, hKxn, real_inner_smul_right,
      real_inner_comm e (fderiv ℝ B x (o - x))]
  have hHne : inner ℝ (primitiveHessian Ψ x (o - x)) e =
      -inner ℝ (o - x) (fderiv ℝ B x (o - x)) := by
    rw [hHn, inner_cross_eq, hKxe, ← neg_sub o x, inner_neg_right,
      real_inner_comm (o - x) (fderiv ℝ B x (o - x))]
  have hstrain : inner ℝ (o - x) (fderiv ℝ B x (o - x)) = 0 := by
    have h := hHe' (o - x)
    rw [hHne] at h
    linarith
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hHn' : primitiveHessian Ψ x (o - x) = inner ℝ e (fderiv ℝ B x (o - x)) • (o - x) := by
    have h := hpar (o - x)
    rw [hHnn, mul_smul] at h
    exact smul_right_injective E3 hr2 h
  have hform : ∀ w : E3, primitiveHessian Ψ x w =
      (inner ℝ e (fderiv ℝ B x (o - x)) * inner ℝ w (o - x) / r ^ 2) • (o - x) := by
    intro w
    have h := hpar w
    rw [hsymm, hHn', real_inner_smul_left] at h
    have h' : primitiveHessian Ψ x w = (r ^ 2)⁻¹ • (r ^ 2 • primitiveHessian Ψ x w) := by
      rw [smul_smul, inv_mul_cancel₀ hr2, one_smul]
    rw [h', h, smul_smul, real_inner_comm w (o - x)]
    congr 1
    ring
  have hshear : inner ℝ e (fderiv ℝ B x (o - x)) ≠ 0 := by
    intro h0
    have hzero : primitiveHessian Ψ x = 0 := by
      ext1 w
      rw [hform w, h0, zero_mul, zero_div, zero_smul, zero_apply]
    have hbot : LinearMap.range (primitiveHessian Ψ x).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨w, rfl⟩
      rw [ContinuousLinearMap.coe_coe, hzero, zero_apply]
    rw [primitiveRank, hbot, finrank_bot] at hrank
    exact absurd hrank (by norm_num)
  exact
    { generator_eq := hK0
      fderiv_generator := hfK
      field_eq := by rw [hBK, hK0]
      gradient_total := hgradH
      strain_binormal := hMe
      strain_normal := hstrain
      shear_ne := hshear
      hessian_eq := hform }

end Frame

end QS.CoreBinormal
