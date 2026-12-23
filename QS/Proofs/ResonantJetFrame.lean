module

public import QS.Proofs.ResonantBandCommute
import QS.Proofs.ResonantBandRates
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! The unnormalized Frenet frame for the two local identities in `ResonantAzimuthal`.
Here `K = ∇f`, `V = T × K`, `w = |K|²`, `x = k'/k`, `τ` is torsion and `l` is
the twist λ. Both transverse vectors have squared length `w`. -/

public section

namespace QS.ResonantBand

open InnerProductSpace
open scoped ContDiff

/-- Directional derivative of a scalar field. -/
noncomputable abbrev D (U : E3 → E3) (g : E3 → ℝ) (z : E3) : ℝ :=
  fderiv ℝ g z (U z)

/-- First derivatives in the frame. The first letter in `tK` etc.
indicates the direction of differentiation. -/
structure JetFrame (W : Set E3) (T K V : E3 → E3) (w x τ l : E3 → ℝ) : Prop where
  isOpen : IsOpen W
  tSmooth : ContDiffOn ℝ ∞ T W
  kSmooth : ContDiffOn ℝ ∞ K W
  vSmooth : ContDiffOn ℝ ∞ V W
  wSmooth : ContDiffOn ℝ ∞ w W
  xSmooth : ContDiffOn ℝ ∞ x W
  τSmooth : ContDiffOn ℝ ∞ τ W
  lSmooth : ContDiffOn ℝ ∞ l W
  unit : ∀ z ∈ W, ‖T z‖ = 1
  orth : ∀ z ∈ W, inner ℝ (T z) (K z) = 0
  vEq : V = fun z => cross (T z) (K z)
  wEq : w = fun z => ‖K z‖ ^ 2
  wNe : ∀ z ∈ W, w z ≠ 0
  tT : ∀ z ∈ W, fderiv ℝ T z (T z) = K z
  tK : ∀ z ∈ W, fderiv ℝ K z (T z) = (-w z) • T z + x z • K z + τ z • V z
  tV : ∀ z ∈ W, fderiv ℝ V z (T z) = (-τ z) • K z + x z • V z
  kT : ∀ z ∈ W, fderiv ℝ T z (K z) = (-x z) • K z + (l z - τ z) • V z
  vT : ∀ z ∈ W, fderiv ℝ T z (V z) = (-τ z) • K z + x z • V z

namespace FrenetHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrenetHyp W T f) {z : E3}

include h

private theorem expand_frame (hz : z ∈ W) (v : E3) :
    v = inner ℝ v (T z) • T z +
      (inner ℝ v (gradient f z) / curvSq f z) • gradient f z +
      (inner ℝ v (cross (T z) (gradient f z)) / curvSq f z) • cross (T z) (gradient f z) := by
  have hk := h.normκ_ne_zero hz
  have hn : ‖‖gradient f z‖⁻¹ • gradient f z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk]
  have ho : inner ℝ (T z) (‖gradient f z‖⁻¹ • gradient f z) = 0 := by
    rw [inner_smul_right, h.orth z hz, mul_zero]
  have e := eq_frame_sum (h.unit z hz) hn ho v
  rw [cross_smul_right', inner_smul_right, inner_smul_right, smul_smul, smul_smul] at e
  rw [curvSq_apply, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact e.trans (by module)

private theorem jet_tK (hz : z ∈ W) :
    fderiv ℝ (gradient f) z (T z) =
      (-curvSq f z) • T z + frenetRate T f z • gradient f z +
      frenetTorsion T f z • cross (T z) (gradient f z) := by
  have ht := h.inner_fderiv_T_κ hz (T z)
  rw [h.along z hz, real_inner_self_eq_norm_sq, real_inner_comm] at ht
  have h1 : inner ℝ (fderiv ℝ (gradient f) z (T z)) (T z) = -curvSq f z := by
    rw [curvSq_apply]
    linarith
  conv_lhs => rw [h.expand_frame hz (fderiv ℝ (gradient f) z (T z))]
  rw [h1, real_inner_comm (gradient f z) (fderiv ℝ (gradient f) z (T z)),
    frenetRate_apply, frenetTorsion_apply, inner_smul_right, curvSq_apply]
  congr 2
  have hk := h.normκ_ne_zero hz
  field_simp

private theorem jet_vT (hz : z ∈ W) :
    fderiv ℝ T z (cross (T z) (gradient f z)) =
      (-frenetTorsion T f z) • gradient f z + frenetRate T f z • cross (T z) (gradient f z) := by
  rw [h.fderiv_T_cross_κ hz, h.jet_tK hz, cross_add_right', cross_add_right',
    cross_smul_right', cross_smul_right', cross_smul_right', cross_self_eq_zero, cross_cross_eq,
    h.orth z hz, real_inner_self_eq_norm_sq, h.unit z hz, one_pow]
  module

private theorem jet_kT (hz : z ∈ W) :
    fderiv ℝ T z (gradient f z) =
      (-frenetRate T f z) • gradient f z +
      (frenetTwist T z - frenetTorsion T f z) • cross (T z) (gradient f z) := by
  have hk : curvSq f z ≠ 0 := by rw [curvSq_apply]; exact pow_ne_zero 2 (h.normκ_ne_zero hz)
  have ht : inner ℝ (fderiv ℝ T z (gradient f z)) (T z) = 0 := by
    rw [real_inner_comm, h.inner_T_fderiv_T hz]
  have hn := h.inner_fderiv_T_κ_add hz (gradient f z)
  have h1 : inner ℝ (fderiv ℝ T z (gradient f z)) (gradient f z) / curvSq f z =
      -frenetRate T f z := by
    rw [frenetRate_apply, ← curvSq_apply, ← neg_div]
    exact congrArg (· / curvSq f z) (eq_neg_of_add_eq_zero_left hn)
  have h2 := inner_fderiv_sub_inner_fderiv T z (gradient f z) (cross (T z) (gradient f z))
  rw [h.jet_vT hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_cross_self_right, inner_cross_eq, cross_cross_eq,
    real_inner_comm (T z) (gradient f z), h.orth z hz, zero_smul, sub_zero,
    inner_smul_right, real_inner_self_eq_norm_sq, ← curvSq_apply, ← frenetTwist_apply] at h2
  conv_lhs => rw [h.expand_frame hz (fderiv ℝ T z (gradient f z))]
  rw [ht, zero_smul, zero_add, h1]
  congr 2
  rw [div_eq_iff hk]
  linear_combination h2

theorem jetFrame :
    JetFrame W T (gradient f) (fun z => cross (T z) (gradient f z))
      (curvSq f) (frenetRate T f) (frenetTorsion T f) (frenetTwist T) where
  isOpen := h.isOpen
  tSmooth := h.T_smooth
  kSmooth := h.contDiffOn_κ
  vSmooth := h.contDiffOn_V
  wSmooth := h.contDiffOn_curvSq
  xSmooth := h.contDiffOn_rate
  τSmooth := h.contDiffOn_torsion
  lSmooth := h.contDiffOn_twist
  unit := h.unit
  orth := h.orth
  vEq := rfl
  wEq := funext (curvSq_apply f)
  wNe := fun z hz => by rw [curvSq_apply]; exact pow_ne_zero 2 (h.normκ_ne_zero hz)
  tT := h.along
  tK := fun _ hz => h.jet_tK hz
  tV := fun _ hz => (h.fderiv_V_T hz).trans (h.jet_vT hz)
  kT := fun _ hz => h.jet_kT hz
  vT := fun _ hz => h.jet_vT hz

end FrenetHyp
end QS.ResonantBand
