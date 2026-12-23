module

public import QS.Proofs.ResonantBandScalars
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The normal linearized equations along a field line in `ResonantAzimuthal`.

For a displacement `Z` transported by `Z' = DT(Z) - df(Z) T`, the transverse coordinates
`α = ⟨Z, κ⟩` and `ζ = ⟨Z, T × κ⟩` satisfy `α' = 0` and `ζ' = (λ - 2τ) α + 2xζ`. In the unit
Frenet frame, `a = α/k` and `d = ζ/k` satisfy `a' = -xa` and `d' = (λ - 2τ)a + xd`. -/

public section

namespace QS.ResonantBand

open InnerProductSpace

namespace FrenetHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrenetHyp W T f) {y : E3}

include h

/-- `α' = 0`: `⟨DT(v), κ⟩ + ⟨v, ∇_T κ⟩ = 0`. -/
theorem inner_fderiv_T_κ_add (hy : y ∈ W) (v : E3) :
    inner ℝ (fderiv ℝ T y v) (gradient f y) + inner ℝ v (fderiv ℝ (gradient f) y (T y)) = 0 := by
  have h1 := h.inner_fderiv_T_κ hy v
  have h2 := inner_fderiv_gradient_symm (h.f_contDiffAt' hy) v (T y)
  rw [real_inner_comm (fderiv ℝ (gradient f) y v) (T y)] at h1
  rw [real_inner_comm (fderiv ℝ (gradient f) y (T y)) v]
  linarith

/-- `ζ' = (λ - 2τ) α + 2xζ`, pointwise. -/
theorem inner_fderiv_T_cross_add (hy : y ∈ W) (v : E3) :
    inner ℝ (fderiv ℝ T y v) (cross (T y) (gradient f y)) +
        inner ℝ v (cross (T y) (fderiv ℝ (gradient f) y (T y))) =
      (frenetTwist T y - 2 * frenetTorsion T f y) * inner ℝ v (gradient f y) +
        2 * frenetRate T f y * inner ℝ v (cross (T y) (gradient f y)) := by
  have hx := frenetRate_apply T f y
  have hτ := frenetTorsion_apply T f y
  have hlam := frenetTwist_apply T y
  set t := T y with ht
  set κ := gradient f y with hκ
  set G := fderiv ℝ T y with hG
  set H := fderiv ℝ (gradient f) y with hH
  have hk0 : ‖κ‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  set k := ‖κ‖ with hk
  set N := k⁻¹ • κ with hN
  set L := cross t N with hL
  have htn : ‖t‖ = 1 := h.unit y hy
  have hNn : ‖N‖ = 1 := by rw [hN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0]
  have htN : inner ℝ t N = 0 := by rw [hN, inner_smul_right, h.orth y hy, mul_zero]
  have hfr := eq_frame_sum htn hNn htN
  rw [← hL] at hfr
  have hκN : κ = k • N := by rw [hN, smul_smul, mul_inv_cancel₀ hk0, one_smul]
  have hcκ : cross t κ = k • L := by rw [hκN, cross_smul_right', ← hL]
  clear_value L N
  have hsym : ∀ u w, inner ℝ (H u) w = inner ℝ (H w) u :=
    inner_fderiv_gradient_symm (h.f_contDiffAt' hy)
  have hG1 : ∀ u, inner ℝ (G u) t = 0 := fun u => by
    rw [real_inner_comm]; exact h.inner_T_fderiv_T hy u
  have hGN : ∀ u, inner ℝ (G u) N = -(k⁻¹ * inner ℝ (H t) u) := fun u => by
    rw [hN, inner_smul_right, h.inner_fderiv_T_κ hy u, real_inner_comm, hsym]
    ring
  have hNL0 : inner ℝ N L = 0 := by rw [hL, real_inner_comm]; exact inner_cross_self_right t N
  have htL0 : inner ℝ t L = 0 := by rw [hL, real_inner_comm]; exact inner_cross_self_left t N
  have hLn : inner ℝ L L = 1 := by
    rw [real_inner_self_eq_norm_sq, hL, norm_cross_sq_eq, htn, hNn, htN]; ring
  have hNn' : inner ℝ N N = 1 := by rw [real_inner_self_eq_norm_sq, hNn]; ring
  have htn' : inner ℝ t t = 1 := by rw [real_inner_self_eq_norm_sq, htn]; ring
  -- the scalars in the frame
  have hHN : inner ℝ (H t) N = k * frenetRate T f y := by
    rw [hx, hN, inner_smul_right, real_inner_comm κ (H t)]
    field_simp
  have hHL : inner ℝ (H t) L = k * frenetTorsion T f y := by
    rw [hτ, hcκ, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    field_simp
  have hHt : inner ℝ (H t) t = -k ^ 2 := by
    have h1 := h.inner_fderiv_T_κ hy t
    rw [h.along y hy, real_inner_self_eq_norm_sq, real_inner_comm] at h1
    linarith
  -- the transverse block of `DT`
  have hGtL : inner ℝ (G t) L = 0 := by
    rw [h.along y hy, ← hκ, hκN, inner_smul_left, hNL0, mul_zero]
  have hGLN : inner ℝ (G L) N = -frenetTorsion T f y := by
    rw [hGN, hHL]
    field_simp
  have hGNN : inner ℝ (G N) N = -frenetRate T f y := by
    rw [hGN, hHN]
    field_simp
  have hGNL : inner ℝ (G N) L = frenetTwist T y - frenetTorsion T f y := by
    have h1 := inner_fderiv_sub_inner_fderiv T y N L
    have hNL : cross N L = t := by
      rw [hL, cross_cross_eq, real_inner_self_eq_norm_sq, hNn, one_pow, one_smul,
        real_inner_comm, htN, zero_smul, sub_zero]
    rw [inner_cross_eq, hNL, ← hlam, hGLN] at h1
    linarith
  have hGLL : inner ℝ (G L) L = frenetRate T f y := by
    have h1 := sum_apply_single_eq_frame G hfr
    have hdiv : ∑ i : Fin 3, G (EuclideanSpace.single i 1) i = 0 := h.solenoidal y hy
    rw [hdiv, hG1, hGNN] at h1
    linarith
  -- `⟨DT(v), L⟩` and `t × ∇_T κ`
  have hGv : inner ℝ (G v) L = inner ℝ v N * (frenetTwist T y - frenetTorsion T f y) +
      inner ℝ v L * frenetRate T f y := by
    conv_lhs => rw [hfr v]
    rw [map_add, map_add, map_smul, map_smul, map_smul, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, hGtL, hGNL, hGLL]
    simp only [RCLike.conj_to_real]
    ring
  have hcross : cross t (H t) =
      (k * frenetRate T f y) • L - (k * frenetTorsion T f y) • N := by
    conv_lhs => rw [hfr (H t)]
    rw [cross_add_right', cross_add_right', cross_smul_right', cross_smul_right',
      cross_smul_right', cross_self_eq_zero, ← hL, hL, cross_cross_eq, htN, htn', ← hL,
      hHN, hHL]
    simp only [smul_zero, zero_smul, one_smul, zero_sub, zero_add, smul_neg]
    abel
  rw [hcκ, inner_smul_right, hGv, hcross, inner_sub_right, inner_smul_right, inner_smul_right,
    hκN, inner_smul_right, inner_smul_right]
  ring

end FrenetHyp

end QS.ResonantBand
