module

public import QS.Proofs.ResonantBandScalars
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The binormal variation commutes with the field lines in `ResonantAzimuthal`.

With `V = T × κ = kL`: `[T, V] = 0`, that is `DV(T) = DT(V)` (`FrenetHyp.fderiv_V_T`). Hence,
for a function `g` with `Tg ≡ 0` on the open set, `T(Vg) = Dg([T, V]) = 0`
(`FrenetHyp.along_V_along`, symmetry of `D²g`). On a closed orbit, a function `G` with
`TG = 0` that equals the derivative along `T` of a function `g` vanishes
(`FrenetHyp.orbit_eq_zero`): it is constant on the orbit and its integral over a period is
`g(γ(P)) - g(γ(0)) = 0`. This gives `Vλ = 4E' = 0` and then `VE = S' = 0`. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace
open scoped ContDiff

noncomputable section

namespace FrenetHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrenetHyp W T f) {y : E3}

include h

/-- `DT(T × κ) = T × ∇_T κ`: both are `x (T × κ) - τ κ`. -/
theorem fderiv_T_cross_κ (hy : y ∈ W) :
    fderiv ℝ T y (cross (T y) (gradient f y)) =
      cross (T y) (fderiv ℝ (gradient f) y (T y)) := by
  have hx := frenetRate_apply T f y
  have hτ := frenetTorsion_apply T f y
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
  have htn' : inner ℝ t t = 1 := by rw [real_inner_self_eq_norm_sq, htn]; ring
  have hHN : inner ℝ (H t) N = k * frenetRate T f y := by
    rw [hx, hN, inner_smul_right, real_inner_comm κ (H t)]
    field_simp
  have hHL : inner ℝ (H t) L = k * frenetTorsion T f y := by
    rw [hτ, hcκ, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    field_simp
  have hGLN : inner ℝ (G L) N = -frenetTorsion T f y := by
    rw [hGN, hHL]
    field_simp
  have hGNN : inner ℝ (G N) N = -frenetRate T f y := by
    rw [hGN, hHN]
    field_simp
  have hGLL : inner ℝ (G L) L = frenetRate T f y := by
    have h1 := sum_apply_single_eq_frame G hfr
    have hdiv : ∑ i : Fin 3, G (EuclideanSpace.single i 1) i = 0 := h.solenoidal y hy
    rw [hdiv, hG1, hGNN] at h1
    linarith
  have hcross : cross t (H t) =
      (k * frenetRate T f y) • L - (k * frenetTorsion T f y) • N := by
    conv_lhs => rw [hfr (H t)]
    rw [cross_add_right', cross_add_right', cross_smul_right', cross_smul_right',
      cross_smul_right', cross_self_eq_zero, ← hL, hL, cross_cross_eq, htN, htn', ← hL,
      hHN, hHL]
    simp only [smul_zero, zero_smul, one_smul, zero_sub, zero_add, smul_neg]
    abel
  have hGL : G L = (-frenetTorsion T f y) • N + frenetRate T f y • L := by
    conv_lhs => rw [hfr (G L)]
    rw [hG1, hGLN, hGLL, zero_smul, zero_add]
  rw [hcκ, map_smul, hGL, hcross, smul_add, smul_smul, smul_smul]
  module

/-- `[T, V] = 0` for `V = T × κ`: `DV(T) = DT(V)`. -/
theorem fderiv_V_T (hy : y ∈ W) :
    fderiv ℝ (fun z => cross (T z) (gradient f z)) y (T y) =
      fderiv ℝ T y (cross (T y) (gradient f y)) := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_cross (h.hasFDerivAt_T' hy) (h.hasFDerivAt_κ' hy)
  rw [hD.fderiv, hDu, h.along y hy, cross_self_eq_zero, add_zero, h.fderiv_T_cross_κ hy]

theorem contDiffOn_V : ContDiffOn ℝ ∞ (fun z => cross (T z) (gradient f z)) W :=
  contDiffOn_cross h.T_smooth h.contDiffOn_κ

/-- If `Tg ≡ 0` on the open set, then `T(Vg) = 0` there (`[T, V] = 0`). -/
theorem along_V_along {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g W)
    (hTg : ∀ z ∈ W, fderiv ℝ g z (T z) = 0) (hy : y ∈ W) :
    fderiv ℝ (fun z => fderiv ℝ g z (cross (T z) (gradient f z))) y (T y) = 0 := by
  have hW := h.isOpen.mem_nhds hy
  have hg2 : ContDiffAt ℝ ∞ g y := hg.contDiffAt hW
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).contDiffAt hW).differentiableAt (by simp)
  have hVd : DifferentiableAt ℝ (fun z => cross (T z) (gradient f z)) y :=
    (h.contDiffOn_V.contDiffAt hW).differentiableAt (by simp)
  have hTd : DifferentiableAt ℝ T y := (h.hasFDerivAt_T' hy).differentiableAt
  have h0 : fderiv ℝ (fun z => fderiv ℝ g z (T z)) y = 0 := by
    have hev : (fun z => fderiv ℝ g z (T z)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      eventually_of_mem hW hTg
    rw [hev.fderiv_eq]
    exact fderiv_const_apply 0
  have h1 := congrArg (fun D : E3 →L[ℝ] ℝ => D (cross (T y) (gradient f y))) h0
  simp only [fderiv_clm_apply hDg hTd, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply] at h1
  rw [fderiv_clm_apply hDg hVd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [h.fderiv_V_T hy, hg2.isSymmSndFDerivAt (by simp) (T y) (cross (T y) (gradient f y))]
  exact h1

/-- On a closed orbit, a function `G` constant along `T` which is the `T`-derivative of `g`
vanishes. -/
theorem orbit_eq_zero {γ : ℝ → E3} {P : ℝ} (hP : 0 < P) (hper : Function.Periodic γ P)
    (hγW : ∀ u, γ u ∈ W) (hγd : ∀ u, HasDerivAt γ (T (γ u)) u) {g G : E3 → ℝ}
    (hg : ContDiffOn ℝ ∞ g W) (hG : ContDiffOn ℝ ∞ G W)
    (hTG : ∀ z ∈ W, fderiv ℝ G z (T z) = 0) (hrel : ∀ z ∈ W, G z = fderiv ℝ g z (T z)) :
    G (γ 0) = 0 := by
  have halong : ∀ {g : E3 → ℝ}, ContDiffOn ℝ ∞ g W → ∀ u,
      HasDerivAt (fun u => g (γ u)) (fderiv ℝ g (γ u) (T (γ u))) u := fun hg u =>
    (h.differentiableAt_of hg (hγW u)).hasFDerivAt.comp_hasDerivAt u (hγd u)
  have hc : ∀ u, G (γ u) = G (γ 0) := fun u =>
    is_const_of_deriv_eq_zero (fun v => (halong hG v).differentiableAt)
      (fun v => by rw [(halong hG v).deriv, hTG _ (hγW v)]) u 0
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) P, HasDerivAt (fun u => g (γ u)) (G (γ 0)) u := by
    intro u _
    have h1 := halong hg u
    rw [← hrel _ (hγW u), hc u] at h1
    exact h1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, show γ P = γ 0 by simpa using hper 0,
    sub_self, sub_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hP.ne'

end FrenetHyp

end

end QS.ResonantBand
