module

public import QS.Proofs.ResonantBandFrame
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The transverse derivatives of the unit tangent in the Frenet frame in `ResonantAzimuthal`.

Let `T` be a unit, divergence-free field with `∇_T T = κ = ∇f`, `T ⊥ κ ≠ 0`, `k = |κ|`,
`N = κ/k`, `L = T × N`. Differentiating `⟨T, κ⟩ = 0` and the symmetry of `D²f` give the `N`
components of `∇_N T`, `∇_L T` as `-x`, `-τ`, with `x = k'/k = ⟨κ, ∇_T κ⟩/k²` and
`τ = ⟨∇_T κ, L⟩/k`; the curl gives `⟨∇_N T, L⟩ - ⟨∇_L T, N⟩ = λ = ⟨curl T, T⟩` and the
divergence `⟨∇_L T, L⟩ = -⟨∇_N T, N⟩`. So `T` has no transverse derivative as soon as
`x = τ = λ = 0`, as proved in `ResonantBandMoment`. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace
open scoped ContDiff

noncomputable section

/-- The trace of a linear map of `E3` in an orthonormal frame. -/
theorem sum_apply_single_eq_frame (G : E3 →L[ℝ] E3) {t N L : E3}
    (hfr : ∀ v : E3, v = inner ℝ v t • t + inner ℝ v N • N + inner ℝ v L • L) :
    ∑ i : Fin 3, G (EuclideanSpace.single i 1) i =
      inner ℝ (G t) t + inner ℝ (G N) N + inner ℝ (G L) L := by
  have hc : ∀ i j : Fin 3, (EuclideanSpace.single j (1 : ℝ) : E3) i =
      t j * t i + N j * N i + L j * L i := by
    intro i j
    have h := congrArg (fun v : E3 => v i) (hfr (EuclideanSpace.single j 1))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_single_left, map_one, one_mul] at h
    exact h
  have h00 : (1 : ℝ) = t 0 * t 0 + N 0 * N 0 + L 0 * L 0 := by simpa using hc 0 0
  have h01 : (0 : ℝ) = t 1 * t 0 + N 1 * N 0 + L 1 * L 0 := by simpa using hc 0 1
  have h02 : (0 : ℝ) = t 2 * t 0 + N 2 * N 0 + L 2 * L 0 := by simpa using hc 0 2
  have h10 : (0 : ℝ) = t 0 * t 1 + N 0 * N 1 + L 0 * L 1 := by simpa using hc 1 0
  have h11 : (1 : ℝ) = t 1 * t 1 + N 1 * N 1 + L 1 * L 1 := by simpa using hc 1 1
  have h12 : (0 : ℝ) = t 2 * t 1 + N 2 * N 1 + L 2 * L 1 := by simpa using hc 1 2
  have h20 : (0 : ℝ) = t 0 * t 2 + N 0 * N 2 + L 0 * L 2 := by simpa using hc 2 0
  have h21 : (0 : ℝ) = t 1 * t 2 + N 1 * N 2 + L 1 * L 2 := by simpa using hc 2 1
  have h22 : (1 : ℝ) = t 2 * t 2 + N 2 * N 2 + L 2 * L 2 := by simpa using hc 2 2
  rw [Fin.sum_univ_three]
  simp only [inner_eq_sum3, E3.endo_apply_eq G t, E3.endo_apply_eq G N, E3.endo_apply_eq G L]
  linear_combination G (EuclideanSpace.single 0 1) 0 * h00 + G (EuclideanSpace.single 1 1) 0 * h01 +
    G (EuclideanSpace.single 2 1) 0 * h02 + G (EuclideanSpace.single 0 1) 1 * h10 +
    G (EuclideanSpace.single 1 1) 1 * h11 + G (EuclideanSpace.single 2 1) 1 * h12 +
    G (EuclideanSpace.single 0 1) 2 * h20 + G (EuclideanSpace.single 1 1) 2 * h21 +
    G (EuclideanSpace.single 2 1) 2 * h22

/-- A unit divergence-free field `T` with `∇_T T = ∇f`, `T ⊥ ∇f ≠ 0`. -/
structure FrenetHyp (W : Set E3) (T : E3 → E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen W
  T_smooth : ContDiffOn ℝ ∞ T W
  f_smooth : ContDiffOn ℝ ∞ f W
  unit : ∀ y ∈ W, ‖T y‖ = 1
  orth : ∀ y ∈ W, inner ℝ (T y) (gradient f y) = 0
  along : ∀ y ∈ W, fderiv ℝ T y (T y) = gradient f y
  curved : ∀ y ∈ W, gradient f y ≠ 0
  solenoidal : ∀ y ∈ W, divergence T y = 0

/-- `x = k'/k = ⟨κ, ∇_T κ⟩/k²`. -/
def frenetRate (T : E3 → E3) (f : E3 → ℝ) (y : E3) : ℝ :=
  inner ℝ (gradient f y) (fderiv ℝ (gradient f) y (T y)) / ‖gradient f y‖ ^ 2

/-- The Frenet torsion `τ = ⟨N', L⟩ = ⟨∇_T κ, L⟩/k`, `L = T × κ/k`. -/
def frenetTorsion (T : E3 → E3) (f : E3 → ℝ) (y : E3) : ℝ :=
  inner ℝ (fderiv ℝ (gradient f) y (T y)) (‖gradient f y‖⁻¹ • cross (T y) (gradient f y)) /
    ‖gradient f y‖

/-- `λ = ⟨curl T, T⟩`. -/
def frenetTwist (T : E3 → E3) (y : E3) : ℝ := inner ℝ (curl T y) (T y)

theorem frenetRate_apply (T : E3 → E3) (f : E3 → ℝ) (y : E3) :
    frenetRate T f y =
      inner ℝ (gradient f y) (fderiv ℝ (gradient f) y (T y)) / ‖gradient f y‖ ^ 2 := by
  rw [frenetRate]

theorem frenetTorsion_apply (T : E3 → E3) (f : E3 → ℝ) (y : E3) :
    frenetTorsion T f y =
      inner ℝ (fderiv ℝ (gradient f) y (T y)) (‖gradient f y‖⁻¹ • cross (T y) (gradient f y)) /
        ‖gradient f y‖ := by
  rw [frenetTorsion]

theorem frenetTwist_apply (T : E3 → E3) (y : E3) : frenetTwist T y = inner ℝ (curl T y) (T y) := by
  rw [frenetTwist]

namespace FrenetHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrenetHyp W T f) {y : E3}

include h

theorem hasFDerivAt_T' (hy : y ∈ W) : HasFDerivAt T (fderiv ℝ T y) y :=
  ((h.T_smooth.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

theorem f_contDiffAt' (hy : y ∈ W) : ContDiffAt ℝ ∞ f y :=
  h.f_smooth.contDiffAt (h.isOpen.mem_nhds hy)

theorem hasFDerivAt_κ' (hy : y ∈ W) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) y) y :=
  (hasFDerivAt_gradient (h.f_contDiffAt' hy)).differentiableAt.hasFDerivAt

/-- Differentiating `|T|² = 1`: `⟨T, DT(u)⟩ = 0`. -/
theorem inner_T_fderiv_T (hy : y ∈ W) (u : E3) : inner ℝ (T y) (fderiv ℝ T y u) = 0 := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_inner' (h.hasFDerivAt_T' hy) (h.hasFDerivAt_T' hy)
  have h0 : HasFDerivAt (fun z => inner ℝ (T z) (T z)) (0 : E3 →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => by
        show inner ℝ (T z) (T z) = (1 : ℝ)
        rw [real_inner_self_eq_norm_sq, h.unit z hz, one_pow])
  have hu := hDu u
  rw [hD.unique h0, real_inner_comm (T y) (fderiv ℝ T y u)] at hu
  change (0 : ℝ) = _ at hu
  linarith

/-- Differentiating `⟨T, κ⟩ = 0`: `⟨DT(u), κ⟩ = -⟨T, Dκ(u)⟩`. -/
theorem inner_fderiv_T_κ (hy : y ∈ W) (u : E3) :
    inner ℝ (fderiv ℝ T y u) (gradient f y) = -inner ℝ (T y) (fderiv ℝ (gradient f) y u) := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_inner' (h.hasFDerivAt_T' hy) (h.hasFDerivAt_κ' hy)
  have h0 : HasFDerivAt (fun z => inner ℝ (T z) (gradient f z)) (0 : E3 →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => h.orth z hz)
  have hu := hDu u
  rw [hD.unique h0] at hu
  change (0 : ℝ) = _ at hu
  linarith

/-- In the frame `T, N, L`: if `x = τ = λ = 0` at `y`, then `T` has no transverse derivative
at `y`. -/
theorem fderiv_T_eq_zero (hy : y ∈ W)
    (hx : inner ℝ (gradient f y) (fderiv ℝ (gradient f) y (T y)) = 0)
    (hτ : inner ℝ (fderiv ℝ (gradient f) y (T y)) (cross (T y) (gradient f y)) = 0)
    (hlam : inner ℝ (curl T y) (T y) = 0) {w : E3} (hw : inner ℝ (T y) w = 0) :
    fderiv ℝ T y w = 0 := by
  set t := T y with ht
  set κ := gradient f y with hκ
  set G := fderiv ℝ T y with hG
  set H := fderiv ℝ (gradient f) y with hH
  have hk0 : ‖κ‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  set N := ‖κ‖⁻¹ • κ with hN
  set L := cross t N with hL
  have htn : ‖t‖ = 1 := h.unit y hy
  have hNn : ‖N‖ = 1 := by rw [hN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0]
  have htN : inner ℝ t N = 0 := by rw [hN, inner_smul_right, h.orth y hy, mul_zero]
  have hfr := eq_frame_sum htn hNn htN
  have hG1 : ∀ u, inner ℝ (G u) t = 0 := fun u => by
    rw [real_inner_comm]; exact h.inner_T_fderiv_T hy u
  have hsym : ∀ u v, inner ℝ (H u) v = inner ℝ (H v) u :=
    inner_fderiv_gradient_symm (h.f_contDiffAt' hy)
  -- `⟨DT(u), N⟩ = -⟨Dκ(T), u⟩ / k`
  have hGN : ∀ u, inner ℝ (G u) N = -(‖κ‖⁻¹ * inner ℝ (H t) u) := fun u => by
    rw [hN, inner_smul_right, h.inner_fderiv_T_κ hy u, real_inner_comm, hsym]
    ring
  have ha : inner ℝ (G N) N = 0 := by
    rw [hGN, hN, inner_smul_right, real_inner_comm, hx]
    ring
  have hb : inner ℝ (G L) N = 0 := by
    rw [hGN, hL, hN, cross_smul_right', inner_smul_right, hτ]
    ring
  -- curl: `⟨DT(N), L⟩ - ⟨DT(L), N⟩ = ⟨curl T, N × L⟩ = λ`
  have hc : inner ℝ (G N) L = 0 := by
    have h1 := inner_fderiv_sub_inner_fderiv T y N L
    have hNL : cross N L = t := by
      rw [hL, cross_cross_eq, real_inner_self_eq_norm_sq, hNn, one_pow, one_smul,
        real_inner_comm, htN, zero_smul, sub_zero]
    rw [inner_cross_eq, hNL, hlam, hb, sub_zero] at h1
    exact h1
  -- divergence: `⟨DT(L), L⟩ = -⟨DT(N), N⟩`
  have hd : inner ℝ (G L) L = 0 := by
    have h1 := sum_apply_single_eq_frame G hfr
    have hdiv : ∑ i : Fin 3, G (EuclideanSpace.single i 1) i = 0 := h.solenoidal y hy
    rw [hdiv, hG1, ha] at h1
    linarith
  have hGN0 : G N = 0 := by
    rw [hfr (G N), hG1, ha, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hGL0 : G L = 0 := by
    rw [hfr (G L), hG1, hb, hd, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  rw [hfr w, real_inner_comm, hw, zero_smul, zero_add, map_add, map_smul G (inner ℝ w N) N,
    map_smul G (inner ℝ w (cross t N)) (cross t N), ← hL, hGN0, hGL0, smul_zero, smul_zero,
    add_zero]

/-- With `x = τ = λ = 0` everywhere, the frame hypotheses of the direct finish hold. -/
theorem toFrameHyp
    (hzero : ∀ y ∈ W, frenetRate T f y = 0 ∧ frenetTorsion T f y = 0 ∧ frenetTwist T y = 0) :
    FrameHyp W T f where
  isOpen := h.isOpen
  T_smooth := h.T_smooth
  f_smooth := h.f_smooth
  unit := h.unit
  orth := h.orth
  transverse := fun y hy w => by
    obtain ⟨hx, hτ, hlam⟩ := hzero y hy
    have hk0 : ‖gradient f y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
    rw [frenetRate, div_eq_zero_iff] at hx
    rw [frenetTorsion, div_eq_zero_iff, inner_smul_right] at hτ
    have hx' := hx.resolve_right (pow_ne_zero 2 hk0)
    have hτ' : inner ℝ (fderiv ℝ (gradient f) y (T y)) (cross (T y) (gradient f y)) = 0 := by
      rcases hτ.resolve_right hk0 with h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (inv_ne_zero hk0)
      · exact h2
    set wp := w - inner ℝ (T y) w • T y with hwp
    have hTT : inner ℝ (T y) (T y) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, h.unit y hy, one_pow]
    have hTwp : inner ℝ (T y) wp = 0 := by
      rw [hwp, inner_sub_right, inner_smul_right, hTT, mul_one, sub_self]
    have h0 := h.fderiv_T_eq_zero hy hx' hτ' hlam hTwp
    have hw : w = wp + inner ℝ (T y) w • T y := by rw [hwp]; abel
    conv_lhs => rw [hw]
    rw [map_add, map_smul, h0, zero_add, h.along y hy]
  curved := h.curved

end FrenetHyp

end

end QS.ResonantBand
