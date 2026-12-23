module

public import QS.Defs.Space
import QS.Lib.FrenetCross
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! The differential identities for `ResonantAzimuthal`.

Let `T` be a unit field and `κ = ∇f` on an open set `W`, with `T ⊥ κ`, `κ ≠ 0` and no transverse
derivative of `T`: `DT(w) = ⟨T, w⟩ κ`. Symmetry of `D²T` and of `D²f` give the Hessian
`Dκ(u) = ⟨κ, u⟩ κ - |κ|² ⟨T, u⟩ T`. Then `L = T × κ / |κ|` has zero derivative, the centres
`X + κ/|κ|²` move only along `L`, and `e^{2f}/|κ|²` has zero derivative. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace
open scoped ContDiff

noncomputable section

/-! ### Bilinear helpers -/

/-- The cross product as a continuous bilinear map. -/
def crossBil : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ cross cross_add_left' cross_smul_left' cross_add_right' cross_smul_right')

theorem crossBil_apply (u v : E3) : crossBil u v = cross u v := by
  simp [crossBil]

theorem hasFDerivAt_cross {f g : E3 → E3} {f' g' : E3 →L[ℝ] E3} {x : E3}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ D : E3 →L[ℝ] E3, HasFDerivAt (fun y => cross (f y) (g y)) D x ∧
      ∀ u, D u = cross (f x) (g' u) + cross (f' u) (g x) := by
  refine ⟨_, crossBil.hasFDerivAt_of_bilinear hf hg |>.congr_of_eventuallyEq ?_, fun u => ?_⟩
  · exact Filter.Eventually.of_forall fun y => (crossBil_apply _ _).symm
  · simp [crossBil_apply]

theorem hasFDerivAt_inner' {f g : E3 → E3} {f' g' : E3 →L[ℝ] E3} {x : E3}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => inner ℝ (f y) (g y)) D x ∧
      ∀ u, D u = inner ℝ (f x) (g' u) + inner ℝ (f' u) (g x) := by
  refine ⟨_, (innerSL ℝ).hasFDerivAt_of_bilinear hf hg |>.congr_of_eventuallyEq ?_, fun u => ?_⟩
  · exact Filter.Eventually.of_forall fun y => (innerSL_apply_apply ℝ _ _).symm
  · rfl

/-! ### The gradient and its derivative -/

theorem gradient_eq_toDual (f : E3 → ℝ) :
    gradient f = fun y => (toDual ℝ E3).symm (fderiv ℝ f y) := rfl

theorem hasFDerivAt_gradient {f : E3 → ℝ} {y : E3} (hf : ContDiffAt ℝ ∞ f y) :
    HasFDerivAt (gradient f)
      ((toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) y)) y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [gradient_eq_toDual]
  exact (toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
    hd.hasFDerivAt

theorem inner_fderiv_gradient {f : E3 → ℝ} {y : E3} (hf : ContDiffAt ℝ ∞ f y) (u w : E3) :
    inner ℝ (fderiv ℝ (gradient f) y u) w = fderiv ℝ (fderiv ℝ f) y u w := by
  rw [(hasFDerivAt_gradient hf).fderiv]
  simp [toDual_symm_apply]

theorem inner_fderiv_gradient_symm {f : E3 → ℝ} {y : E3} (hf : ContDiffAt ℝ ∞ f y) (u w : E3) :
    inner ℝ (fderiv ℝ (gradient f) y u) w = inner ℝ (fderiv ℝ (gradient f) y w) u := by
  rw [inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact hf.isSymmSndFDerivAt (by simp) u w

/-- Scalar bookkeeping for the derivative of the centre. -/
theorem center_algebra (u T κ : E3) {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    u + ((k ^ 2)⁻¹ • (a • κ - (k ^ 2 * b) • T) + (-((k ^ 2) ^ 2)⁻¹ * (2 * k ^ 2 * a)) • κ) =
      u - b • T - (a / k ^ 2) • κ := by
  have hq : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel_left₀ hq]
  have hc : -((k ^ 2) ^ 2)⁻¹ * (2 * k ^ 2 * a) = -2 * (a / k ^ 2) := by
    field_simp
  rw [hc, div_eq_inv_mul]
  module

/-! ### The Hessian under the frame hypotheses -/

/-- A unit field `T` with no transverse derivative and curvature vector `∇f ⊥ T`, `∇f ≠ 0`. -/
structure FrameHyp (W : Set E3) (T : E3 → E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen W
  T_smooth : ContDiffOn ℝ ∞ T W
  f_smooth : ContDiffOn ℝ ∞ f W
  unit : ∀ y ∈ W, ‖T y‖ = 1
  orth : ∀ y ∈ W, inner ℝ (T y) (gradient f y) = 0
  transverse : ∀ y ∈ W, ∀ w, fderiv ℝ T y w = inner ℝ (T y) w • gradient f y
  curved : ∀ y ∈ W, gradient f y ≠ 0

namespace FrameHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrameHyp W T f) {y : E3}

include h

theorem T_contDiffAt (hy : y ∈ W) : ContDiffAt ℝ ∞ T y :=
  h.T_smooth.contDiffAt (h.isOpen.mem_nhds hy)

theorem f_contDiffAt (hy : y ∈ W) : ContDiffAt ℝ ∞ f y :=
  h.f_smooth.contDiffAt (h.isOpen.mem_nhds hy)

theorem hasFDerivAt_T (hy : y ∈ W) : HasFDerivAt T (fderiv ℝ T y) y :=
  ((h.T_contDiffAt hy).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_κ (hy : y ∈ W) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) y) y :=
  (hasFDerivAt_gradient (h.f_contDiffAt hy)).differentiableAt.hasFDerivAt

theorem inner_self_T (hy : y ∈ W) : inner ℝ (T y) (T y) = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, h.unit y hy, one_pow]

/-- Differentiating `⟨T, κ⟩ = 0`: `⟨T, Dκ(u)⟩ = -⟨T, u⟩ |κ|²`. -/
theorem inner_T_fderiv_κ (hy : y ∈ W) (u : E3) :
    inner ℝ (T y) (fderiv ℝ (gradient f) y u) = -(inner ℝ (T y) u * ‖gradient f y‖ ^ 2) := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_inner' (h.hasFDerivAt_T hy) (h.hasFDerivAt_κ hy)
  have h0 : HasFDerivAt (fun z => inner ℝ (T z) (gradient f z)) (0 : E3 →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => h.orth z hz)
  have hD0 := hD.unique h0
  have := hDu u
  rw [hD0, ContinuousLinearMap.zero_apply, h.transverse y hy, inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real] at this
  linarith

/-- The second derivative of `T` from `DT(w) = ⟨T, w⟩ κ`. -/
theorem fderiv_fderiv_T (hy : y ∈ W) (u w : E3) :
    fderiv ℝ (fderiv ℝ T) y u w =
      inner ℝ (T y) w • fderiv ℝ (gradient f) y u + inner ℝ (fderiv ℝ T y u) w • gradient f y := by
  have hdT : DifferentiableAt ℝ (fderiv ℝ T) y :=
    ((h.T_contDiffAt hy).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hL : fderiv ℝ (fun z => fderiv ℝ T z w) y u = fderiv ℝ (fderiv ℝ T) y u w := by
    rw [fderiv_clm_apply hdT (differentiableAt_const w)]
    simp
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_inner' (h.hasFDerivAt_T hy) (hasFDerivAt_const w y)
  have hR := hD.smul (h.hasFDerivAt_κ hy)
  have hev : (fun z => fderiv ℝ T z w) =ᶠ[𝓝 y]
      (fun z => inner ℝ (T z) w) • gradient f :=
    eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => by
      simp only [Pi.smul_apply]
      exact h.transverse z hz w
  rw [← hL, hev.fderiv_eq, hR.fderiv]
  simp [hDu]

/-- Transverse derivatives of `κ`: `Dκ(w) = ⟨κ, w⟩ κ` for `w ⊥ T`. -/
theorem fderiv_κ_perp (hy : y ∈ W) {w : E3} (hw : inner ℝ (T y) w = 0) :
    fderiv ℝ (gradient f) y w = inner ℝ (gradient f y) w • gradient f y := by
  have hsymm := (h.T_contDiffAt hy).isSymmSndFDerivAt (by simp) (T y) w
  rw [h.fderiv_fderiv_T hy, h.fderiv_fderiv_T hy, hw, zero_smul, zero_add,
    h.transverse y hy, h.transverse y hy, hw, zero_smul, inner_zero_left, zero_smul, add_zero,
    h.inner_self_T hy, one_smul, one_smul] at hsymm
  exact hsymm.symm

/-- Along `T`: `Dκ(T) = -|κ|² T`. -/
theorem fderiv_κ_T (hy : y ∈ W) :
    fderiv ℝ (gradient f) y (T y) = -(‖gradient f y‖ ^ 2) • T y := by
  apply ext_inner_right ℝ
  intro v
  set vp := v - inner ℝ (T y) v • T y with hvp
  have hTvp : inner ℝ (T y) vp = 0 := by
    rw [hvp, inner_sub_right, inner_smul_right, h.inner_self_T hy, mul_one, sub_self]
  have h1 : inner ℝ (fderiv ℝ (gradient f) y (T y)) vp = 0 := by
    rw [inner_fderiv_gradient_symm (h.f_contDiffAt hy), h.fderiv_κ_perp hy hTvp, inner_smul_left,
      real_inner_comm (T y) (gradient f y), h.orth y hy, mul_zero]
  have h2 : inner ℝ (fderiv ℝ (gradient f) y (T y)) (T y) = -‖gradient f y‖ ^ 2 := by
    rw [real_inner_comm, h.inner_T_fderiv_κ hy, h.inner_self_T hy, one_mul]
  have hv : v = vp + inner ℝ (T y) v • T y := by rw [hvp]; abel
  rw [hv]
  simp only [inner_add_right, inner_smul_right, inner_smul_left, h1, h2, hTvp,
    h.inner_self_T hy, RCLike.conj_to_real]
  ring

/-- The Hessian of `f`: `Dκ(u) = ⟨κ, u⟩ κ - |κ|² ⟨T, u⟩ T`. -/
theorem fderiv_κ (hy : y ∈ W) (u : E3) :
    fderiv ℝ (gradient f) y u =
      inner ℝ (gradient f y) u • gradient f y - (‖gradient f y‖ ^ 2 * inner ℝ (T y) u) • T y := by
  set up := u - inner ℝ (T y) u • T y with hup
  have hTup : inner ℝ (T y) up = 0 := by
    rw [hup, inner_sub_right, inner_smul_right, h.inner_self_T hy, mul_one, sub_self]
  have hu : u = up + inner ℝ (T y) u • T y := by rw [hup]; abel
  have hκup : inner ℝ (gradient f y) up = inner ℝ (gradient f y) u := by
    rw [hup, inner_sub_right, inner_smul_right, real_inner_comm (T y), h.orth y hy, mul_zero,
      sub_zero]
  conv_lhs => rw [hu]
  rw [map_add, map_smul, h.fderiv_κ_perp hy hTup, h.fderiv_κ_T hy, hκup, smul_smul]
  module

/-! ### The three constant quantities -/

theorem hasFDerivAt_normSq_κ (hy : y ∈ W) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (fun z => ‖gradient f z‖ ^ 2) D y ∧
      ∀ u, D u = 2 * ‖gradient f y‖ ^ 2 * inner ℝ (gradient f y) u := by
  refine ⟨_, (h.hasFDerivAt_κ hy).norm_sq, fun u => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    h.fderiv_κ hy, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (T y) (gradient f y), h.orth y hy, smul_eq_mul]
  ring

theorem hasFDerivAt_norm_κ (hy : y ∈ W) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (fun z => ‖gradient f z‖) D y ∧
      ∀ u, D u = ‖gradient f y‖ * inner ℝ (gradient f y) u := by
  obtain ⟨D, hD, hDu⟩ := h.hasFDerivAt_normSq_κ hy
  have hk : ‖gradient f y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  have hq : ‖gradient f y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hk
  refine ⟨_, (hD.sqrt hq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (Real.sqrt_sq (norm_nonneg (gradient f z))).symm),
    fun u => ?_⟩
  rw [ContinuousLinearMap.smul_apply, hDu, Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
  field_simp

/-- The binormal `L = T × κ / |κ|` has zero derivative. -/
theorem hasFDerivAt_binormal (hy : y ∈ W) :
    HasFDerivAt (fun z => ‖gradient f z‖⁻¹ • cross (T z) (gradient f z)) (0 : E3 →L[ℝ] E3) y := by
  obtain ⟨Dk, hk, hku⟩ := h.hasFDerivAt_norm_κ hy
  obtain ⟨DM, hM, hMu⟩ := hasFDerivAt_cross (h.hasFDerivAt_T hy) (h.hasFDerivAt_κ hy)
  have hk0 : ‖gradient f y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  have hinv := (hasDerivAt_inv hk0).comp_hasFDerivAt y hk
  refine (hinv.smul hM).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.zero_apply, hMu, hku,
    h.fderiv_κ hy, h.transverse y hy, cross_sub_right', cross_smul_right', cross_smul_left',
    cross_self_eq_zero, smul_zero, sub_zero, add_zero, smul_smul, Function.comp_apply]
  match_scalars <;> field_simp <;> ring_nf
  rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hk0), mul_one, sub_self]

/-- The centre of curvature `X + κ/|κ|²` moves only along the binormal. -/
theorem hasFDerivAt_center (hy : y ∈ W) :
    ∃ D : E3 →L[ℝ] E3, HasFDerivAt (fun z => z + (‖gradient f z‖ ^ 2)⁻¹ • gradient f z) D y ∧
      ∀ u, D u = inner ℝ (‖gradient f y‖⁻¹ • cross (T y) (gradient f y)) u •
        (‖gradient f y‖⁻¹ • cross (T y) (gradient f y)) := by
  obtain ⟨Dq, hq, hqu⟩ := h.hasFDerivAt_normSq_κ hy
  have hk0 : ‖gradient f y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  have hq0 : ‖gradient f y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  have hinv := (hasDerivAt_inv hq0).comp_hasFDerivAt y hq
  refine ⟨_, (hasFDerivAt_id y).add (hinv.smul (h.hasFDerivAt_κ hy)), fun u => ?_⟩
  set κ := gradient f y with hκ
  set k := ‖κ‖ with hkdef
  set N := k⁻¹ • κ with hN
  have hTn : ‖T y‖ = 1 := h.unit y hy
  have hNn : ‖N‖ = 1 := by rw [hN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0]
  have hTN : inner ℝ (T y) N = 0 := by rw [hN, inner_smul_right, h.orth y hy, mul_zero]
  have hframe := eq_frame_sum hTn hNn hTN u
  have hL : k⁻¹ • cross (T y) κ = cross (T y) N := by rw [hN, cross_smul_right']
  rw [hL]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    hqu, h.fderiv_κ hy]
  simp only [← hκ, ← hkdef, smul_eq_mul]
  have hNu : inner ℝ u N • N = (inner ℝ κ u / k ^ 2) • κ := by
    rw [hN, inner_smul_right, smul_smul, real_inner_comm]
    congr 1
    field_simp
  have hC : inner ℝ u (cross (T y) N) • cross (T y) N =
      u - inner ℝ u (T y) • T y - inner ℝ u N • N := by
    linear_combination (norm := module) -hframe
  rw [real_inner_comm u (cross (T y) N), hC, hNu, real_inner_comm (T y) u]
  exact center_algebra u (T y) κ hk0 _ _

/-- `e^{2f}/|κ|²` has zero derivative. -/
theorem hasFDerivAt_ratio (hy : y ∈ W) :
    HasFDerivAt (fun z => Real.exp (2 * f z) * (‖gradient f z‖ ^ 2)⁻¹) (0 : E3 →L[ℝ] ℝ) y := by
  obtain ⟨Dq, hq, hqu⟩ := h.hasFDerivAt_normSq_κ hy
  have hk0 : ‖gradient f y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  have hq0 : ‖gradient f y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  have hinv := (hasDerivAt_inv hq0).comp_hasFDerivAt y hq
  have hf : HasFDerivAt f (fderiv ℝ f y) y :=
    ((h.f_contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hexp := (Real.hasDerivAt_exp (2 * f y)).comp_hasFDerivAt y (hf.const_mul (2 : ℝ))
  refine (hexp.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, Function.comp_apply, hqu]
  rw [show fderiv ℝ f y u = inner ℝ (gradient f y) u by
    simp [gradient, toDual_symm_apply]]
  field_simp
  ring

/-- The binormal is a unit vector. -/
theorem norm_binormal (hy : y ∈ W) : ‖‖gradient f y‖⁻¹ • cross (T y) (gradient f y)‖ = 1 := by
  have hk0 : ‖gradient f y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hy)
  have hsq : ‖cross (T y) (gradient f y)‖ ^ 2 = ‖gradient f y‖ ^ 2 := by
    rw [norm_cross_sq_eq, h.unit y hy, h.orth y hy]
    ring
  have hn : ‖cross (T y) (gradient f y)‖ = ‖gradient f y‖ := by
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  rw [norm_smul, norm_inv, norm_norm, hn, inv_mul_cancel₀ hk0]

end FrameHyp

/-- A map with zero derivative near a point is constant near it. -/
theorem eventually_eq_of_hasFDerivAt_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E3 → G} {x : E3} (hφ : ∀ᶠ z in 𝓝 x, HasFDerivAt φ (0 : E3 →L[ℝ] G) z) :
    ∀ᶠ z in 𝓝 x, φ z = φ x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp hφ
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hUo x hxU
  filter_upwards [Metric.ball_mem_nhds x hr0] with z hz
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    (fun w hw => (hU w (hr hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => (hU w (hr hw)).fderiv) hz (Metric.mem_ball_self hr0)

namespace FrameHyp

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrameHyp W T f)

include h

/-- **Direct finish.** Near each point the binormal, the projection of the centre of curvature
perpendicular to it, and `e^{2f}/|κ|²` are constant. -/
theorem rigid {x : E3} (hx : x ∈ W) :
    ∀ᶠ z in 𝓝 x,
      ‖gradient f z‖⁻¹ • cross (T z) (gradient f z) =
          ‖gradient f x‖⁻¹ • cross (T x) (gradient f x) ∧
        (z + (‖gradient f z‖ ^ 2)⁻¹ • gradient f z) -
            inner ℝ (z + (‖gradient f z‖ ^ 2)⁻¹ • gradient f z)
              (‖gradient f x‖⁻¹ • cross (T x) (gradient f x)) •
              (‖gradient f x‖⁻¹ • cross (T x) (gradient f x)) =
          (x + (‖gradient f x‖ ^ 2)⁻¹ • gradient f x) -
            inner ℝ (x + (‖gradient f x‖ ^ 2)⁻¹ • gradient f x)
              (‖gradient f x‖⁻¹ • cross (T x) (gradient f x)) •
              (‖gradient f x‖⁻¹ • cross (T x) (gradient f x)) ∧
        Real.exp (2 * f z) * (‖gradient f z‖ ^ 2)⁻¹ =
          Real.exp (2 * f x) * (‖gradient f x‖ ^ 2)⁻¹ := by
  have hW : ∀ᶠ z in 𝓝 x, z ∈ W := h.isOpen.mem_nhds hx
  have hL := eventually_eq_of_hasFDerivAt_zero (hW.mono fun z hz => h.hasFDerivAt_binormal hz)
  have hρ := eventually_eq_of_hasFDerivAt_zero (hW.mono fun z hz => h.hasFDerivAt_ratio hz)
  set e := ‖gradient f x‖⁻¹ • cross (T x) (gradient f x) with he
  have hP : ∀ᶠ z in 𝓝 x, HasFDerivAt
      (fun w => (w + (‖gradient f w‖ ^ 2)⁻¹ • gradient f w) -
        inner ℝ (w + (‖gradient f w‖ ^ 2)⁻¹ • gradient f w) e • e) (0 : E3 →L[ℝ] E3) z := by
    filter_upwards [hW, hL.eventually_nhds] with z hz hLz
    have hLz' := hLz.self_of_nhds
    obtain ⟨D, hD, hDu⟩ := h.hasFDerivAt_center hz
    obtain ⟨Din, hin, hinu⟩ := hasFDerivAt_inner' hD (hasFDerivAt_const e z)
    refine (hD.sub (hin.smul_const e)).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    have he1 : ‖e‖ = 1 := by rw [← hLz']; exact h.norm_binormal hz
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply, hDu, hinu,
      ContinuousLinearMap.zero_apply, inner_zero_right, zero_add, hLz', inner_smul_left,
      RCLike.conj_to_real, hee, mul_one, sub_self]
  have hPc := eventually_eq_of_hasFDerivAt_zero hP
  filter_upwards [hL, hPc, hρ] with z h1 h2 h3
  exact ⟨h1, h2, h3⟩

end FrameHyp

end

end QS.ResonantBand
