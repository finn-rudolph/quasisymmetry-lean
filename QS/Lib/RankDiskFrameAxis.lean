module

public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrameJet
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskFrenet
import QS.Lib.FrenetPlanar
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The chart of a strength disk at its axis, to first order.

At the center `(l, 0)` of every slice:
* the field is the unit tangent, `B ∘ X = X_l = T`, and the speed `q` has zero differential;
* `X_x = N/k + s k L` and `X_y = k L` (`Xx_center`, `Xy_center`), i.e. the linear shape
  `(x, z, 0)` in the basis `(N/k, kL, T)` after the shear `y = z - s x`;
* the curl of the covariant pairing gives
  `2 Λ(0) = ⟪∂ₗX_x, X_y⟫ - ⟪∂ₗX_y, X_x⟫ + H_xx |X_y|² + H_yy |X_x|²` in the diagonal gauge
  (`curl_center`).

Inputs: `velocity`, `strength`, `area`, `normalized`, `covariant_l/x/y` (through `velocity`),
`critical`, `bounds` (only `ρ = 0` on the axis) and the Frenet frame of the axis. -/

@[expose] public section

namespace QS.RankDisk

open QS.RankOne Filter Topology
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-- The field along the chart, `(1 + x)² X_*(Y)`: `B ∘ X` on the domain by `velocity`. -/
noncomputable def chartField (d : RankOne.Disk) (u : ℝ × ℝ × ℝ) : E3 :=
  (1 + u.2.1) ^ 2 • fderiv ℝ d.X u (d.Y u.2)

/-! ### Smoothness of the chart -/

theorem center_mem (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ((l, 0) : ℝ × ℝ × ℝ) ∈ d.domain :=
  ⟨trivial, zero_mem_base' hd⟩

theorem field_eq_chartField (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.domain) :
    B (d.X u) = chartField d u :=
  hd.velocity u hu

theorem X_contDiffAt (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.domain) :
    ContDiffAt ℝ ∞ d.X u :=
  hd.smooth.contDiffAt ((domain_isOpen d).mem_nhds hu)

theorem hasFDerivAt_X (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.domain) :
    HasFDerivAt d.X (fderiv ℝ d.X u) u :=
  ((X_contDiffAt hd hu).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_fderiv_X (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ d.domain) :
    HasFDerivAt (fderiv ℝ d.X) (fderiv ℝ (fderiv ℝ d.X) u) u :=
  (((hd.smooth.fderiv_of_isOpen (domain_isOpen d) (m := ∞) (by simp)).differentiableOn
    (by simp) u hu).differentiableAt ((domain_isOpen d).mem_nhds hu)).hasFDerivAt

/-- The second derivative of the chart is symmetric. -/
theorem fderiv_fderiv_X_symm (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.domain)
    (v w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ d.X) u v w = fderiv ℝ (fderiv ℝ d.X) u w v :=
  (X_contDiffAt hd hu).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w

theorem clm_triple (D : ℝ × ℝ × ℝ →L[ℝ] E3) (a b c : ℝ) :
    D (a, b, c) = a • D (1, 0, 0) + b • D (0, 1, 0) + c • D (0, 0, 1) := by
  have e : ((a, b, c) : ℝ × ℝ × ℝ) =
      a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, 1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul]

/-- Differentiating along the axis: `∂ₗ (X_* w)(l, 0) = X'' (e_l, w)`. -/
theorem hasDerivAt_fderiv_X_center (hd : IsStrengthDisk V B p d) (l : ℝ) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ d.X (t, 0) w)
      (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) w) l := by
  have hline : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) l :=
    (hasDerivAt_id l).prodMk (hasDerivAt_const l (0 : ℝ × ℝ))
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ d.X (t, 0))
      (fderiv ℝ (fderiv ℝ d.X) (l, 0) ((1 : ℝ), (0 : ℝ × ℝ))) l :=
    (hasFDerivAt_fderiv_X hd (center_mem hd l)).comp_hasDerivAt l hline
  have h := h1.clm_apply (hasDerivAt_const l w)
  rw [map_zero, add_zero] at h
  rw [show ((1, 0, 0) : ℝ × ℝ × ℝ) = ((1 : ℝ), (0 : ℝ × ℝ)) from rfl]
  exact h

theorem hasDerivAt_axis (hd : IsStrengthDisk V B p d) (l : ℝ) :
    HasDerivAt d.axis (d.Xl (l, 0)) l := by
  have hline : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ × ℝ)) l :=
    (hasDerivAt_id l).prodMk (hasDerivAt_const l (0 : ℝ × ℝ))
  exact (hasFDerivAt_X hd (center_mem hd l)).comp_hasDerivAt l hline

/-- The unit tangent of the axis is `X_l` at the center. -/
theorem tangent_eq (hd : IsStrengthDisk V B p d) (l : ℝ) : deriv d.axis l = d.Xl (l, 0) :=
  (hasDerivAt_axis hd l).deriv

/-! ### The field and the speed at the center -/

theorem speed_center (hd : IsStrengthDisk V B p d) : d.q 0 = 1 := by
  have h := hd.normalized 0 (zero_mem_base' hd)
  rw [hd.H_zero, hd.pairing_unit, map_zero, mul_zero, sub_zero, one_mul] at h
  exact h

theorem Hx_center (hd : IsStrengthDisk V B p d) : d.Hx 0 = 0 := by
  simp [Disk.Hx, hd.critical]

theorem Hy_center (hd : IsStrengthDisk V B p d) : d.Hy 0 = 0 := by
  simp [Disk.Hy, hd.critical]

/-- On the axis the field is the unit tangent. -/
theorem chartField_center (hd : IsStrengthDisk V B p d) (l : ℝ) :
    chartField d (l, 0) = deriv d.axis l := by
  rw [tangent_eq hd l]
  simp [chartField, Disk.Y, Hx_center hd, Hy_center hd, speed_center hd, Disk.Xl]

/-- The fluctuation vanishes on the axis (`bounds` at order zero and power one). -/
theorem multiplier_center (hd : IsStrengthDisk V B p d) (l : ℝ) : d.ρ (l, 0) = 0 := by
  obtain ⟨r, C, hr, -, -, hb⟩ := hd.bounds 0 1
  have h := hb l 0 (by simpa using pow_pos hr 2)
  rw [norm_iteratedFDeriv_zero, Hx_center hd, Hy_center hd] at h
  simpa using h

/-- The normalization `a(H) q = 1 - Λ ⟪dH, z⟫` gives `dq(0) = 0`, since `a ∘ H` has zero differential
at the center (`a` is differentiable from the right and `H` is critical). -/
theorem fderiv_speed_center (hd : IsStrengthDisk V B p d) : fderiv ℝ d.q 0 = 0 := by
  have h0 := zero_mem_base' hd
  have hbase : d.base ∈ 𝓝 (0 : ℝ × ℝ) := (base_isOpen d).mem_nhds h0
  have hH : HasFDerivAt d.H (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    have := Frame.hasFDerivAt_of_mem (base_isOpen d) hd.H_smooth h0
    rwa [hd.critical] at this
  have ha : HasFDerivWithinAt d.a (fderivWithin ℝ d.a (Set.Ico 0 d.δ) (d.H 0))
      (Set.Ico 0 d.δ) (d.H 0) :=
    (hd.pairing_smooth.differentiableOn (by simp) _ (hd.H_range 0 h0)).hasFDerivWithinAt
  have haH := ha.comp_hasFDerivAt (0 : ℝ × ℝ) hH
    (by filter_upwards [hbase] with z hz using hd.H_range z hz)
  have hq := Frame.hasFDerivAt_of_mem (base_isOpen d) hd.speed_smooth h0
  have hL := Frame.hasFDerivAt_of_mem (base_isOpen d) hd.lambda_smooth h0
  have hD := Frame.hasFDerivAt_fderiv_of_mem (base_isOpen d) hd.H_smooth h0
  have hlhs := haH.mul hq
  have hrhs := (hasFDerivAt_const (1 : ℝ) (0 : ℝ × ℝ)).sub
    (hL.mul (hD.clm_apply (hasFDerivAt_id (0 : ℝ × ℝ))))
  have heq : (fun z => (d.a ∘ d.H) z * d.q z) =ᶠ[𝓝 0]
      fun z => 1 - d.Λ z * fderiv ℝ d.H z (id z) := by
    filter_upwards [hbase] with z hz
    exact hd.normalized z hz
  have huniq := hlhs.unique (hrhs.congr_of_eventuallyEq heq)
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) huniq
  simpa [hd.H_zero, hd.pairing_unit, hd.critical, speed_center hd] using this

/-- The differential of the field at the center. -/
theorem hasFDerivAt_chartField_center (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ∃ W' : ℝ × ℝ × ℝ →L[ℝ] E3, HasFDerivAt (chartField d) W' (l, 0) ∧ ∀ v : ℝ × ℝ × ℝ,
      W' v = (2 * v.2.1) • d.Xl (l, 0) + fderiv ℝ (fderiv ℝ d.X) (l, 0) v (1, 0, 0) +
        (-fderiv ℝ (fderiv ℝ d.H) 0 v.2 (0, 1)) • d.Xx (l, 0) +
        fderiv ℝ (fderiv ℝ d.H) 0 v.2 (1, 0) • d.Xy (l, 0) := by
  have hu := center_mem hd l
  have h0 := zero_mem_base' hd
  have hsnd : HasFDerivAt (fun u : ℝ × ℝ × ℝ => u.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ((l, 0) : ℝ × ℝ × ℝ) := hasFDerivAt_snd
  have hF : HasFDerivAt (fun u : ℝ × ℝ × ℝ => (1 + u.2.1) ^ 2) _ (l, 0) :=
    ((hsnd.fst).const_add 1).pow 2
  have hq := Frame.hasFDerivAt_of_mem (base_isOpen d) hd.speed_smooth h0
  have hD := Frame.hasFDerivAt_fderiv_of_mem (base_isOpen d) hd.H_smooth h0
  have hHx : HasFDerivAt d.Hx _ (0 : ℝ × ℝ) :=
    hD.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (0 : ℝ × ℝ))
  have hHy : HasFDerivAt d.Hy _ (0 : ℝ × ℝ) :=
    hD.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (0 : ℝ × ℝ))
  have hY : HasFDerivAt (fun u : ℝ × ℝ × ℝ => d.Y u.2) _ (l, 0) :=
    (hq.comp ((l, 0) : ℝ × ℝ × ℝ) hsnd).prodMk
      ((hHy.comp ((l, 0) : ℝ × ℝ × ℝ) hsnd).neg.prodMk (hHx.comp ((l, 0) : ℝ × ℝ × ℝ) hsnd))
  have hXY := (hasFDerivAt_fderiv_X hd hu).clm_apply hY
  have hcf := hF.smul hXY
  refine ⟨_, hcf, fun v => ?_⟩
  rw [fderiv_speed_center hd] at hY ⊢
  simp [Disk.Y, Hx_center hd, Hy_center hd, speed_center hd]
  rw [clm_triple (fderiv ℝ d.X (l, 0)) 0]
  simp only [Disk.Xl, Disk.Xx, Disk.Xy, zero_smul, zero_add, neg_smul]
  abel

theorem hasFDerivAt_chartField (hd : IsStrengthDisk V B p d) (l : ℝ) :
    HasFDerivAt (chartField d) (fderiv ℝ (chartField d) (l, 0)) (l, 0) := by
  obtain ⟨W', hW, -⟩ := hasFDerivAt_chartField_center hd l
  rw [hW.fderiv]
  exact hW

/-- The differential of the field at the center:
`W'(v) = 2 v_x T + X''(v, e_l) - H''(v, e_y) X_x + H''(v, e_x) X_y`. -/
theorem fderiv_chartField_center (hd : IsStrengthDisk V B p d) (l : ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (chartField d) (l, 0) v =
      (2 * v.2.1) • deriv d.axis l + fderiv ℝ (fderiv ℝ d.X) (l, 0) v (1, 0, 0) +
        (-fderiv ℝ (fderiv ℝ d.H) 0 v.2 (0, 1)) • d.Xx (l, 0) +
        fderiv ℝ (fderiv ℝ d.H) 0 v.2 (1, 0) • d.Xy (l, 0) := by
  obtain ⟨W', hW, hW'⟩ := hasFDerivAt_chartField_center hd l
  rw [hW.fderiv, hW', tangent_eq hd l]

/-- `X_x ⊥ T` on the axis (`covariant_x` at the center). -/
theorem inner_Xx_tangent (hd : IsStrengthDisk V B p d) (l : ℝ) :
    inner ℝ (d.Xx (l, 0)) (deriv d.axis l) = 0 := by
  have h := hd.covariant_x (l, 0) (center_mem hd l)
  rw [field_eq_chartField hd (center_mem hd l), chartField_center hd l] at h
  simp only [Prod.snd_zero, Hx_center hd, mul_zero, add_zero, neg_zero, zero_mul] at h
  rw [real_inner_comm]
  exact h

/-- `X_y ⊥ T` on the axis (`covariant_y` at the center). -/
theorem inner_Xy_tangent (hd : IsStrengthDisk V B p d) (l : ℝ) :
    inner ℝ (d.Xy (l, 0)) (deriv d.axis l) = 0 := by
  have h := hd.covariant_y (l, 0) (center_mem hd l)
  rw [field_eq_chartField hd (center_mem hd l), chartField_center hd l] at h
  simp only [Prod.fst_zero, Hy_center hd, mul_zero, add_zero, zero_mul] at h
  rw [real_inner_comm]
  exact h

theorem inner_tangent_Xx (hd : IsStrengthDisk V B p d) (l : ℝ) :
    inner ℝ (deriv d.axis l) (d.Xx (l, 0)) = 0 := by
  rw [real_inner_comm]
  exact inner_Xx_tangent hd l

theorem inner_tangent_Xy (hd : IsStrengthDisk V B p d) (l : ℝ) :
    inner ℝ (deriv d.axis l) (d.Xy (l, 0)) = 0 := by
  rw [real_inner_comm]
  exact inner_Xy_tangent hd l

theorem hasFDerivAt_snd3 (l : ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ => u.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ((l, 0) : ℝ × ℝ × ℝ) :=
  hasFDerivAt_snd

/-- Differentiating `|B ∘ X|² = (1 + x)²` at the center: `⟪X''(v, e_l), T⟫ = -v_x`. -/
theorem inner_second_tangent (hd : IsStrengthDisk V B p d) (l : ℝ) (v : ℝ × ℝ × ℝ) :
    inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) v (1, 0, 0)) (deriv d.axis l) = -v.2.1 := by
  have hu := center_mem hd l
  have hW := hasFDerivAt_chartField hd l
  have hR : HasFDerivAt (fun u : ℝ × ℝ × ℝ => (1 + u.2.1) ^ 2) _ (l, 0) :=
    (((hasFDerivAt_snd3 l).fst).const_add 1).pow 2
  have hL := hW.inner ℝ hW
  have heq : (fun u => inner ℝ (chartField d u) (chartField d u)) =ᶠ[𝓝 (l, 0)]
      fun u : ℝ × ℝ × ℝ => (1 + u.2.1) ^ 2 := by
    filter_upwards [(domain_isOpen d).mem_nhds hu] with u hu'
    rw [real_inner_self_eq_norm_sq, ← field_eq_chartField hd hu', hd.strength u hu']
  have := congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L v) (hL.unique (hR.congr_of_eventuallyEq heq))
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, fderiv_chartField_center hd l v, chartField_center hd l] at this
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_neg_left,
    inner_neg_right, hd.unit_speed l, inner_tangent_Xx hd l, inner_tangent_Xy hd l,
    inner_Xx_tangent hd l, inner_Xy_tangent hd l,
    real_inner_comm (deriv d.axis l) (fderiv ℝ (fderiv ℝ d.X) (l, 0) v (1, 0, 0))] at this
  rw [real_inner_comm]
  linarith

/-- Differentiating `⟪B, X_x⟫ = -y Λ + ρ H_x` at the center. -/
theorem covariant_x_center (hd : IsStrengthDisk V B p d) (l : ℝ) (v : ℝ × ℝ × ℝ) :
    inner ℝ (fderiv ℝ (chartField d) (l, 0) v) (d.Xx (l, 0)) +
      inner ℝ (deriv d.axis l) (fderiv ℝ (fderiv ℝ d.X) (l, 0) v (0, 1, 0)) =
        -(v.2.2 * d.Λ 0) := by
  have hu := center_mem hd l
  have h0 := zero_mem_base' hd
  have hW := hasFDerivAt_chartField hd l
  have hXx : HasFDerivAt (fun u => fderiv ℝ d.X u (0, 1, 0)) _ (l, 0) :=
    (hasFDerivAt_fderiv_X hd hu).clm_apply
      (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℝ) ((l, 0) : ℝ × ℝ × ℝ))
  have hL := hW.inner ℝ hXx
  have hΛ : HasFDerivAt (fun u : ℝ × ℝ × ℝ => d.Λ u.2) _ (l, 0) :=
    (Frame.hasFDerivAt_of_mem (base_isOpen d) hd.lambda_smooth h0).comp
      ((l, 0) : ℝ × ℝ × ℝ) (hasFDerivAt_snd3 l)
  have hρ : HasFDerivAt d.ρ (fderiv ℝ d.ρ (l, 0)) (l, 0) :=
    ((hd.multiplier_smooth.differentiableOn (by simp) _ hu).differentiableAt
      ((domain_isOpen d).mem_nhds hu)).hasFDerivAt
  have hHx0 : HasFDerivAt d.Hx _ (0 : ℝ × ℝ) :=
    (Frame.hasFDerivAt_fderiv_of_mem (base_isOpen d) hd.H_smooth h0).clm_apply
      (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (0 : ℝ × ℝ))
  have hHx := hHx0.comp ((l, 0) : ℝ × ℝ × ℝ) (hasFDerivAt_snd3 l)
  have hR := (((hasFDerivAt_snd3 l).snd).neg.mul hΛ).add (hρ.mul hHx)
  have heq : (fun u => inner ℝ (chartField d u) (fderiv ℝ d.X u (0, 1, 0))) =ᶠ[𝓝 (l, 0)]
      fun u : ℝ × ℝ × ℝ => -u.2.2 * d.Λ u.2 + d.ρ u * d.Hx u.2 := by
    filter_upwards [(domain_isOpen d).mem_nhds hu] with u hu'
    rw [← field_eq_chartField hd hu']
    exact hd.covariant_x u hu'
  have := congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L v) (hL.unique (hR.congr_of_eventuallyEq heq))
  simp only [Disk.Xx]
  simp [fderivInnerCLM_apply, chartField_center hd l, multiplier_center hd l, Hx_center hd] at this
  linarith

/-- Differentiating `⟪B, X_y⟫ = x Λ + ρ H_y` at the center. -/
theorem covariant_y_center (hd : IsStrengthDisk V B p d) (l : ℝ) (v : ℝ × ℝ × ℝ) :
    inner ℝ (fderiv ℝ (chartField d) (l, 0) v) (d.Xy (l, 0)) +
      inner ℝ (deriv d.axis l) (fderiv ℝ (fderiv ℝ d.X) (l, 0) v (0, 0, 1)) =
        v.2.1 * d.Λ 0 := by
  have hu := center_mem hd l
  have h0 := zero_mem_base' hd
  have hW := hasFDerivAt_chartField hd l
  have hXy : HasFDerivAt (fun u => fderiv ℝ d.X u (0, 0, 1)) _ (l, 0) :=
    (hasFDerivAt_fderiv_X hd hu).clm_apply
      (hasFDerivAt_const ((0, 0, 1) : ℝ × ℝ × ℝ) ((l, 0) : ℝ × ℝ × ℝ))
  have hL := hW.inner ℝ hXy
  have hΛ : HasFDerivAt (fun u : ℝ × ℝ × ℝ => d.Λ u.2) _ (l, 0) :=
    (Frame.hasFDerivAt_of_mem (base_isOpen d) hd.lambda_smooth h0).comp
      ((l, 0) : ℝ × ℝ × ℝ) (hasFDerivAt_snd3 l)
  have hρ : HasFDerivAt d.ρ (fderiv ℝ d.ρ (l, 0)) (l, 0) :=
    ((hd.multiplier_smooth.differentiableOn (by simp) _ hu).differentiableAt
      ((domain_isOpen d).mem_nhds hu)).hasFDerivAt
  have hHy0 : HasFDerivAt d.Hy _ (0 : ℝ × ℝ) :=
    (Frame.hasFDerivAt_fderiv_of_mem (base_isOpen d) hd.H_smooth h0).clm_apply
      (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (0 : ℝ × ℝ))
  have hHy := hHy0.comp ((l, 0) : ℝ × ℝ × ℝ) (hasFDerivAt_snd3 l)
  have hR := (((hasFDerivAt_snd3 l).fst).mul hΛ).add (hρ.mul hHy)
  have heq : (fun u => inner ℝ (chartField d u) (fderiv ℝ d.X u (0, 0, 1))) =ᶠ[𝓝 (l, 0)]
      fun u : ℝ × ℝ × ℝ => u.2.1 * d.Λ u.2 + d.ρ u * d.Hy u.2 := by
    filter_upwards [(domain_isOpen d).mem_nhds hu] with u hu'
    rw [← field_eq_chartField hd hu']
    exact hd.covariant_y u hu'
  have := congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L v) (hL.unique (hR.congr_of_eventuallyEq heq))
  simp only [Disk.Xy]
  simp [fderivInnerCLM_apply, chartField_center hd l, multiplier_center hd l, Hy_center hd] at this
  linarith

/-! ### The first-order frame at the axis -/

section frame

variable (hd : IsStrengthDisk V B p d)
include hd

/-- `⟪X_x, N⟫ = 1/k` on the axis: differentiate `⟪X_x, T⟫ = 0` along the axis. -/
theorem inner_Xx_normal (l : ℝ) :
    inner ℝ (d.Xx (l, 0)) (Frenet.normal d.axis l) = (Frenet.curvature d.axis l)⁻¹ := by
  have h1 := inner_deriv_sum_eq_zero (hasDerivAt_fderiv_X_center hd l (0, 1, 0))
    (Frame.hasDerivAt_tangent hd.smooth_axis hd.curvature_pos l) (c := 0)
    (fun t => inner_Xx_tangent hd t)
  have h2 := inner_second_tangent hd l (0, 1, 0)
  rw [fderiv_fderiv_X_symm hd (center_mem hd l) (1, 0, 0) (0, 1, 0), inner_smul_right] at h1
  have h3 : Frenet.curvature d.axis l * inner ℝ (d.Xx (l, 0)) (Frenet.normal d.axis l) = 1 := by
    simp only at h2
    show Frenet.curvature d.axis l * inner ℝ (fderiv ℝ d.X (l, 0) (0, 1, 0))
      (Frenet.normal d.axis l) = 1
    linarith
  exact eq_inv_of_mul_eq_one_right h3

/-- `⟪X_y, N⟫ = 0` on the axis. -/
theorem inner_Xy_normal (l : ℝ) : inner ℝ (d.Xy (l, 0)) (Frenet.normal d.axis l) = 0 := by
  have h1 := inner_deriv_sum_eq_zero (hasDerivAt_fderiv_X_center hd l (0, 0, 1))
    (Frame.hasDerivAt_tangent hd.smooth_axis hd.curvature_pos l) (c := 0)
    (fun t => inner_Xy_tangent hd t)
  have h2 := inner_second_tangent hd l (0, 0, 1)
  rw [fderiv_fderiv_X_symm hd (center_mem hd l) (1, 0, 0) (0, 0, 1), inner_smul_right] at h1
  have h3 : Frenet.curvature d.axis l * inner ℝ (d.Xy (l, 0)) (Frenet.normal d.axis l) = 0 := by
    simp only at h2
    show Frenet.curvature d.axis l * inner ℝ (fderiv ℝ d.X (l, 0) (0, 0, 1))
      (Frenet.normal d.axis l) = 0
    linarith
  exact (mul_eq_zero.mp h3).resolve_left (hd.curvature_pos l).ne'

theorem Xy_eq_binormal_component (l : ℝ) :
    d.Xy (l, 0) =
      inner ℝ (d.Xy (l, 0)) (Frenet.binormal d.axis l) • Frenet.binormal d.axis l := by
  have h := Frame.frame_sum hd.smooth_axis hd.unit_speed hd.curvature_pos l (d.Xy (l, 0))
  rw [inner_Xy_tangent hd l, inner_Xy_normal hd l, zero_smul, zero_smul, zero_add,
    zero_add] at h
  exact h

/-- `⟪X_y, L⟫ = k` on the axis (`area` at the center). -/
theorem inner_Xy_binormal (l : ℝ) :
    inner ℝ (d.Xy (l, 0)) (Frenet.binormal d.axis l) = Frenet.curvature d.axis l := by
  have hk := (hd.curvature_pos l).ne'
  have h := hd.area (l, 0) (center_mem hd l)
  rw [← tangent_eq hd l, Xy_eq_binormal_component hd l, cross_smul_left,
    Frame.cross_binormal_tangent hd.smooth_axis hd.unit_speed hd.curvature_pos l,
    inner_smul_right, inner_Xx_normal hd l] at h
  simp only [Prod.fst_zero, add_zero, one_pow, one_mul] at h
  field_simp at h
  exact h

theorem inner_Xx_binormal (l : ℝ) :
    inner ℝ (d.Xx (l, 0)) (Frenet.binormal d.axis l) =
      d.tilt l * Frenet.curvature d.axis l := by
  rw [Disk.tilt, div_mul_cancel₀ _ (hd.curvature_pos l).ne']

/-- The first-order frame: `X_x = N/k + s k L` on the axis. -/
theorem Xx_center (l : ℝ) :
    d.Xx (l, 0) = (Frenet.curvature d.axis l)⁻¹ • Frenet.normal d.axis l +
      (d.tilt l * Frenet.curvature d.axis l) • Frenet.binormal d.axis l := by
  have h := Frame.frame_sum hd.smooth_axis hd.unit_speed hd.curvature_pos l (d.Xx (l, 0))
  rw [inner_Xx_tangent hd l, inner_Xx_normal hd l, inner_Xx_binormal hd l, zero_smul,
    zero_add] at h
  exact h

/-- The first-order frame: `X_y = k L` on the axis. -/
theorem Xy_center (l : ℝ) :
    d.Xy (l, 0) = Frenet.curvature d.axis l • Frenet.binormal d.axis l := by
  have h := Xy_eq_binormal_component hd l
  rw [inner_Xy_binormal hd l] at h
  exact h

end frame

end QS.RankDisk
