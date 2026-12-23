module

public import QS.Proofs.ZeroJoinFixedTransverse
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-! Local comparison on meridians. At a fixed centre x take three coordinates
⟨y,T(x)⟩, ψ(y), ⟨E(y),o-x⟩. The last has differential E(x) at x by
orthogonality of E(y) to y-o. Thus we can arrange that the chart has
identity derivative. Only the local inverse is used. -/

@[expose] public section

namespace QS.Meridian.Fixed

open Set Filter Topology Metric
open scoped ContDiff

namespace Chart

noncomputable def G (f : Meridian) (x y : E3) :=
  inner ℝ y (f.T x) • f.T x + f.ψ y • f.X x + inner ℝ (f.E y) (f.o - x) • f.E x

variable {f : Meridian} {U : Set E3} {x y : E3} (h : f.Regular U)
include h

theorem smooth (x : E3) : ContDiffOn ℝ ∞ (G f x) U :=
  (((contDiffOn_id.inner ℝ contDiffOn_const).smul contDiffOn_const).add
    (h.smooth.smul contDiffOn_const)).add
      ((h.smooth_E.inner ℝ contDiffOn_const).smul contDiffOn_const)

theorem dG (x : E3) (hy : y ∈ U) (v : E3) :
    fderiv ℝ (G f x) y v = inner ℝ v (f.T x) • f.T x + fderiv ℝ f.ψ y v • f.X x +
      inner ℝ (fderiv ℝ f.E y v) (f.o - x) • f.E x := by
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ
    (hasFDerivAt_const (𝕜 := ℝ) (f.T x) y)).smul_const (f.T x)
  have h₂ := (h.diff h.smooth hy).hasFDerivAt.smul_const (f.X x)
  have h₃ := ((h.diff h.smooth_E hy).hasFDerivAt.inner ℝ
    (hasFDerivAt_const (𝕜 := ℝ) (f.o - x) y)).smul_const (f.E x)
  have hg := (h₁.add h₂).add h₃
  have he : HasFDerivAt (G f x) _ y := hg
  rw [he.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

theorem dE (hx : x ∈ U) (v : E3) :
    inner ℝ (fderiv ℝ f.E x v) (f.o - x) = inner ℝ v (f.E x) := by
  have he : ∀ z ∈ U, inner ℝ (f.E z) (z - f.o) = 0 := by
    intro z _
    rw [E, R, rotationField, inner_smul_left, inner_cross_self_right, mul_zero]
  have hd := h.deriv_orthog h.smooth_E (contDiffOn_id.sub contDiffOn_const) he hx v
  simp only [id_eq] at hd
  rw [← neg_sub x f.o, inner_neg_right, hd, neg_neg, real_inner_comm]
  rw [fderiv_sub_const, fderiv_fun_id]; rfl

theorem at_center (hx : x ∈ U) :
    HasFDerivAt (G f x) ((ContinuousLinearEquiv.refl ℝ E3) : E3 →L[ℝ] E3) x := by
  convert! (h.diff (smooth h x) hx).hasFDerivAt using 1
  ext1 v
  rw [dG h x hx, dE h hx, X, smul_smul, fderiv_eq_inner_gradient, real_inner_comm v (gradient f.ψ x)]
  have hv : inner ℝ v (gradient f.ψ x) * f.ℓ x = inner ℝ v (f.N x) := by
    rw [N, inner_smul_right, mul_comm]
  rw [hv]
  exact h.expand hx v

theorem tangent (x : E3) (hy : y ∈ U) :
    fderiv ℝ (G f x) y (f.T y) = inner ℝ (f.T y) (f.T x) • f.T x := by
  rw [dG h x hy, h.T_flux hy, h.dE_T hy, inner_zero_left, zero_smul, zero_smul, add_zero, add_zero]

theorem flux (hx : x ∈ U) (y : E3) :
    fderiv ℝ f.ψ x (G f x y) = f.ψ y := by
  have he : fderiv ℝ f.ψ x (f.E x) = 0 := by
    rw [E, map_smul, h.R_flux hx, smul_zero]
  simp only [G, map_add, map_smul, h.T_flux hx, h.X_flux hx, he, smul_eq_mul, mul_zero,
    zero_add, mul_one, add_zero]

omit h in
theorem diff_eq {z : E3} (x : E3) (he : f.E y = f.E z) (hp : f.ψ y = f.ψ z) :
    G f x y - G f x z = inner ℝ (y-z) (f.T x) • f.T x := by
  rw [G, G, he, hp, inner_sub_left]
  module

/-- Uniform inverse in a ball in the straightened coordinates. -/
theorem inverse {C : Set E3} (hC : C ⊆ U) (hx : x ∈ interior C) :
    ∃ (Y : E3 → E3) (W : Set E3), Convex ℝ W ∧ W ∈ 𝓝 (G f x x) ∧
      (∀ᶠ z in 𝓝 x, Y (G f x z) = z) ∧
      ∀ w ∈ W, Y w ∈ C ∧ G f x (Y w) = w ∧ DifferentiableAt ℝ Y w ∧
        ∃ a : ℝ, |a| ≤ 2 ∧ fderiv ℝ Y w (f.T x) = a • f.T (Y w) := by
  have hu := hC (interior_subset hx)
  have hd := at_center h hu
  have hs : ContDiffAt ℝ 1 (G f x) x :=
    ((smooth h x).contDiffAt (h.isOpen.mem_nhds hu)).of_le (by simp)
  let H := hs.toOpenPartialHomeomorph (G f x) hd one_ne_zero
  have hsx : x ∈ H.source := hs.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have htx : G f x x ∈ H.target := H.map_source hsx
  have hin : ContDiffAt ℝ 1 H.symm (G f x x) := hs.to_localInverse hd one_ne_zero
  have hy : Tendsto H.symm (𝓝 (G f x x)) (𝓝 x) := by
    simpa only [show H.symm (G f x x) = x from H.left_inv hsx] using hin.continuousAt.tendsto
  have hp : ∀ᶠ z in 𝓝 x, 1/2 < inner ℝ (f.T z) (f.T x) := by
    have ht := (h.smooth_T.continuousOn.continuousAt (h.isOpen.mem_nhds hu)).inner (𝕜 := ℝ)
      (continuousAt_const (y := f.T x))
    exact ht.eventually (lt_mem_nhds (by
      change 1/2 < inner ℝ (f.T x) (f.T x)
      rw [real_inner_self_eq_norm_sq, h.norm_T hu]; norm_num))
  obtain ⟨δ,hδ,hw⟩ := Metric.mem_nhds_iff.mp
    ((eventually_mem_set.mpr (H.open_target.mem_nhds htx)).and
      ((hy.eventually ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).and hp)).and
        (hin.eventually (by simp))))
  refine ⟨H.symm, ball (G f x x) δ, convex_ball _ _, ball_mem_nhds _ hδ,
    eventually_of_mem (H.open_source.mem_nhds hsx) (fun z hz => H.left_inv hz), ?_⟩
  intro w hwm
  obtain ⟨hw',⟨hc,hpos⟩,hs'⟩ := hw hwm
  have hdiff := hs'.differentiableAt one_ne_zero
  have hleg : G f x (H.symm w) = w := H.right_inv hw'
  refine ⟨hc, hleg, hdiff, (inner ℝ (f.T (H.symm w)) (f.T x))⁻¹, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (by linarith)), inv_le_comm₀ (by linarith) (by norm_num)]
    simpa only [one_div] using hpos.le
  · have he : H.symm ∘ G f x =ᶠ[𝓝 (H.symm w)] id :=
      eventually_of_mem (H.open_source.mem_nhds (H.map_target hw')) fun _ hz => H.left_inv hz
    have hy' := hdiff.hasFDerivAt
    have hcomp := ((show HasFDerivAt H.symm (fderiv ℝ H.symm w) (G f x (H.symm w))
        from hleg.symm ▸ hy').comp _ (h.diff (smooth h x) (hC hc)).hasFDerivAt)
    have hg := congrArg (fun L : E3 →L[ℝ] E3 => L (f.T (H.symm w)))
      ((he.fderiv_eq (𝕜 := ℝ)).symm.trans hcomp.fderiv)
    simp only [fderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      tangent h x (hC hc), map_smul] at hg
    have hne : inner ℝ (f.T (H.symm w)) (f.T x) ≠ 0 := by linarith
    exact ((congrArg (fun v => (inner ℝ (f.T (H.symm w)) (f.T x))⁻¹ • v) hg).trans
      (inv_smul_smul₀ hne _)).symm

end Chart
end QS.Meridian.Fixed
