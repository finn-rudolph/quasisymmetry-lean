module

public import QS.Proofs.ZeroJoinEstimates
public import QS.Proofs.ZeroJoinCompare
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). The zero mode.

Along the `K`-orbit `x_u = Φ_u x` the rotated-back position `Q_{-u}(x_u - o)` has derivative
`Q_{-u} v(x_u)`, `v = K - R`. The orbit closes after `2π`, so (exactly)
`∫₀^{2π} Q_{-u} v(x_u) du = 0`. The zero mode at `x` is the same integral along the rotation
orbit `T_u x`. Hence the zero mode is bounded by the difference of `v` on the two orbits,
which is `JoinSetting.orbit_comparison` (proved in `ZeroJoinCompare`). This proves
`JoinSetting.mean_mode`. -/

public section

namespace QS

open Set Metric Real MeasureTheory

private theorem cross_zero_left_aux (w : E3) : cross 0 w = 0 := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2]

/-- `Q_{-u}` applied to a moving vector: `d/du Q_{-u} y(u) = Q_{-u}(y' - e × y)` for unit `e`. -/
theorem hasDerivAt_rotateVector_neg {e : E3} (he : ‖e‖ = 1) {y : ℝ → E3} {y' : E3} {u : ℝ}
    (hy : HasDerivAt y y' u) :
    HasDerivAt (fun w => rotateVector e (-w) (y w)) (rotateVector e (-u) (y' - cross e (y u))) u := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hform : (fun w => rotateVector e (-w) (y w)) = fun w =>
      cos w • y w - sin w • cross e (y w) + ((1 - cos w) * inner ℝ (y w) e) • e := by
    funext w
    simp only [rotateVector, cos_neg, sin_neg, neg_smul, sub_eq_add_neg]
  rw [hform]
  have h1 := (hasDerivAt_cos u).smul hy
  have h2 := (hasDerivAt_sin u).smul (hasDerivAt_cross (hasDerivAt_const u e) hy)
  have h3 := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_cos u)).mul
    (hy.inner ℝ (hasDerivAt_const u e))).smul_const e
  refine ((h1.sub h2).add h3).congr_deriv ?_
  simp only [rotateVector, cos_neg, sin_neg, cross_sub_right', cross_cross_eq, hee,
    inner_sub_left, inner_cross_self_left, real_inner_comm e (y u), sub_zero,
    cross_zero_left_aux, inner_zero_right, add_zero, zero_add, Pi.sub_apply]
  module

/-- **The exact zero-mean identity on the `K`-orbit** follows from periodicity. -/
theorem integral_rotateBack_flow_eq_zero {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) {o e : E3} (he : ‖e‖ = 1) {x : E3} (hx : x ∈ V) :
    ∫ u in (0 : ℝ)..2 * π, rotateVector e (-u) ((K - rotationField o e) (Φ u x)) = 0 := by
  have hmem : ∀ u, Φ u x ∈ V := fun u => act.image_eq u ▸ Set.mem_image_of_mem (Φ u) hx
  have hderiv : ∀ u, HasDerivAt (fun w => rotateVector e (-w) (Φ w x - o))
      (rotateVector e (-u) ((K - rotationField o e) (Φ u x))) u := by
    intro u
    have := hasDerivAt_rotateVector_neg he ((act.velocity x hx u).sub_const o)
    convert this using 2
    simp only [Pi.sub_apply, rotationField]
  have hflow : Continuous fun u => Φ u x :=
    continuous_iff_continuousAt.2 fun u => (act.velocity x hx u).continuousAt
  have hcont : Continuous fun u => rotateVector e (-u) ((K - rotationField o e) (Φ u x)) := by
    have hK : Continuous fun u => K (Φ u x) :=
      act.generator_smooth.continuousOn.comp_continuous hflow hmem
    have hR : Continuous fun u => rotationField o e (Φ u x) := by
      unfold rotationField
      exact continuous_cross continuous_const (hflow.sub continuous_const)
    have hv : Continuous fun u => (K - rotationField o e) (Φ u x) := hK.sub hR
    unfold rotateVector
    have h2 : Continuous fun u => cross e ((K - rotationField o e) (Φ u x)) :=
      continuous_cross continuous_const hv
    have h3 : Continuous fun u => inner ℝ ((K - rotationField o e) (Φ u x)) e :=
      hv.inner continuous_const
    exact (((continuous_cos.comp continuous_neg).smul hv).add
      ((continuous_sin.comp continuous_neg).smul h2)).add
      (((continuous_const.sub (continuous_cos.comp continuous_neg)).mul h3).smul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  have hper : Φ (2 * π) x = x := (act.free x hx (2 * π)).2 ⟨1, by simp⟩
  simp only [hper, act.zero x hx, neg_zero, rotateVector_zero]
  simp [rotateVector, cos_neg, sin_neg]

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- **Zero mode.** Proved from the exact identity and the orbit comparison. -/
theorem JoinSetting.mean_mode (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) {c : ℝ}
    (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
        (∀ y ∈ joinSlab (leaf V s t₀) o e Ψ c r τ ε, ∀ i,
          |(K - rotationField o e) y i| ≤ M) →
        ∀ x ∈ joinSlab (leaf V s t₀) o e Ψ c r τ ε, ∀ i,
          ‖azimuthalMode o e (K - rotationField o e) x i 0‖ ≤ η * M := by
  set S := leaf V s t₀
  have hScpt : IsCompact S := h.band.label.compact t₀ h.mem
  have hSinv : ∀ x ∈ S, ∀ φ, rotatePoint o e φ x ∈ S := rotatePoint_mem_leaf h.action.action
    h.unit h.action.label_invariant (eqOn_of_matchesRotationToAllOrders h.flat)
  obtain ⟨r₁, hr₁, hr₁V⟩ := hScpt.exists_cthickening_subset_open h.band.label.isOpen
    fun x hx => hx.1
  obtain ⟨r₂, hr₂, H⟩ := JoinSetting.orbit_comparison h hc
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr τ hτ η hη => ?_⟩
  obtain ⟨ε₀, hε₀, Hε⟩ := H r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩ τ hτ η hη
  refine ⟨ε₀, hε₀, fun ε hε M hM x hx i => ?_⟩
  set v := K - rotationField o e
  have hrV : cthickening r S ⊆ V := (cthickening_mono (hr.2.trans (min_le_left _ _)) S).trans hr₁V
  have hxV : x ∈ V := hrV hx.1
  have hcomp := Hε ε hε M hM x hx
  -- the two rotated-back integrands
  set f : ℝ → E3 := fun u => rotatingPullback o e v x u with hfdef
  set g : ℝ → E3 := fun u => rotateVector e (-u) (v (Φ u x)) with hgdef
  have hg0 : ∫ u in (0 : ℝ)..2 * π, g u = 0 :=
    integral_rotateBack_flow_eq_zero h.action.action h.unit hxV
  have hmem : ∀ u, Φ u x ∈ V := fun u =>
    h.action.action.image_eq u ▸ Set.mem_image_of_mem (Φ u) hxV
  have hflow : Continuous fun u => Φ u x :=
    continuous_iff_continuousAt.2 fun u => (h.action.action.velocity x hxV u).continuousAt
  have hvV : ContinuousOn v V := h.action.action.generator_smooth.continuousOn.sub
    (contDiff_rotationField o e).continuous.continuousOn
  have hgc : Continuous g := by
    have hv : Continuous fun u => v (Φ u x) := hvV.comp_continuous hflow hmem
    have h2 : Continuous fun u => cross e (v (Φ u x)) := continuous_cross continuous_const hv
    have h3 : Continuous fun u => inner ℝ (v (Φ u x)) e := hv.inner continuous_const
    simp only [hgdef, rotateVector]
    exact (((continuous_cos.comp continuous_neg).smul hv).add
      ((continuous_sin.comp continuous_neg).smul h2)).add
      (((continuous_const.sub (continuous_cos.comp continuous_neg)).mul h3).smul continuous_const)
  have hTmem : ∀ φ, rotatePoint o e φ x ∈ V := fun φ =>
    hrV (rotatePoint_mem_cthickening h.unit hSinv hx.1 φ)
  have hfc : Continuous f := continuous_rotatingPullback hvV hTmem
  have hfic : Continuous fun u => f u i := (PiLp.continuous_apply 2 _ i).comp hfc
  have hgic : Continuous fun u => g u i := (PiLp.continuous_apply 2 _ i).comp hgc
  have hgi : ∫ u in (0 : ℝ)..2 * π, g u i = 0 := by
    have := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).intervalIntegral_comp_comm
      (hgc.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [PiLp.proj_apply] at this
    rw [this, hg0, PiLp.zero_apply]
  have hdiff : ∀ u ∈ Icc (0 : ℝ) (2 * π), |f u i - g u i| ≤ η * M := by
    intro u hu
    have h1 : f u - g u = rotateVector e (-u) (v (rotatePoint o e u x) - v (Φ u x)) := by
      simp only [hfdef, hgdef, rotatingPullback, ← rotateCLM_apply, map_sub]
    calc |f u i - g u i| = ‖(f u - g u) i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖f u - g u‖ := PiLp.norm_apply_le _ i
      _ = ‖v (rotatePoint o e u x) - v (Φ u x)‖ := by rw [h1, norm_rotateVector h.unit]
      _ ≤ η * M := hcomp u hu
  have hint : |∫ u in (0 : ℝ)..2 * π, (f u i - g u i)| ≤ η * M * |2 * π - 0| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun u => f u i - g u i) (C := η * M) fun u hu => by
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_le two_pi_pos.le] at hu
        exact hdiff u (Set.Ioc_subset_Icc_self hu)
    simpa only [Real.norm_eq_abs] using this
  have hsplit : ∫ u in (0 : ℝ)..2 * π, f u i = ∫ u in (0 : ℝ)..2 * π, (f u i - g u i) := by
    rw [intervalIntegral.integral_sub (hfic.intervalIntegrable _ _)
      (hgic.intervalIntegrable _ _), hgi, sub_zero]
  have hmode : azimuthalMode o e v x i 0 =
      (1 / (2 * π - 0) : ℝ) • (((∫ u in (0 : ℝ)..2 * π, f u i) : ℝ) : ℂ) := by
    rw [azimuthalMode, fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, hfdef]
    rw [intervalIntegral.integral_ofReal]
  have hpos : (0 : ℝ) < 2 * π := two_pi_pos
  rw [hmode, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hsplit,
    sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  rw [sub_zero, abs_of_pos hpos] at hint
  calc 1 / (2 * π) * |∫ u in (0 : ℝ)..2 * π, (f u i - g u i)|
      ≤ 1 / (2 * π) * (η * M * (2 * π)) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = η * M := by field_simp

end QS
