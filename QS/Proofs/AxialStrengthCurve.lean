module

public import QS.Defs.Curves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Local structure of a closed curve near one of its points.

* `closedCurve_exists_int_of_eq`: equal values differ in parameter by a multiple of the period.
* `closedCurve_tangent_cone`: near `γ τ₀` the whole image lies in any cone of half-angle
  `arcsin ε` around the tangent line, in the sense `|⟨y - γ τ₀, e⟩| ≤ ε |y - γ τ₀|` for every `e`
  orthogonal to `γ' τ₀`. Only `C¹`, the period, injectivity on `[0, L)` and `γ' ≠ 0` are used.
* `axis_tangent_cone`: the same for the magnetic axis, with `e ⊥ B(x₀)`. -/

public section

namespace QS

namespace Axial

open Set Filter Topology

/-- Equal values of a closed curve have parameters differing by a multiple of the period. -/
theorem closedCurve_exists_int_of_eq {γ : ℝ → E3} {L : ℝ} (hγ : IsClosedCurve γ L) {σ τ : ℝ}
    (h : γ σ = γ τ) : ∃ k : ℤ, σ - τ = k * L := by
  have hL := hγ.period_pos
  have hσ : γ (toIcoMod hL 0 σ) = γ σ := by
    rw [← self_sub_toIcoDiv_zsmul hL 0 σ, hγ.periodic.sub_zsmul_eq]
  have hτ : γ (toIcoMod hL 0 τ) = γ τ := by
    rw [← self_sub_toIcoDiv_zsmul hL 0 τ, hγ.periodic.sub_zsmul_eq]
  have hmσ := toIcoMod_mem_Ico hL 0 σ
  have hmτ := toIcoMod_mem_Ico hL 0 τ
  rw [zero_add] at hmσ hmτ
  have heq : toIcoMod hL 0 σ = toIcoMod hL 0 τ := hγ.injOn hmσ hmτ (by rw [hσ, hτ, h])
  refine ⟨toIcoDiv hL 0 σ - toIcoDiv hL 0 τ, ?_⟩
  have e1 := self_sub_toIcoDiv_zsmul hL 0 σ
  have e2 := self_sub_toIcoDiv_zsmul hL 0 τ
  rw [zsmul_eq_mul] at e1 e2
  push_cast
  linarith

/-- Tangent cone of a closed curve at one of its points. -/
theorem closedCurve_tangent_cone {γ : ℝ → E3} {L : ℝ} (hγ : IsClosedCurve γ L) (τ₀ : ℝ)
    {e : E3} (he : inner ℝ (deriv γ τ₀) e = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ τ : ℝ, ‖γ τ - γ τ₀‖ < r → |inner ℝ (γ τ - γ τ₀) e| ≤ ε * ‖γ τ - γ τ₀‖ := by
  have hL := hγ.period_pos
  set v₀ := deriv γ τ₀ with hv₀_def
  have hv₀ : 0 < ‖v₀‖ := norm_pos_iff.2 (hγ.deriv_ne_zero τ₀)
  have hγd : Differentiable ℝ γ := hγ.contDiff.differentiable one_ne_zero
  have hcont : Continuous (deriv γ) := hγ.contDiff.continuous_deriv le_rfl
  -- the tolerance on the derivative
  set η := min (‖v₀‖ / 2) (ε * ‖v₀‖ / (2 * (‖e‖ + 1))) with hη_def
  have hη : 0 < η := lt_min (half_pos hv₀) (by positivity)
  have hη1 : η ≤ ‖v₀‖ / 2 := min_le_left _ _
  have hη2 : η ≤ ε * ‖v₀‖ / (2 * (‖e‖ + 1)) := min_le_right _ _
  obtain ⟨δ₀, hδ₀, hδ₀η⟩ := Metric.continuous_iff.1 hcont τ₀ η hη
  set δ := min (δ₀ / 2) (L / 4) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by linarith)
  have hδL : 2 * δ ≤ L := by
    have := min_le_right (δ₀ / 2) (L / 4); linarith
  -- the local estimate on `[τ₀ - δ, τ₀ + δ]`
  have hloc : ∀ τ, |τ - τ₀| ≤ δ →
      |inner ℝ (γ τ - γ τ₀) e| ≤ ε * ‖γ τ - γ τ₀‖ := by
    intro τ hτ
    have hf : ∀ σ, HasDerivAt (fun σ => γ σ - σ • v₀) (deriv γ σ - v₀) σ := fun σ => by
      have h1 := (hγd σ).hasDerivAt.sub ((hasDerivAt_id' σ).smul_const v₀)
      rwa [one_smul] at h1
    have hS : Convex ℝ (Icc (τ₀ - δ) (τ₀ + δ)) := convex_Icc _ _
    have hbound : ∀ σ ∈ Icc (τ₀ - δ) (τ₀ + δ), ‖deriv (fun σ => γ σ - σ • v₀) σ‖ ≤ η := by
      intro σ hσ
      rw [(hf σ).deriv, ← dist_eq_norm]
      refine (hδ₀η σ ?_).le
      rw [Real.dist_eq, abs_lt]
      have := min_le_left (δ₀ / 2) (L / 4)
      constructor <;> linarith [hσ.1, hσ.2]
    have hmv := hS.norm_image_sub_le_of_norm_deriv_le (fun σ _ => (hf σ).differentiableAt) hbound
      (show τ₀ ∈ Icc (τ₀ - δ) (τ₀ + δ) from ⟨by linarith, by linarith⟩)
      (show τ ∈ Icc (τ₀ - δ) (τ₀ + δ) from ⟨by linarith [(abs_le.1 hτ).1],
        by linarith [(abs_le.1 hτ).2]⟩)
    set R := γ τ - γ τ₀ - (τ - τ₀) • v₀ with hR_def
    have hfR : (γ τ - τ • v₀) - (γ τ₀ - τ₀ • v₀) = R := by
      simp only [hR_def, sub_smul]; abel
    rw [hfR, Real.norm_eq_abs] at hmv
    have hinner : inner ℝ (γ τ - γ τ₀) e = inner ℝ R e := by
      rw [hR_def, inner_sub_left (γ τ - γ τ₀) ((τ - τ₀) • v₀) e, real_inner_smul_left, he,
        mul_zero, sub_zero]
    have h1 : |inner ℝ R e| ≤ η * |τ - τ₀| * ‖e‖ :=
      (abs_real_inner_le_norm R e).trans (mul_le_mul_of_nonneg_right hmv (norm_nonneg e))
    have h2 : ‖v₀‖ / 2 * |τ - τ₀| ≤ ‖γ τ - γ τ₀‖ := by
      have hsplit : γ τ - γ τ₀ = (τ - τ₀) • v₀ + R := by rw [hR_def]; abel
      have := norm_sub_norm_le ((τ - τ₀) • v₀) (-R)
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_smul, Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (τ - τ₀)]
    rw [hinner]
    refine h1.trans ?_
    -- `η |τ - τ₀| ‖e‖ ≤ ε (‖v₀‖/2) |τ - τ₀| ≤ ε ‖γ τ - γ τ₀‖`
    have h3 : η * ‖e‖ ≤ ε * (‖v₀‖ / 2) := by
      have hpos : 0 < 2 * (‖e‖ + 1) := by positivity
      have : η * (2 * (‖e‖ + 1)) ≤ ε * ‖v₀‖ := by
        have := (le_div_iff₀ hpos).1 hη2; linarith
      nlinarith [norm_nonneg e, hη.le]
    calc η * |τ - τ₀| * ‖e‖ = (η * ‖e‖) * |τ - τ₀| := by ring
      _ ≤ (ε * (‖v₀‖ / 2)) * |τ - τ₀| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ = ε * (‖v₀‖ / 2 * |τ - τ₀|) := by ring
      _ ≤ ε * ‖γ τ - γ τ₀‖ := mul_le_mul_of_nonneg_left h2 hε.le
  -- the far part of one period stays away from `γ τ₀`
  have hK : IsCompact (Icc (τ₀ + δ) (τ₀ + L - δ)) := isCompact_Icc
  have hKne : (Icc (τ₀ + δ) (τ₀ + L - δ)).Nonempty := nonempty_Icc.2 (by linarith)
  have hγc : Continuous γ := hγd.continuous
  obtain ⟨σ₁, hσ₁, hmin⟩ := hK.exists_isMinOn hKne (f := fun σ => ‖γ σ - γ τ₀‖)
    (by fun_prop)
  set m := ‖γ σ₁ - γ τ₀‖ with hm_def
  have hm : 0 < m := by
    rw [hm_def, norm_pos_iff, sub_ne_zero]
    intro heq
    obtain ⟨k, hk⟩ := closedCurve_exists_int_of_eq hγ heq
    have hlo : (0 : ℝ) < k * L := by rw [← hk]; linarith [hσ₁.1]
    have hhi : (k : ℝ) * L < 1 * L := by rw [← hk]; linarith [hσ₁.2]
    have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left hlo hL.le
    have hk1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hhi hL.le
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  refine ⟨m, hm, fun τ hτ => ?_⟩
  have hγτ' : γ (toIcoMod hL (τ₀ - δ) τ) = γ τ := by
    rw [← self_sub_toIcoDiv_zsmul hL (τ₀ - δ) τ, hγ.periodic.sub_zsmul_eq]
  have hτ'mem := toIcoMod_mem_Ico hL (τ₀ - δ) τ
  set τ' := toIcoMod hL (τ₀ - δ) τ
  rw [← hγτ'] at hτ ⊢
  refine hloc τ' ?_
  rw [abs_le]
  refine ⟨by linarith [hτ'mem.1], ?_⟩
  by_contra hfar
  rw [not_le] at hfar
  have hin : τ' ∈ Icc (τ₀ + δ) (τ₀ + L - δ) := ⟨by linarith, by linarith [hτ'mem.2]⟩
  have := hmin hin
  simp only [mem_ofPred_eq] at this
  linarith

/-- Tangent cone of the magnetic axis at `x₀`, for directions orthogonal to `B(x₀)`. -/
theorem axis_tangent_cone {U Γ : Set E3} {B : E3 → E3} (hax : IsMagneticAxis U Γ B) {x₀ e : E3}
    (hx₀ : x₀ ∈ Γ) (he : inner ℝ (B x₀) e = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y ∈ Γ, ‖y - x₀‖ < r → |inner ℝ (y - x₀) e| ≤ ε * ‖y - x₀‖ := by
  obtain ⟨-, γ, L, hγ, hrange, hder⟩ := hax
  rw [← hrange] at hx₀
  obtain ⟨τ₀, rfl⟩ := hx₀
  obtain ⟨r, hr, hcone⟩ := closedCurve_tangent_cone hγ τ₀ (by rw [hder]; exact he) hε
  refine ⟨r, hr, fun y hy hyr => ?_⟩
  rw [← hrange] at hy
  obtain ⟨τ, rfl⟩ := hy
  exact hcone τ hyr

end Axial

end QS
