module

public import QS.Defs.Space
public import QS.Defs.RotationMatch
public import Mathlib.Analysis.Calculus.Gradient.Basic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-! Pointwise rotation geometry and tangent vectors of a leaf, for `IsodynamicJoinGeometry`.

* Vector identities about `R = e × (y - o)` for a unit `e`: `r⊥ = r - ⟨r,e⟩e`, `|R|² = |r⊥|²`,
  `⟨b × R, e⟩ = ⟨b, r⊥⟩`, `⟨b × R, r⊥⟩ = -|R|²⟨b,e⟩`, the orthogonal frame `(r⊥, R, e)`, and the
  decomposition of a vector orthogonal to `B × R` in `B, R`.
* `exists_fderiv_eq`: on a level `s = t` parametrized by an immersion `X` of `ℝ²`, every vector
  orthogonal to `∇s` is a tangent vector `DX(u) v` (dimension count).
* `fderiv_eq_zero_of_extr`: a function whose composition with `X` has a local extremum at `u`
  has zero derivative on `∇s^⊥` at `X u` (Lagrange). With `eq_smul_of_perp`, its gradient is a
  multiple of `∇s`. -/

public section

namespace QS.IsodynamicJoin

open Module

/-! ### Vector algebra for a unit axis -/

theorem norm_sq_one {e : E3} (he : ‖e‖ = 1) : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
  rw [← norm_sq_eq_sum3, he, one_pow]

/-- `⟨e × r, e × v⟩ = ⟨r, v⟩ - ⟨r, e⟩⟨v, e⟩`. -/
theorem inner_cross_cross_unit {e : E3} (he : ‖e‖ = 1) (r v : E3) :
    inner ℝ (cross e r) (cross e v) = inner ℝ r v - inner ℝ r e * inner ℝ v e := by
  have he' := norm_sq_one he
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  linear_combination (r 0 * v 0 + r 1 * v 1 + r 2 * v 2) * he'

/-- `|e × r|² = |r|² - ⟨r, e⟩²`. -/
theorem norm_cross_unit_sq {e : E3} (he : ‖e‖ = 1) (r : E3) :
    ‖cross e r‖ ^ 2 = ‖r‖ ^ 2 - inner ℝ r e ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross_cross_unit he, real_inner_self_eq_norm_sq]; ring

/-- `⟨b × (e × r), e⟩ = ⟨b, r⟩ - ⟨r, e⟩⟨b, e⟩`. -/
theorem inner_cross_rot_axis {e : E3} (he : ‖e‖ = 1) (b r : E3) :
    inner ℝ (cross b (cross e r)) e = inner ℝ b r - inner ℝ r e * inner ℝ b e := by
  have he' := norm_sq_one he
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  linear_combination (b 0 * r 0 + b 1 * r 1 + b 2 * r 2) * he'

/-- `⟨b × (e × r), r - ⟨r,e⟩e⟩ = -(|r|² - ⟨r,e⟩²)⟨b, e⟩`. -/
theorem inner_cross_rot_perp {e : E3} (he : ‖e‖ = 1) (b r : E3) :
    inner ℝ (cross b (cross e r)) (r - inner ℝ r e • e) =
      -((‖r‖ ^ 2 - inner ℝ r e ^ 2) * inner ℝ b e) := by
  have he' := norm_sq_one he
  simp only [inner_sub_right, inner_smul_right, inner_eq_sum3, norm_sq_eq_sum3, cross_apply_zero,
    cross_apply_one, cross_apply_two]
  linear_combination
    (-((b 0 * r 0 + b 1 * r 1 + b 2 * r 2) * (r 0 * e 0 + r 1 * e 1 + r 2 * e 2))) * he'

/-- The orthogonal frame `(r⊥, e × r, e)`, as a polynomial identity valid for any `e`. -/
theorem frame_identity (e r G : E3) :
    ‖e‖ ^ 2 * ‖cross e r‖ ^ 2 * ‖G‖ ^ 2 =
      ‖cross e r‖ ^ 2 * inner ℝ G e ^ 2 + ‖e‖ ^ 2 * inner ℝ G (cross e r) ^ 2 +
        inner ℝ G (‖e‖ ^ 2 • r - inner ℝ r e • e) ^ 2 := by
  simp only [inner_sub_right, inner_smul_right, inner_eq_sum3, norm_sq_eq_sum3, cross_apply_zero,
    cross_apply_one, cross_apply_two]
  ring

/-- For unit `e` and `G ⊥ e × r`: `|R|² |G|² = ⟨G, r⊥⟩² + |R|² ⟨G, e⟩²`. -/
theorem frame_identity_unit {e : E3} (he : ‖e‖ = 1) (r G : E3) (hG : inner ℝ G (cross e r) = 0) :
    ‖cross e r‖ ^ 2 * ‖G‖ ^ 2 =
      inner ℝ G (r - inner ℝ r e • e) ^ 2 + ‖cross e r‖ ^ 2 * inner ℝ G e ^ 2 := by
  have h := frame_identity e r G
  rw [he, hG] at h
  simp only [one_pow, one_mul, one_smul] at h
  linear_combination h

/-- A vector orthogonal to `N = B × R` lies in the span of `B` and `R`. -/
theorem span_identity (B R ξ : E3) :
    ‖cross B R‖ ^ 2 • ξ = inner ℝ (cross ξ R) (cross B R) • B +
      inner ℝ (cross B ξ) (cross B R) • R + inner ℝ ξ (cross B R) • cross B R := by
  apply E3.ext3 <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum3, norm_sq_eq_sum3,
      cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring

/-- A vector whose inner product vanishes on `n^⊥` is a multiple of `n`. -/
theorem eq_smul_of_perp {n v : E3} (hn : n ≠ 0)
    (h : ∀ ξ : E3, inner ℝ n ξ = 0 → inner ℝ v ξ = 0) :
    v = (inner ℝ v n / ‖n‖ ^ 2) • n := by
  set c := inner ℝ v n / ‖n‖ ^ 2 with hc
  have hn2 : ‖n‖ ^ 2 ≠ 0 := by positivity
  have hξ : inner ℝ n (v - c • n) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm, hc]
    field_simp; ring
  have h1 := h _ hξ
  have h2 : inner ℝ (v - c • n) (v - c • n) = 0 := by
    rw [inner_sub_left, inner_smul_left, h1, hξ]; simp
  have h3 : v - c • n = 0 := by
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h2
  exact sub_eq_zero.1 h3

/-! ### Tangent vectors of a parametrized level -/

/-- On a level of `s` parametrized by an immersion of `ℝ²`, every vector orthogonal to `∇s` is
a tangent vector of the parametrization. -/
theorem exists_fderiv_eq {X : ℝ × ℝ → E3} {s : E3 → ℝ} {t : ℝ} {u : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X u) (hinj : Function.Injective (fderiv ℝ X u))
    (hs : DifferentiableAt ℝ s (X u)) (hconst : ∀ u', s (X u') = t)
    (hg : gradient s (X u) ≠ 0) {ξ : E3} (hξ : inner ℝ (gradient s (X u)) ξ = 0) :
    ∃ v, fderiv ℝ X u v = ξ := by
  set L : ℝ × ℝ →L[ℝ] E3 := fderiv ℝ X u with hL
  set g := gradient s (X u) with hgdef
  have hcomp : fderiv ℝ (s ∘ X) u = 0 := by
    have : s ∘ X = fun _ => t := funext hconst
    rw [this]; exact fderiv_const_apply t
  have hchain : fderiv ℝ (s ∘ X) u = (fderiv ℝ s (X u)).comp L := fderiv_comp u hs hX
  have hle : LinearMap.range (L : ℝ × ℝ →ₗ[ℝ] E3) ≤ (ℝ ∙ g)ᗮ := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h1 : fderiv ℝ s (X u) (L v) = 0 := by
      have := congrArg (fun F => F v) (hchain.symm.trans hcomp)
      simpa using this
    rw [fderiv_eq_inner_gradient] at h1
    exact h1
  have hdim1 : finrank ℝ (LinearMap.range (L : ℝ × ℝ →ₗ[ℝ] E3)) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hdim2 : finrank ℝ (ℝ ∙ g)ᗮ = 2 := by
    have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ g)
    rw [finrank_span_singleton hg, finrank_euclideanSpace_fin] at h3
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hdim1.trans hdim2.symm)
  have hmem : ξ ∈ (ℝ ∙ g)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hξ
  rw [← heq] at hmem
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv⟩

/-- Lagrange: at a local extremum of `f ∘ X`, the derivative of `f` vanishes on `∇s^⊥`. -/
theorem fderiv_eq_zero_of_extr {X : ℝ × ℝ → E3} {s f : E3 → ℝ} {t : ℝ} {u : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X u) (hinj : Function.Injective (fderiv ℝ X u))
    (hs : DifferentiableAt ℝ s (X u)) (hconst : ∀ u', s (X u') = t)
    (hg : gradient s (X u) ≠ 0) (hf : DifferentiableAt ℝ f (X u)) (hext : IsLocalExtr (f ∘ X) u)
    {ξ : E3} (hξ : inner ℝ (gradient s (X u)) ξ = 0) : fderiv ℝ f (X u) ξ = 0 := by
  obtain ⟨v, rfl⟩ := exists_fderiv_eq hX hinj hs hconst hg hξ
  have h0 := hext.fderiv_eq_zero
  rw [fderiv_comp u hf hX] at h0
  have := congrArg (fun F => F v) h0
  simpa using this

end QS.IsodynamicJoin
