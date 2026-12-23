module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first variation of a weighted length in the parameter plane.

For functions `Ω, φ₁, φ₂` of `(t, ϑ)` the weighted speed `Ω |∂_ϑ φ|` has
`∂_t (Ω |∂_ϑ φ|) = ∂_ϑ Q + (∂_tΩ - β̃ ∂_ϑΩ)|∂_ϑ φ| - Ω (⟨∂_t φ, ∂²_ϑ φ⟩ - β̃ ⟨∂_ϑ φ, ∂²_ϑ φ⟩)/|∂_ϑ φ|`
with `Q = Ω ⟨∂_t φ, ∂_ϑ φ⟩/|∂_ϑ φ|` and `β̃ = ⟨∂_t φ, ∂_ϑ φ⟩/|∂_ϑ φ|²`, by the symmetry of the
mixed partials. -/

public section

namespace QS.JoinShear

open scoped Topology ContDiff

/-- Partial derivatives of a `C²` function of `(t, ϑ)` and the symmetry of the mixed one. -/
theorem mixed_partials {φ : ℝ × ℝ → ℝ} {t₀ ϑ₀ : ℝ} (hφ : ContDiffAt ℝ 2 φ (t₀, ϑ₀)) :
    HasDerivAt (fun t => fderiv ℝ φ (t, ϑ₀) (0, 1))
        (fderiv ℝ (fderiv ℝ φ) (t₀, ϑ₀) (1, 0) (0, 1)) t₀ ∧
      HasDerivAt (fun ϑ => fderiv ℝ φ (t₀, ϑ) (1, 0))
        (fderiv ℝ (fderiv ℝ φ) (t₀, ϑ₀) (1, 0) (0, 1)) ϑ₀ ∧
      HasDerivAt (fun ϑ => fderiv ℝ φ (t₀, ϑ) (0, 1))
        (fderiv ℝ (fderiv ℝ φ) (t₀, ϑ₀) (0, 1) (0, 1)) ϑ₀ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) (t₀, ϑ₀) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hφ.isSymmSndFDerivAt (by simp)
  have ht : HasDerivAt (fun t : ℝ => (t, ϑ₀)) ((1 : ℝ), (0 : ℝ)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ ϑ₀)
  have hθ : HasDerivAt (fun ϑ : ℝ => (t₀, ϑ)) ((0 : ℝ), (1 : ℝ)) ϑ₀ :=
    (hasDerivAt_const ϑ₀ t₀).prodMk (hasDerivAt_id ϑ₀)
  have hc1 : HasDerivAt (fun t => fderiv ℝ φ (t, ϑ₀)) (fderiv ℝ (fderiv ℝ φ) (t₀, ϑ₀) (1, 0)) t₀ :=
    hD.hasFDerivAt.comp_hasDerivAt t₀ ht
  have hc2 : HasDerivAt (fun ϑ => fderiv ℝ φ (t₀, ϑ)) (fderiv ℝ (fderiv ℝ φ) (t₀, ϑ₀) (0, 1)) ϑ₀ :=
    hD.hasFDerivAt.comp_hasDerivAt ϑ₀ hθ
  refine ⟨by simpa using hc1.clm_apply (hasDerivAt_const t₀ ((0 : ℝ), (1 : ℝ))), ?_,
    by simpa using hc2.clm_apply (hasDerivAt_const ϑ₀ ((0 : ℝ), (1 : ℝ)))⟩
  rw [hsymm]
  simpa using hc2.clm_apply (hasDerivAt_const ϑ₀ ((1 : ℝ), (0 : ℝ)))

/-- **First variation in the parameter plane**: the `t`-derivative of `Ω |∂_ϑ φ|` and the
`ϑ`-derivative of `Q = Ω ⟨∂_t φ, ∂_ϑ φ⟩/|∂_ϑ φ|` at `(t₀, ϑ₀)`. -/
theorem fv_plane {Ω φ₁ φ₂ : ℝ × ℝ → ℝ} {t₀ ϑ₀ : ℝ} (hΩ : DifferentiableAt ℝ Ω (t₀, ϑ₀))
    (h₁ : ContDiffAt ℝ 2 φ₁ (t₀, ϑ₀)) (h₂ : ContDiffAt ℝ 2 φ₂ (t₀, ϑ₀))
    (hS : 0 < fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2) :
    HasDerivAt (fun t => Ω (t, ϑ₀) *
        Real.sqrt (fderiv ℝ φ₁ (t, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t, ϑ₀) (0, 1) ^ 2))
      (fderiv ℝ Ω (t₀, ϑ₀) (1, 0) *
          Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2) +
        Ω (t₀, ϑ₀) * (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₁) (t₀, ϑ₀) (1, 0) (0, 1) +
          fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₂) (t₀, ϑ₀) (1, 0) (0, 1)) /
          Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2)) t₀ ∧
    HasDerivAt (fun ϑ => Ω (t₀, ϑ) *
        (fderiv ℝ φ₁ (t₀, ϑ) (1, 0) * fderiv ℝ φ₁ (t₀, ϑ) (0, 1) +
          fderiv ℝ φ₂ (t₀, ϑ) (1, 0) * fderiv ℝ φ₂ (t₀, ϑ) (0, 1)) /
        Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ) (0, 1) ^ 2))
      (fderiv ℝ Ω (t₀, ϑ₀) (0, 1) *
          (fderiv ℝ φ₁ (t₀, ϑ₀) (1, 0) * fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) +
            fderiv ℝ φ₂ (t₀, ϑ₀) (1, 0) * fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1)) /
          Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2) +
        Ω (t₀, ϑ₀) *
          ((fderiv ℝ (fderiv ℝ φ₁) (t₀, ϑ₀) (1, 0) (0, 1) * fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) +
              fderiv ℝ φ₁ (t₀, ϑ₀) (1, 0) * fderiv ℝ (fderiv ℝ φ₁) (t₀, ϑ₀) (0, 1) (0, 1) +
              fderiv ℝ (fderiv ℝ φ₂) (t₀, ϑ₀) (1, 0) (0, 1) * fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) +
              fderiv ℝ φ₂ (t₀, ϑ₀) (1, 0) * fderiv ℝ (fderiv ℝ φ₂) (t₀, ϑ₀) (0, 1) (0, 1)) /
            Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2) -
          (fderiv ℝ φ₁ (t₀, ϑ₀) (1, 0) * fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) +
              fderiv ℝ φ₂ (t₀, ϑ₀) (1, 0) * fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1)) *
            (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₁) (t₀, ϑ₀) (0, 1) (0, 1) +
              fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₂) (t₀, ϑ₀) (0, 1) (0, 1)) /
            Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2) ^ 3))
      ϑ₀ := by
  obtain ⟨a1, b1, c1⟩ := mixed_partials h₁
  obtain ⟨a2, b2, c2⟩ := mixed_partials h₂
  have ht : HasDerivAt (fun t : ℝ => (t, ϑ₀)) ((1 : ℝ), (0 : ℝ)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ ϑ₀)
  have hθ : HasDerivAt (fun ϑ : ℝ => (t₀, ϑ)) ((0 : ℝ), (1 : ℝ)) ϑ₀ :=
    (hasDerivAt_const ϑ₀ t₀).prodMk (hasDerivAt_id ϑ₀)
  have hΩt : HasDerivAt (fun t => Ω (t, ϑ₀)) (fderiv ℝ Ω (t₀, ϑ₀) (1, 0)) t₀ :=
    hΩ.hasFDerivAt.comp_hasDerivAt t₀ ht
  have hΩθ : HasDerivAt (fun ϑ => Ω (t₀, ϑ)) (fderiv ℝ Ω (t₀, ϑ₀) (0, 1)) ϑ₀ :=
    hΩ.hasFDerivAt.comp_hasDerivAt ϑ₀ hθ
  set S0 := Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2) with hS0
  have hS0p : 0 < S0 := Real.sqrt_pos.2 hS
  have hsq : S0 ^ 2 = fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) ^ 2 + fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) ^ 2 :=
    Real.sq_sqrt hS.le
  have hSt : HasDerivAt (fun t => Real.sqrt (fderiv ℝ φ₁ (t, ϑ₀) (0, 1) ^ 2 +
      fderiv ℝ φ₂ (t, ϑ₀) (0, 1) ^ 2))
      ((2 * fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₁) (t₀, ϑ₀) (1, 0) (0, 1) +
        2 * fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₂) (t₀, ϑ₀) (1, 0) (0, 1)) /
        (2 * S0)) t₀ := by
    have h := ((a1.pow 2).add (a2.pow 2)).sqrt hS.ne'
    simp only [Pi.pow_apply, Pi.add_apply] at h
    convert h using 1
    norm_num
    rw [hS0]
  have hSθ : HasDerivAt (fun ϑ => Real.sqrt (fderiv ℝ φ₁ (t₀, ϑ) (0, 1) ^ 2 +
      fderiv ℝ φ₂ (t₀, ϑ) (0, 1) ^ 2))
      ((2 * fderiv ℝ φ₁ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₁) (t₀, ϑ₀) (0, 1) (0, 1) +
        2 * fderiv ℝ φ₂ (t₀, ϑ₀) (0, 1) * fderiv ℝ (fderiv ℝ φ₂) (t₀, ϑ₀) (0, 1) (0, 1)) /
        (2 * S0)) ϑ₀ := by
    have h := ((c1.pow 2).add (c2.pow 2)).sqrt hS.ne'
    simp only [Pi.pow_apply, Pi.add_apply] at h
    convert h using 1
    norm_num
    rw [hS0]
  constructor
  · have hF : HasDerivAt (fun t => Ω (t, ϑ₀) * Real.sqrt (fderiv ℝ φ₁ (t, ϑ₀) (0, 1) ^ 2 +
        fderiv ℝ φ₂ (t, ϑ₀) (0, 1) ^ 2)) _ t₀ := hΩt.mul hSt
    convert hF using 1
    field_simp
    ring
  · have hN : HasDerivAt (fun ϑ => fderiv ℝ φ₁ (t₀, ϑ) (1, 0) * fderiv ℝ φ₁ (t₀, ϑ) (0, 1) +
        fderiv ℝ φ₂ (t₀, ϑ) (1, 0) * fderiv ℝ φ₂ (t₀, ϑ) (0, 1)) _ ϑ₀ := (b1.mul c1).add (b2.mul c2)
    have hΩN : HasDerivAt (fun ϑ => Ω (t₀, ϑ) * (fderiv ℝ φ₁ (t₀, ϑ) (1, 0) *
        fderiv ℝ φ₁ (t₀, ϑ) (0, 1) + fderiv ℝ φ₂ (t₀, ϑ) (1, 0) * fderiv ℝ φ₂ (t₀, ϑ) (0, 1))) _ ϑ₀ :=
      hΩθ.mul hN
    have hQ := hΩN.div hSθ hS0p.ne'
    convert hQ using 1
    field_simp
    ring

end QS.JoinShear
