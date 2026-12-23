module

public import QS.Defs.Frenet
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Frenet data of a similar curve (`statements/RankOneCircle.md`).

For `0 < λ` and `σ = ±1` put `η l = λ⁻¹ • σ • γ (λ l)`. Then `η' = σ γ'(λ ·)`, the curvature
is `λ k(λ ·)`, the principal normal is `σ N(λ ·)`, the binormal `T × N` is unchanged and the
torsion is `σ λ τ(λ ·)`. Every identity here holds without differentiability, through the
unconditional `deriv_comp_mul_left` and `deriv_fun_const_smul_field`. Constant Frenet data,
closed curves and images transfer. -/

public section

namespace QS.OneCircle

variable {lam σ : ℝ} {γ : ℝ → E3}

/-- A sign squares to one. -/
theorem sign_mul_self (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem abs_sign (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem sign_ne_zero (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem deriv_scaled (lam σ : ℝ) (f : ℝ → E3) (l : ℝ) :
    deriv (fun l => lam⁻¹ • (σ • f (lam * l))) l = (lam⁻¹ * σ * lam) • deriv f (lam * l) := by
  rw [deriv_fun_const_smul_field, deriv_fun_const_smul_field]
  have h := deriv_comp_mul_left lam f l
  rw [h, smul_smul, smul_smul]

/-- The tangent of the similar curve. -/
theorem deriv_similar (hlam : lam ≠ 0) (σ : ℝ) (γ : ℝ → E3) :
    deriv (fun l => lam⁻¹ • (σ • γ (lam * l))) = fun l => σ • deriv γ (lam * l) := by
  funext l
  rw [deriv_scaled]
  congr 1
  field_simp

theorem deriv_deriv_similar (hlam : lam ≠ 0) (σ : ℝ) (γ : ℝ → E3) (l : ℝ) :
    deriv (deriv (fun l => lam⁻¹ • (σ • γ (lam * l)))) l =
      (σ * lam) • deriv (deriv γ) (lam * l) := by
  rw [deriv_similar hlam, deriv_fun_const_smul_field]
  have h := deriv_comp_mul_left lam (deriv γ) l
  rw [h, smul_smul]

theorem curvature_similar (hlam : 0 < lam) (hσ : σ = 1 ∨ σ = -1) (γ : ℝ → E3) (l : ℝ) :
    Frenet.curvature (fun l => lam⁻¹ • (σ • γ (lam * l))) l =
      lam * Frenet.curvature γ (lam * l) := by
  simp only [Frenet.curvature]
  rw [deriv_deriv_similar hlam.ne', norm_smul, Real.norm_eq_abs, abs_mul, abs_sign hσ,
    abs_of_pos hlam, one_mul]

theorem normal_similar (hlam : 0 < lam) (hσ : σ = 1 ∨ σ = -1) (γ : ℝ → E3) :
    Frenet.normal (fun l => lam⁻¹ • (σ • γ (lam * l))) =
      fun l => σ • Frenet.normal γ (lam * l) := by
  funext l
  simp only [Frenet.normal]
  rw [curvature_similar hlam hσ, deriv_deriv_similar hlam.ne', smul_smul, smul_smul]
  congr 1
  rcases eq_or_ne (Frenet.curvature γ (lam * l)) 0 with h | h
  · simp [h]
  · field_simp

theorem binormal_similar (hlam : 0 < lam) (hσ : σ = 1 ∨ σ = -1) (γ : ℝ → E3) (l : ℝ) :
    Frenet.binormal (fun l => lam⁻¹ • (σ • γ (lam * l))) l = Frenet.binormal γ (lam * l) := by
  simp only [Frenet.binormal]
  rw [deriv_similar hlam.ne', normal_similar hlam hσ]
  simp only
  rw [cross_smul_left', cross_smul_right', smul_smul, sign_mul_self hσ, one_smul]

theorem torsion_similar (hlam : 0 < lam) (hσ : σ = 1 ∨ σ = -1) (γ : ℝ → E3) (l : ℝ) :
    Frenet.torsion (fun l => lam⁻¹ • (σ • γ (lam * l))) l =
      σ * lam * Frenet.torsion γ (lam * l) := by
  simp only [Frenet.torsion]
  rw [binormal_similar hlam hσ, normal_similar hlam hσ, deriv_fun_const_smul_field]
  have h := deriv_comp_mul_left lam (Frenet.normal γ) l
  rw [h, smul_smul, real_inner_smul_left]

/-- **Constant Frenet data under a similarity.** Period `P/λ`, curvature `λκ`, torsion `σλτ`. -/
theorem hasConstantFrenetData_similar (hlam : 0 < lam) (hσ : σ = 1 ∨ σ = -1) {P κ τ : ℝ}
    (h : HasConstantFrenetData γ P κ τ) :
    HasConstantFrenetData (fun l => lam⁻¹ • (σ • γ (lam * l))) (P / lam) (lam * κ)
      (σ * lam * τ) where
  period_pos := div_pos h.period_pos hlam
  periodic l := by
    show lam⁻¹ • (σ • γ (lam * (l + P / lam))) = lam⁻¹ • (σ • γ (lam * l))
    have : lam * (l + P / lam) = lam * l + P := by field_simp
    rw [this, h.periodic]
  regularity :=
    ((h.regularity.comp (contDiff_const.mul contDiff_id)).const_smul σ).const_smul lam⁻¹
  unit_speed l := by
    rw [deriv_similar hlam.ne', norm_smul, Real.norm_eq_abs, abs_sign hσ, one_mul, h.unit_speed]
  curvature_pos := mul_pos hlam h.curvature_pos
  curvature_eq l := by rw [curvature_similar hlam hσ, h.curvature_eq]
  torsion_eq l := by rw [torsion_similar hlam hσ, h.torsion_eq]

/-- **Closed curves under a similarity.** -/
theorem isClosedCurve_similar (hlam : 0 < lam) (hσ : σ = 1 ∨ σ = -1) {L : ℝ}
    (h : IsClosedCurve γ L) :
    IsClosedCurve (fun l => lam⁻¹ • (σ • γ (lam * l))) (L / lam) where
  period_pos := div_pos h.period_pos hlam
  periodic l := by
    show lam⁻¹ • (σ • γ (lam * (l + L / lam))) = lam⁻¹ • (σ • γ (lam * l))
    have : lam * (l + L / lam) = lam * l + L := by field_simp
    rw [this, h.periodic]
  contDiff := ((h.contDiff.comp (contDiff_const.mul contDiff_id)).const_smul σ).const_smul lam⁻¹
  injOn s hs t ht hst := by
    have hmem : ∀ u ∈ Set.Ico 0 (L / lam), lam * u ∈ Set.Ico 0 L := fun u hu =>
      ⟨mul_nonneg hlam.le hu.1, by
        have := hu.2
        rw [lt_div_iff₀ hlam] at this
        linarith⟩
    have h1 : σ • γ (lam * s) = σ • γ (lam * t) :=
      smul_right_injective E3 (inv_ne_zero hlam.ne') hst
    have h2 : γ (lam * s) = γ (lam * t) := smul_right_injective E3 (sign_ne_zero hσ) h1
    exact mul_left_cancel₀ hlam.ne' (h.injOn (hmem s hs) (hmem t ht) h2)
  deriv_ne_zero l := by
    rw [deriv_similar hlam.ne']
    exact smul_ne_zero (sign_ne_zero hσ) (h.deriv_ne_zero _)

theorem range_similar (hlam : lam ≠ 0) (σ : ℝ) (γ : ℝ → E3) :
    Set.range (fun l => lam⁻¹ • (σ • γ (lam * l))) =
      (fun u => lam⁻¹ • (σ • u)) '' Set.range γ := by
  ext y
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨γ (lam * l), ⟨lam * l, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t / lam, ?_⟩
    show lam⁻¹ • (σ • γ (lam * (t / lam))) = lam⁻¹ • (σ • γ t)
    rw [mul_div_cancel₀ t hlam]

end QS.OneCircle
