module

public import QS.Defs.AxialData
public import QS.Defs.RegularBand
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Change of field units in an angular filling (`statements/ZeroHessianCircle.md`).

For `c > 0` the field `c • B` with pressure `c² p` is again an angular filling on the same solid,
axis, label and interval (`isAngularFilling_smul`): both sides of force balance scale by `c²`,
both Boozer rows and the waveform by `c`, and the axial trajectory is reparametrized by
`t ↦ γ (c t)`. Conversely every representation, joint chart and family of `c • B` comes from one
of `B` (`isPrimitiveRepresentation_of_smul`, `isJointFamily_of_smul`, `hasFamilyPhase_of_smul`).
The unit tangent, its curvature vector and `λ = J·B/F` do not change (`fieldTangent_smul`,
`fieldCurvature_smul`, `parallelCurrentCoeff_smul`). -/

public section

namespace QS.ZeroCircle

open scoped ContDiff

variable {c : ℝ}

/-! ### Calculus of a constant multiple -/

theorem fderiv_smul_apply (c : ℝ) (F : E3 → E3) (x w : E3) :
    fderiv ℝ (c • F) x w = c • fderiv ℝ F x w := by
  rw [fderiv_const_smul_field]; rfl

theorem partialDeriv_smul (c : ℝ) (F : E3 → E3) (x : E3) (j i : Fin 3) :
    partialDeriv (c • F) x j i = c * partialDeriv F x j i := by
  rw [partialDeriv, partialDeriv, fderiv_smul_apply, PiLp.smul_apply, smul_eq_mul]

theorem curl_smul (c : ℝ) (F : E3 → E3) (x : E3) : curl (c • F) x = c • curl F x := by
  refine E3.ext3 ?_ ?_ ?_ <;>
    simp only [curl_apply_zero, curl_apply_one, curl_apply_two, PiLp.smul_apply, smul_eq_mul,
      partialDeriv_smul] <;> ring

theorem divergence_smul_const (c : ℝ) (F : E3 → E3) (x : E3) :
    divergence (c • F) x = c * divergence F x := by
  simp only [divergence, partialDeriv_smul, ← Finset.mul_sum]

theorem fderiv_affine (c C : ℝ) (f : E3 → ℝ) (x : E3) :
    fderiv ℝ (fun y => c * f y + C) x = c • fderiv ℝ f x := by
  rw [fderiv_add_const]
  exact congrFun (fderiv_const_smul_field (f := f) c) x

theorem gradient_affine (c C : ℝ) (f : E3 → ℝ) (x : E3) :
    gradient (fun y => c * f y + C) x = c • gradient f x := by
  simp only [gradient]
  rw [fderiv_affine]
  simp

theorem gradient_const_mul (c : ℝ) (f : E3 → ℝ) (x : E3) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  simpa using gradient_affine c 0 f x

/-! ### Strength, unit tangent and parallel current -/

theorem strengthSq_smul (c : ℝ) (B : E3 → E3) (x : E3) :
    strengthSq (c • B) x = c ^ 2 * strengthSq B x := by
  simp only [strengthSq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem strengthSq_smul_fun (c : ℝ) (B : E3 → E3) :
    strengthSq (c • B) = fun x => c ^ 2 * strengthSq B x :=
  funext fun x => strengthSq_smul c B x

theorem fderiv_strengthSq_smul (c : ℝ) (B : E3 → E3) (x w : E3) :
    fderiv ℝ (strengthSq (c • B)) x w = c ^ 2 * fderiv ℝ (strengthSq B) x w := by
  have h := fderiv_affine (c ^ 2) 0 (strengthSq B) x
  simp only [add_zero] at h
  rw [strengthSq_smul_fun, h]; rfl

theorem fieldTangent_smul (hc : 0 < c) (B : E3 → E3) : fieldTangent (c • B) = fieldTangent B := by
  funext x
  simp only [fieldTangent, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
    mul_inv]
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem fieldCurvature_smul (hc : 0 < c) (B : E3 → E3) :
    fieldCurvature (c • B) = fieldCurvature B := by
  funext x
  simp only [fieldCurvature, fieldTangent_smul hc]

/-! ### The filling -/

theorem isEquilibrium_smul {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (hc : c ≠ 0)
    (h : IsEquilibrium U B p) : IsEquilibrium U (c • B) (fun x => c ^ 2 * p x) where
  isOpen := h.isOpen
  field_smooth := h.field_smooth.const_smul c
  pressure_smooth := contDiffOn_const.mul h.pressure_smooth
  nonzero x hx := smul_ne_zero hc (h.nonzero x hx)
  solenoidal x hx := by rw [divergence_smul_const, h.solenoidal x hx, mul_zero]
  balance x hx := by
    rw [curl_smul, Pi.smul_apply, cross_smul_left, cross_smul_right, h.balance x hx, smul_smul,
      ← sq, gradient_const_mul]

theorem isRegularLabel_smul {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} (c : ℝ)
    (h : IsRegularLabel V B p s I) : IsRegularLabel V (c • B) (fun x => c ^ 2 * p x) s I where
  isOpen := h.isOpen
  interval_open := h.interval_open
  interval_connected := h.interval_connected
  interval_nonempty := h.interval_nonempty
  image_eq := h.image_eq
  smooth := h.smooth
  regular := h.regular
  tangent x hx := by rw [Pi.smul_apply, real_inner_smul_left, h.tangent x hx, mul_zero]
  compact := h.compact
  connected := h.connected
  pressure t ht x hx y hy := by
    show c ^ 2 * p x = c ^ 2 * p y
    rw [h.pressure t ht x hx y hy]

theorem isClosedCurve_comp_mul (hc : 0 < c) {γ : ℝ → E3} {L : ℝ} (h : IsClosedCurve γ L) :
    IsClosedCurve (fun t => γ (c * t)) (L / c) where
  period_pos := div_pos h.period_pos hc
  periodic t := by
    show γ (c * (t + L / c)) = γ (c * t)
    have : c * (t + L / c) = c * t + L := by field_simp
    rw [this, h.periodic]
  contDiff := h.contDiff.comp (contDiff_const.mul contDiff_id)
  injOn s hs t ht hst := by
    have hmem : ∀ u ∈ Set.Ico 0 (L / c), c * u ∈ Set.Ico 0 L := fun u hu =>
      ⟨mul_nonneg hc.le hu.1, by
        have := hu.2
        rw [lt_div_iff₀ hc] at this
        linarith⟩
    exact mul_left_cancel₀ hc.ne' (h.injOn (hmem s hs) (hmem t ht) hst)
  deriv_ne_zero t := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero hc.ne' (h.deriv_ne_zero _)

theorem range_comp_mul (hc : c ≠ 0) (γ : ℝ → E3) :
    Set.range (fun t => γ (c * t)) = Set.range γ := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨c * t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / c, ?_⟩
    show γ (c * (t / c)) = γ t
    rw [mul_div_cancel₀ t hc]

theorem deriv_comp_mul_eq {γ : ℝ → E3} {B : E3 → E3} (hd : ∀ t, deriv γ t = B (γ t)) (c t : ℝ) :
    deriv (fun t => γ (c * t)) t = (c • B) (γ (c * t)) := by
  rw [deriv_comp_mul_left, hd]; rfl

theorem isMagneticAxis_smul {U Γ : Set E3} {B : E3 → E3} (hc : 0 < c) (h : IsMagneticAxis U Γ B) :
    IsMagneticAxis U Γ (c • B) := by
  obtain ⟨hΓ, γ, L, hγ, hr, hd⟩ := h
  exact ⟨hΓ, fun t => γ (c * t), L / c, isClosedCurve_comp_mul hc hγ,
    (range_comp_mul hc.ne' γ).trans hr, fun t => deriv_comp_mul_eq hd c t⟩

/-! ### Joint charts and primitive representations -/

theorem hasBoozerCoefficients_smul {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3} {v : ℝ × ℝ}
    {b d : ℝ} (c : ℝ) (h : HasBoozerCoefficients B s X v b d) :
    HasBoozerCoefficients (c • B) s X v (c * b) (c * d) := by
  intro u
  have h' := h u
  simp only at h' ⊢
  obtain ⟨h1, h2⟩ := h'
  rw [Pi.smul_apply, real_inner_smul_left, h1, cross_smul_left, real_inner_smul_right,
    mul_div_assoc, h2]
  exact ⟨rfl, rfl⟩

theorem isJointChart_smul {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3} (c : ℝ)
    (h : IsJointChart S B s X) : IsJointChart S (c • B) s X where
  contDiff := h.contDiff
  range_eq := h.range_eq
  fibers := h.fibers
  immersion := h.immersion
  coefficients := by
    obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := h.coefficients
    exact ⟨c * bθ, c * bφ, c * cθ, c * cφ, hasBoozerCoefficients_smul c h1,
      hasBoozerCoefficients_smul c h2⟩

theorem hasPrimitivePhase_smul {B : E3 → E3} {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ} (hc : 0 < c)
    (h : HasPrimitivePhase B X M N b) : HasPrimitivePhase (c • B) X M N (fun u => c * b u) := by
  obtain ⟨hcop, hper, ⟨u, v, huv⟩, hb⟩ := h
  refine ⟨hcop, fun w => ?_, ⟨u, v, fun h => huv (mul_left_cancel₀ hc.ne' h)⟩, fun w => ?_⟩
  · show c * b (w + 2 * Real.pi) = c * b w
    rw [hper w]
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hb w]

theorem isPrimitiveRepresentation_smul {S : Set E3} {B : E3 → E3} {s : E3 → ℝ}
    {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ} (hc : 0 < c)
    (h : IsPrimitiveRepresentation S B s X M N b) :
    IsPrimitiveRepresentation S (c • B) s X M N (fun u => c * b u) :=
  ⟨isJointChart_smul c h.1, hasPrimitivePhase_smul hc h.2⟩

theorem isPrimitiveRepresentation_of_smul {S : Set E3} {B : E3 → E3} {s : E3 → ℝ}
    {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ} (hc : 0 < c)
    (h : IsPrimitiveRepresentation S (c • B) s X M N b) :
    IsPrimitiveRepresentation S B s X M N (fun u => c⁻¹ * b u) := by
  have h' := isPrimitiveRepresentation_smul (inv_pos.2 hc) h
  rwa [inv_smul_smul₀ hc.ne'] at h'

theorem isJointFamily_smul {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} (c : ℝ) (h : IsJointFamily V B s D X) : IsJointFamily V (c • B) s D X :=
  ⟨h.smooth, fun t ht => isJointChart_smul c (h.chart t ht)⟩

theorem isJointFamily_of_smul {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} (hc : c ≠ 0) (h : IsJointFamily V (c • B) s D X) :
    IsJointFamily V B s D X := by
  have h' := isJointFamily_smul c⁻¹ h
  rwa [inv_smul_smul₀ hc] at h'

theorem hasFamilyPhase_smul {B : E3 → E3} {D : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    (hc : 0 < c) (h : HasFamilyPhase B D X M N) : HasFamilyPhase (c • B) D X M N := fun t ht =>
  let ⟨_, hb⟩ := h t ht
  ⟨_, hasPrimitivePhase_smul hc hb⟩

theorem hasFamilyPhase_of_smul {B : E3 → E3} {D : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    (hc : 0 < c) (h : HasFamilyPhase (c • B) D X M N) : HasFamilyPhase B D X M N := by
  have h' := hasFamilyPhase_smul (inv_pos.2 hc) h
  rwa [inv_smul_smul₀ hc.ne'] at h'

/-- **Change of field units in a filling.** -/
theorem isAngularFilling_smul {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hc : 0 < c) (h : IsAngularFilling U Γ B p s I) :
    IsAngularFilling U Γ (c • B) (fun x => c ^ 2 * p x) s I where
  solid := h.solid
  equilibrium := isEquilibrium_smul hc.ne' h.equilibrium
  axis := isMagneticAxis_smul hc h.axis
  label := isRegularLabel_smul c h.label
  enclosed := h.enclosed
  shrinking := h.shrinking
  angular t ht := by
    obtain ⟨X, M, N, b, hX⟩ := h.angular t ht
    exact ⟨X, M, N, _, isPrimitiveRepresentation_smul hc hX⟩

end QS.ZeroCircle
