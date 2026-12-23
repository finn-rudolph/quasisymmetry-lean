module

public import QS.Defs.CoreAction
public import QS.Defs.RankEstimates
public import QS.Proofs.ZeroCircleScale
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Change of field units in the core data of `CoreActionExtension` and the signature of
`PrimitiveRanks` (`statements/ZeroHessianCircle.md`).

For `c > 0` and a real `C`, the field `c • B` with pressure `c² p`, the same action and
generator, primitive `c Ψ + C`, profiles `c A`, `c a` and constants `(c² F₀, c A₀, c Ψ₀ + C)`
satisfy the core data of `CoreActionExtension` (`hasCoreData_smul`). The Hessian scales by
`c`, so rank and signature are unchanged (`hasPrimitiveSignature_smul`). Every representation
of `c • B` is one of `B`, so the universal orbit and orientation clauses of
`RegularAngularAction` hold with the identical action. `C` shifts the primitive. -/

public section

namespace QS.ZeroCircle

open scoped ContDiff

variable {c : ℝ}

theorem parallelCurrentCoeff_smul (hc : c ≠ 0) (B : E3 → E3) (x : E3) :
    parallelCurrentCoeff (c • B) x = parallelCurrentCoeff B x := by
  simp only [parallelCurrentCoeff, curl_smul, strengthSq_smul, Pi.smul_apply, real_inner_smul_left,
    real_inner_smul_right]
  rw [← mul_assoc, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

theorem angularPairing_smul (c : ℝ) (B K : E3 → E3) (x : E3) :
    angularPairing (c • B) K x = c * angularPairing B K x := by
  simp only [angularPairing, Pi.smul_apply, real_inner_smul_left]

theorem lieBracket_smul_right (c : ℝ) (K B : E3 → E3) (x : E3) :
    VectorField.lieBracket ℝ K (c • B) x = c • VectorField.lieBracket ℝ K B x := by
  simp only [VectorField.lieBracket, fderiv_smul_apply, Pi.smul_apply, map_smul, smul_sub]

theorem isActionPrimitive_smul {V : Set E3} {B K : E3 → E3} {Ψ : E3 → ℝ} (c C : ℝ)
    (h : IsActionPrimitive V B K Ψ) : IsActionPrimitive V (c • B) K (fun x => c * Ψ x + C) where
  smooth := (contDiffOn_const.mul h.smooth).add contDiffOn_const
  gradient_eq x hx := by
    rw [gradient_affine, h.gradient_eq x hx, Pi.smul_apply, cross_smul_left]

theorem hasRadialPrimitive_smul {V : Set E3} {s : E3 → ℝ} {I : Set ℝ} {Ψ : E3 → ℝ} {a : ℝ → ℝ}
    (c C : ℝ) (h : HasRadialPrimitive V s I Ψ a) :
    HasRadialPrimitive V s I (fun x => c * Ψ x + C) (fun t => c * a t) := by
  obtain ⟨ψ, hψ, hd, he⟩ := h
  exact ⟨fun t => c * ψ t + C, (contDiffOn_const.mul hψ).add contDiffOn_const,
    fun t ht => ((hd t ht).const_mul c).add_const C, fun x hx => by
      show c * Ψ x + C = c * ψ (s x) + C
      rw [he x hx]⟩

/-- The regular action data of `RegularAngularAction` for the rescaled field, with the identical
action. -/
theorem isRegularAngularAction_smul {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} (hc : 0 < c) (C : ℝ)
    (h : IsRegularAngularAction V B s I Φ K Ψ A a) :
    IsRegularAngularAction V (c • B) s I Φ K (fun x => c * Ψ x + C) (fun t => c * A t)
      (fun t => c * a t) where
  action := h.action
  orbit t ht X M N b hX := h.orbit t ht X M N _ (isPrimitiveRepresentation_of_smul hc hX)
  orientation D hD X hX M N hph :=
    h.orientation D hD X (isJointFamily_of_smul hc.ne' hX) M N (hasFamilyPhase_of_smul hc hph)
  label_invariant := h.label_invariant
  strength_invariant x hx v := by
    rw [strengthSq_smul, strengthSq_smul, h.strength_invariant x hx v]
  field_invariant x hx v := by
    simp only [Pi.smul_apply, map_smul, h.field_invariant x hx v]
  volume_invariant := h.volume_invariant
  tangent := h.tangent
  strength_deriv x hx := by rw [fderiv_strengthSq_smul, h.strength_deriv x hx, mul_zero]
  commute x hx := by rw [lieBracket_smul_right, h.commute x hx, smul_zero]
  solenoidal := h.solenoidal
  pairing_smooth := contDiffOn_const.mul h.pairing_smooth
  speed_smooth := contDiffOn_const.mul h.speed_smooth
  no_common_zero t ht := (h.no_common_zero t ht).imp (mul_ne_zero hc.ne') (mul_ne_zero hc.ne')
  primitive := isActionPrimitive_smul c C h.primitive
  radial := hasRadialPrimitive_smul c C h.radial
  pairing x hx := by rw [angularPairing_smul, h.pairing x hx]
  speed x hx := by rw [gradient_affine, h.speed x hx, smul_smul]
  decomposition x hx := by
    rw [strengthSq_smul, ← smul_smul, h.decomposition x hx]
    simp only [Pi.smul_apply, cross_smul_right, smul_add, smul_smul]
    congr 2 <;> ring

theorem isExtendedAngularAction_smul {U Γ : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} (hc : 0 < c) (C : ℝ)
    (h : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) :
    IsExtendedAngularAction U Γ (c • B) s I Φ K (fun x => c * Ψ x + C) (fun t => c * A t)
      (fun t => c * a t) :=
  ⟨isRegularAngularAction_smul hc C h.regular, h.action, isActionPrimitive_smul c C h.primitive⟩

theorem hasAxialStrength_smul {Γ : Set E3} {B : E3 → E3} {p : E3 → ℝ} {F₀ : ℝ} (hc : 0 < c)
    (h : HasAxialStrength Γ B p F₀) :
    HasAxialStrength Γ (c • B) (fun x => c ^ 2 * p x) (c ^ 2 * F₀) where
  positive := mul_pos (pow_pos hc 2) h.positive
  strength_eq x hx := by rw [strengthSq_smul, h.strength_eq x hx]
  pressure_eq := by
    obtain ⟨p₀, hp⟩ := h.pressure_eq
    exact ⟨c ^ 2 * p₀, fun x hx => by rw [hp x hx]⟩
  pressure_critical x hx := by
    have h1 := fderiv_affine (c ^ 2) 0 p x
    simp only [add_zero] at h1
    rw [h1, h.pressure_critical x hx, smul_zero]
  gradient_eq x hx := by
    rw [strengthSq_smul_fun, gradient_const_mul, fieldCurvature_smul hc, h.gradient_eq x hx,
      smul_smul]
    congr 1
    ring
  curved := by
    rw [fieldCurvature_smul hc]
    exact h.curved

/-- **Change of field units in the core data of `CoreActionExtension`.** -/
theorem hasCoreData_smul {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hc : 0 < c) (C : ℝ) (h : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    HasCoreData U Γ (c • B) (fun x => c ^ 2 * p x) s I Φ K (fun x => c * Ψ x + C)
      (fun t => c * A t) (fun t => c * a t) (c ^ 2 * F₀) (c * A₀) (c * Ψ₀ + C) where
  extended := isExtendedAngularAction_smul hc C h.extended
  strength_invariant x hx v := by
    rw [strengthSq_smul, strengthSq_smul, h.strength_invariant x hx v]
  field_invariant x hx v := by
    simp only [Pi.smul_apply, map_smul, h.field_invariant x hx v]
  volume_invariant := h.volume_invariant
  commute x hx := by rw [lieBracket_smul_right, h.commute x hx, smul_zero]
  solenoidal := h.solenoidal
  axial := hasAxialStrength_smul hc h.axial
  curvature_pos x hx := by
    rw [fieldCurvature_smul hc]
    exact h.curvature_pos x hx
  orbit := h.orbit
  pairing_pos := mul_pos hc h.pairing_pos
  pairing x hx := by rw [angularPairing_smul, h.pairing x hx]
  generator x hx := by
    have hF := h.axial.positive.ne'
    rw [h.generator x hx, Pi.smul_apply, smul_smul]
    congr 1
    field_simp
  value x hx := by rw [h.value x hx]
  critical x hx := by rw [fderiv_affine, h.critical x hx, smul_zero]

/-! ### The primitive signature -/

theorem primitiveHessian_affine (c C : ℝ) (Ψ : E3 → ℝ) (x : E3) :
    primitiveHessian (fun y => c * Ψ y + C) x = c • primitiveHessian Ψ x := by
  have h : gradient (fun y => c * Ψ y + C) = c • gradient Ψ :=
    funext fun y => gradient_affine c C Ψ y
  rw [primitiveHessian, primitiveHessian, h, fderiv_const_smul_field]
  rfl

theorem primitiveHessian_affine_apply (c C : ℝ) (Ψ : E3 → ℝ) (x v : E3) :
    primitiveHessian (fun y => c * Ψ y + C) x v = c • primitiveHessian Ψ x v := by
  rw [primitiveHessian_affine]; rfl

theorem primitiveRank_affine (hc : c ≠ 0) (C : ℝ) (Ψ : E3 → ℝ) (x : E3) :
    primitiveRank (fun y => c * Ψ y + C) x = primitiveRank Ψ x := by
  rw [primitiveRank, primitiveRank, primitiveHessian_affine, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.range_smul _ _ hc]

/-- **Rank and signature survive a positive change of units and a shift of the primitive.** -/
theorem hasPrimitiveSignature_smul {Γ : Set E3} {K : E3 → E3} {Ψ : E3 → ℝ} {d : ℕ} {σ : ℝ}
    (hc : 0 < c) (C : ℝ) (h : HasPrimitiveSignature Γ K Ψ d σ) :
    HasPrimitiveSignature Γ K (fun x => c * Ψ x + C) d σ where
  cases := h.cases
  sign := h.sign
  rank x hx := by rw [primitiveRank_affine hc.ne', h.rank x hx]
  symmetric x hx u v := by
    simp only [primitiveHessian_affine_apply, real_inner_smul_right,
      h.symmetric x hx u v]
  tangent x hx := by
    rw [primitiveHessian_affine_apply, h.tangent x hx, smul_zero]
  semidefinite x hx v := by
    rw [primitiveHessian_affine_apply, real_inner_smul_right,
      mul_left_comm]
    exact mul_nonneg hc.le (h.semidefinite x hx v)
  definite hd x hx v hv hv0 := by
    rw [primitiveHessian_affine_apply, real_inner_smul_right,
      mul_left_comm]
    exact mul_pos hc (h.definite hd x hx v hv hv0)

theorem primitiveHessian_const (C : ℝ) (x : E3) : primitiveHessian (fun _ => C) x = 0 := by
  have h : gradient (fun _ : E3 => C) = fun _ => 0 := by
    funext y
    simp [gradient]
  rw [primitiveHessian, h]
  exact fderiv_const_apply 0

/-- A constant primitive has rank zero, with either sign. -/
theorem hasPrimitiveSignature_const (Γ : Set E3) (K : E3 → E3) (C : ℝ) :
    HasPrimitiveSignature Γ K (fun _ => C) 0 1 where
  cases := Or.inl rfl
  sign := Or.inl rfl
  rank x _ := by simp [primitiveRank, primitiveHessian_const]
  symmetric x _ u v := by simp [primitiveHessian_const]
  tangent x _ := by simp [primitiveHessian_const]
  semidefinite x _ v := by simp [primitiveHessian_const]
  definite h := absurd h (by norm_num)

end QS.ZeroCircle
