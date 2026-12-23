module

public import QS.Proofs.FillingExampleFillings
public import QS.Proofs.RotationExampleOrbit
public import QS.Defs.ActionAverage
public import QS.Defs.AxialData
import QS.Proofs.AxialStrengthAxis
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The vertical rotation on the two fillings of `AngularRigidity` (`statements/AngularDefect.md`,
Witnesses; `statements/AxialStrength.md`, Witnesses).

* resonant field `e_φ/R`: `Ψ = 0`, `A = 1`, `a = 0` (`extended_resonant`);
* varying field: `Ψ = -s`, `A = 1`, `a = -1` (`extended_varying`);
* both fields equal `K = e_z × x` on the unit circle; there `F = 1`, `DB B = -x` and the
  curvature vector is `-x` (`axial_of_equivariant`), and the axial strength data at `F₀ = 1`
  hold (`hasAxialStrength_resonant`, `hasAxialStrength_varying`);
* `λ = J·B/F` takes two values on every leaf of the varying filling (`parallelCurrent_ne`).

Every clause is checked for the rotation itself, on exactly the prescribed domain (`U \ Γ` for
the regular part, `U` for the free action and the primitive); the existence theorem
`RegularAngularAction` is not used. -/

@[expose] public section

namespace QS.RotationExample

open Real FillingExample
open scoped ContDiff

noncomputable section

/-! ### Domains and general facts -/

theorem rot_mem_U {v : ℝ} {x : E3} (hx : x ∈ U) : rotatePoint 0 north v x ∈ U := by
  show s _ < 1 / 4
  rw [s_rot]; exact hx

theorem rot_mem_UΓ {v : ℝ} {x : E3} (hx : x ∈ U \ Γ) : rotatePoint 0 north v x ∈ U \ Γ :=
  ⟨rot_mem_U hx.1, fun h => hx.2 ((mem_Γ_rot_iff v x).1 h)⟩

theorem isEquilibrium_mono {W V : Set E3} {B : E3 → E3} {p : E3 → ℝ} (h : IsEquilibrium W B p)
    (hV : IsOpen V) (hVW : V ⊆ W) : IsEquilibrium V B p where
  isOpen := hV
  field_smooth := h.field_smooth.mono hVW
  pressure_smooth := h.pressure_smooth.mono hVW
  nonzero x hx := h.nonzero x (hVW hx)
  solenoidal x hx := h.solenoidal x (hVW hx)
  balance x hx := h.balance x (hVW hx)

theorem actionPrimitive_mono {W V : Set E3} {B K : E3 → E3} {Ψ : E3 → ℝ}
    (h : IsActionPrimitive W B K Ψ) (hVW : V ⊆ W) : IsActionPrimitive V B K Ψ where
  smooth := h.smooth.mono hVW
  gradient_eq x hx := h.gradient_eq x (hVW hx)

theorem fderiv_eq_zero_of_gradient {f : E3 → ℝ} {x : E3} (h : gradient f x = 0) :
    fderiv ℝ f x = 0 := by
  have e : fderiv ℝ f x = InnerProductSpace.toDual ℝ E3 (gradient f x) := by simp [gradient]
  rw [e, h, map_zero]

theorem gradient_ne_zero_of_fderiv {f : E3 → ℝ} {x : E3} (h : gradient f x ≠ 0) :
    fderiv ℝ f x ≠ 0 := fun h0 => h (by simp [gradient, h0])

/-- A primitive representation sees two different strengths on its leaf. -/
theorem exists_strengthSq_ne {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3}
    {M N : ℤ} {b : ℝ → ℝ} (h : IsPrimitiveRepresentation S B s X M N b) :
    ∃ x ∈ S, ∃ y ∈ S, strengthSq B x ≠ strengthSq B y := by
  obtain ⟨hX, hcop, -, ⟨u, v, huv⟩, hnorm⟩ := h
  -- angles at which the phase `M θ - N φ` takes a given value
  have hpre : ∀ c : ℝ, ∃ w : ℝ × ℝ, (M : ℝ) * w.1 - (N : ℝ) * w.2 = c := by
    intro c
    by_cases hM : (M : ℝ) = 0
    · have hN : (N : ℝ) ≠ 0 := by
        intro hN
        have := RegularAction.pair_ne_zero hcop
        exact this (by rw [hM, hN]; rfl)
      exact ⟨(0, -c / N), by field_simp; ring⟩
    · exact ⟨(c / M, 0), by field_simp; ring⟩
  obtain ⟨w₁, hw₁⟩ := hpre u
  obtain ⟨w₂, hw₂⟩ := hpre v
  have hmem : ∀ w, X w ∈ S := fun w => hX.range_eq ▸ Set.mem_range_self w
  refine ⟨X w₁, hmem w₁, X w₂, hmem w₂, fun h => huv ?_⟩
  simp only [strengthSq] at h
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  rw [hnorm, hnorm, hw₁, hw₂] at this
  exact this

/-! ### The resonant field -/

theorem cross_resonant_north (x : E3) : cross (resonant x) (cross north x) = 0 := by
  rw [cross_north_apply]
  apply ext3 <;> simp only [resonant, cross_apply0, cross_apply1, cross_apply2, fin3_apply0,
    fin3_apply1, fin3_apply2, PiLp.zero_apply] <;> ring

theorem pairing_resonant {x : E3} (hq : q x ≠ 0) : angularPairing resonant (cross north) x = 1 := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [angularPairing]
  rw [cross_north_apply, inner_eq3]
  simp only [resonant, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqd]; ring

theorem strengthSq_resonant {x : E3} (hq : q x ≠ 0) : strengthSq resonant x = (q x)⁻¹ := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [strengthSq]
  rw [norm_sq_eq3]
  simp only [resonant, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqd]; ring

theorem primitive_resonant : IsActionPrimitive U resonant (cross north) (fun _ => 0) where
  smooth := contDiffOn_const
  gradient_eq x _ := by rw [gradient_fun_const, cross_resonant_north]

theorem rep_resonant {t : ℝ} (ht : t ∈ I) :
    ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) resonant s X₀ M₀ N₀ b₀ ∧ (ε₀ = 1 ∨ ε₀ = -1) ∧
        HasAngularOrbit (rotatePoint 0 north) (cross north) X₀ M₀ N₀ ε₀ := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht]
  exact ⟨resChart √t, 1, 0, resStrength √t, 1,
    ⟨isJointChart_res h0 h1, hasPrimitivePhase_res h0 h1⟩, Or.inl rfl,
    hasAngularOrbit_chart h0.le (by linarith) (isReparam_res h0.le (by linarith))⟩

/-- The rotation with `Ψ = 0`, `A = 1`, `a = 0` on the punctured resonant solid. -/
theorem regular_resonant :
    IsRegularAngularAction (U \ Γ) resonant s I (rotatePoint 0 north) (cross north)
      (fun _ => 0) (fun _ => 1) (fun _ => 0) :=
  isRegularAngularAction_rot (p := fun _ => 0)
    ⟨isEquilibrium_mono (isEquilibrium_resonant 0) isOpen_UΓ Set.sdiff_subset,
      isRegularLabel_resonant 0⟩
    (fun _ _ hx => rot_mem_UΓ hx) (fun _ hx => q_ne_zero_of_mem_U hx.1)
    (fun x _ v => resonant_rot v x) (fun x _ v => s_rot v x) (fun _ ht => rep_resonant ht)
    contDiffOn_const contDiffOn_const (fun _ _ => Or.inl one_ne_zero)
    (actionPrimitive_mono primitive_resonant Set.sdiff_subset)
    ⟨fun _ => 0, contDiffOn_const, fun t _ => hasDerivAt_const t 0, fun _ _ => rfl⟩
    (fun _ hx => pairing_resonant (q_ne_zero_of_mem_U hx.1))
    (fun x _ => by rw [gradient_fun_const, zero_smul])
    (fun x hx => by
      have hq := q_ne_zero_of_mem_U hx.1
      rw [strengthSq_resonant hq, one_smul, zero_smul, add_zero, cross_north_apply]
      apply ext3 <;> simp [resonant] <;> ring)

/-- **The extended action of `AngularDefect` on the resonant filling.** -/
theorem extended_resonant :
    IsExtendedAngularAction U Γ resonant s I (rotatePoint 0 north) (cross north)
      (fun _ => 0) (fun _ => 1) (fun _ => 0) where
  regular := regular_resonant
  action := isFreeCircleAction_rot (fun _ _ hx => rot_mem_U hx) fun _ hx => q_ne_zero_of_mem_U hx
  primitive := primitive_resonant

/-! ### The varying field -/

theorem varying_rot (v : ℝ) (x : E3) :
    varying (rotatePoint 0 north v x) = rotateVector north v (varying x) := by
  rw [rotateVector_north]
  simp only [varying, q_rot, rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2]
  apply ext3 <;> simp <;> ring

theorem gradient_neg_s (x : E3) :
    gradient (-s) x = !₂[-(x 0 * K x), -(x 1 * K x), -(2 * q x * x 2)] :=
  gradient_of_lin3 (d3_neg (hasFDerivAt_s x))

theorem cross_varying_north {x : E3} (hq : q x ≠ 0) :
    cross (varying x) (cross north x) = gradient (-s) x := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [gradient_neg_s, cross_north_apply]
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
      varying, K] <;> field_simp <;> rw [hqd] <;> ring

theorem pairing_varying {x : E3} (hq : q x ≠ 0) : angularPairing varying (cross north) x = 1 := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [angularPairing]
  rw [cross_north_apply, inner_eq3]
  simp only [varying, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqd]; ring

theorem decomposition_varying {x : E3} (hq : q x ≠ 0) :
    strengthSq varying x • cross north x =
      (1 : ℝ) • varying x + (-1 : ℝ) • cross (gradient s x) (varying x) := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [strengthSq]
  rw [norm_sq_eq3, gradient_s, cross_north_apply]
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1, vec3_apply2,
      fin3_apply0, fin3_apply1, fin3_apply2, varying, K, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;>
    field_simp <;> rw [hqd] <;> ring

theorem primitive_varying : IsActionPrimitive U varying (cross north) (-s) where
  smooth := (contDiff_s _).neg.contDiffOn
  gradient_eq _ hx := (cross_varying_north (q_ne_zero_of_mem_U hx)).symm

theorem rep_varying {t : ℝ} (ht : t ∈ I) :
    ∃ (X₀ : ℝ × ℝ → E3) (M₀ N₀ : ℤ) (b₀ : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) varying s X₀ M₀ N₀ b₀ ∧ (ε₀ = 1 ∨ ε₀ = -1) ∧
        HasAngularOrbit (rotatePoint 0 north) (cross north) X₀ M₀ N₀ ε₀ := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht
  rw [leaf_sqrt ht]
  exact ⟨varChart √t, 1, 0, varStrength √t, 1,
    ⟨isJointChart_var h0 h1, hasPrimitivePhase_var h0 h1⟩, Or.inl rfl,
    hasAngularOrbit_chart h0.le (by linarith) (isReparam_var h0.le (by linarith))⟩

/-- The rotation with `Ψ = -s`, `A = 1`, `a = -1` on the punctured varying solid. -/
theorem regular_varying :
    IsRegularAngularAction (U \ Γ) varying s I (rotatePoint 0 north) (cross north)
      (-s) (fun _ => 1) (fun _ => -1) :=
  isRegularAngularAction_rot (p := pressure 0)
    ⟨isEquilibrium_mono (isEquilibrium_varying 0) isOpen_UΓ Set.sdiff_subset,
      isRegularLabel_varying 0⟩
    (fun _ _ hx => rot_mem_UΓ hx) (fun _ hx => q_ne_zero_of_mem_U hx.1)
    (fun x _ v => varying_rot v x) (fun x _ v => s_rot v x) (fun _ ht => rep_varying ht)
    contDiffOn_const contDiffOn_const (fun _ _ => Or.inl one_ne_zero)
    (actionPrimitive_mono primitive_varying Set.sdiff_subset)
    ⟨fun t => -t, contDiffOn_id.neg, fun t _ => (hasDerivAt_id' t).neg, fun _ _ => rfl⟩
    (fun _ hx => pairing_varying (q_ne_zero_of_mem_U hx.1))
    (fun x _ => by
      rw [gradient_neg_s, gradient_s]
      apply ext3 <;> simp)
    (fun _ hx => decomposition_varying (q_ne_zero_of_mem_U hx.1))

/-- **The extended action of `AngularDefect` on the varying filling.** -/
theorem extended_varying :
    IsExtendedAngularAction U Γ varying s I (rotatePoint 0 north) (cross north)
      (-s) (fun _ => 1) (fun _ => -1) where
  regular := regular_varying
  action := isFreeCircleAction_rot (fun _ _ hx => rot_mem_U hx) fun _ hx => q_ne_zero_of_mem_U hx
  primitive := primitive_varying

/-- `λ = J·B/F = -10/F` for the varying field. -/
theorem parallelCurrent_varying {x : E3} (hx : x ∈ U) :
    parallelCurrentCoeff varying x = -10 / strengthSq varying x := by
  have hq := q_ne_zero_of_mem_U hx
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hJB : inner ℝ (curl varying x) (varying x) = -10 := by
    rw [curl_varying hx, inner_eq3]
    simp only [varying, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
    field_simp
    rw [hqd]; ring
  rw [parallelCurrentCoeff, hJB]

/-- **`λ` is not constant on any leaf** of the varying filling. -/
theorem parallelCurrent_ne {t : ℝ} (ht : t ∈ I) :
    ∃ x ∈ leaf (U \ Γ) s t, ∃ y ∈ leaf (U \ Γ) s t,
      parallelCurrentCoeff varying x ≠ parallelCurrentCoeff varying y := by
  obtain ⟨X, b, hX⟩ := varying_leaf ht
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_strengthSq_ne hX
  refine ⟨x, hx, y, hy, fun h => hxy ?_⟩
  rw [parallelCurrent_varying hx.1.1, parallelCurrent_varying hy.1.1] at h
  have hFx : strengthSq varying x ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (varying_ne_zero hx.1.1))
  have hFy : strengthSq varying y ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (varying_ne_zero hy.1.1))
  field_simp at h
  linarith

/-! ### The axis -/

theorem mem_Γ_q {x : E3} (hx : x ∈ Γ) : q x = 1 := hx.1

theorem mem_Γ_z {x : E3} (hx : x ∈ Γ) : x 2 = 0 := hx.2

/-- An equivariant field equal to `μ K` (`μ ≠ 0`) at a point of the unit circle: `F = μ²`,
`DB B = -μ² x`, and the curvature vector is `-x`. -/
theorem axial_of_equivariant_smul {B : E3 → E3} {x : E3} {μ : ℝ} (hμ : μ ≠ 0)
    (hB : DifferentiableAt ℝ B x)
    (hrot : ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBx : B x = μ • cross north x) (hq : q x = 1) (hz : x 2 = 0) :
    strengthSq B x = μ ^ 2 ∧ fderiv ℝ B x (B x) = -(μ ^ 2) • x ∧ fieldCurvature B x = -x := by
  have hq' : x 0 ^ 2 + x 1 ^ 2 = 1 := hq
  have hF : strengthSq B x = μ ^ 2 := by
    simp only [strengthSq]
    rw [hBx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_eq3, cross_north_apply]
    simp only [fin3_apply0, fin3_apply1, fin3_apply2]
    linear_combination μ ^ 2 * hq'
  have hDB : fderiv ℝ B x (B x) = -(μ ^ 2) • x := by
    rw [hBx, map_smul, fderiv_equivariant hB hrot, hBx, cross_smul_right, smul_smul,
      cross_north_apply, cross_north_apply]
    apply ext3 <;> simp only [PiLp.smul_apply, smul_eq_mul, fin3_apply0, fin3_apply1,
      fin3_apply2, hz] <;> ring
  have hK0 : cross north x ≠ 0 := fun h =>
    (by rw [hq]; exact one_ne_zero : q x ≠ 0) ((cross_north_eq_zero_iff x).1 h)
  have hB0 : B x ≠ 0 := by rw [hBx]; exact smul_ne_zero hμ hK0
  have hG : fderiv ℝ (strengthSq B) x (B x) = 0 := by
    have hF0 : fderiv ℝ (strengthSq B) x (cross north x) = 0 :=
      fderiv_invariant hB.hasFDerivAt.norm_sq.differentiableAt (strengthSq_equivariant hrot)
    rw [hBx, map_smul, hF0, smul_zero]
  refine ⟨hF, hDB, ?_⟩
  rw [Axial.fieldCurvature_eq hB hB0 hG, hF, hDB, smul_smul, mul_neg,
    inv_mul_cancel₀ (pow_ne_zero 2 hμ), neg_one_smul]

/-- An equivariant field equal to `K` at a point of the unit circle: `F = 1`, `DB B = -x`, and
the curvature vector is `-x`. -/
theorem axial_of_equivariant {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (hrot : ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBx : B x = cross north x) (hq : q x = 1) (hz : x 2 = 0) :
    strengthSq B x = 1 ∧ fderiv ℝ B x (B x) = -x ∧ fieldCurvature B x = -x := by
  obtain ⟨h1, h2, h3⟩ :=
    axial_of_equivariant_smul one_ne_zero hB hrot (by rw [one_smul]; exact hBx) hq hz
  exact ⟨by rw [h1, one_pow], by rw [h2, one_pow, neg_smul, one_smul], h3⟩

/-- The axial strength data at `F₀ = μ²` for an equivariant equilibrium equal to `μ K` on `Γ`. -/
theorem hasAxialStrength_of_smul {B : E3 → E3} {p : E3 → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (heq : IsEquilibrium U B p)
    (hrot : ∀ x ∈ U, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBx : ∀ x ∈ Γ, B x = μ • cross north x) (p₀ : ℝ) (hp : ∀ x ∈ Γ, p x = p₀)
    (hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0) : HasAxialStrength Γ B p (μ ^ 2) := by
  have hBd : ∀ x ∈ Γ, DifferentiableAt ℝ B x := fun x hx =>
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds (Γ_subset_U hx))).differentiableAt
      (by simp)
  have hax : ∀ x ∈ Γ, strengthSq B x = μ ^ 2 ∧ fderiv ℝ B x (B x) = -(μ ^ 2) • x ∧
      fieldCurvature B x = -x := fun x hx =>
    axial_of_equivariant_smul hμ (hBd x hx) (hrot x (Γ_subset_U hx)) (hBx x hx) hx.1 hx.2
  refine ⟨by positivity, fun x hx => (hax x hx).1, ⟨p₀, hp⟩, hdp, fun x hx => ?_, ?_⟩
  · rw [Axial.gradient_strengthSq_eq (hBd x hx) (heq.balance x (Γ_subset_U hx)) (hdp x hx),
      (hax x hx).2.1, (hax x hx).2.2]
    module
  · have hx : (!₂[1, 0, 0] : E3) ∈ Γ := ⟨by simp [q], by simp⟩
    refine ⟨!₂[1, 0, 0], hx, ?_⟩
    rw [(hax _ hx).2.2, norm_neg, norm_pos_iff]
    intro h
    have := congrArg (fun y : E3 => y 0) h
    simp at this

/-- The axial strength data at `F₀ = 1` for an equivariant equilibrium equal to `K` on `Γ`. -/
theorem hasAxialStrength_of {B : E3 → E3} {p : E3 → ℝ} (heq : IsEquilibrium U B p)
    (hrot : ∀ x ∈ U, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBx : ∀ x ∈ Γ, B x = cross north x) (p₀ : ℝ) (hp : ∀ x ∈ Γ, p x = p₀)
    (hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0) : HasAxialStrength Γ B p 1 := by
  have h := hasAxialStrength_of_smul one_ne_zero heq hrot
    (fun x hx => by rw [one_smul]; exact hBx x hx) p₀ hp hdp
  rwa [one_pow] at h

theorem resonant_on_Γ {x : E3} (hx : x ∈ Γ) : resonant x = cross north x := by
  rw [cross_north_apply]
  simp only [resonant, hx.1, div_one]

theorem varying_on_Γ {x : E3} (hx : x ∈ Γ) : varying x = cross north x := by
  rw [cross_north_apply]
  simp only [varying, hx.1, hx.2, div_one]
  apply ext3 <;> simp

theorem hasAxialStrength_resonant (p₀ : ℝ) : HasAxialStrength Γ resonant (fun _ => p₀) 1 :=
  hasAxialStrength_of (isEquilibrium_resonant p₀) (fun x _ v => resonant_rot v x)
    (fun _ hx => resonant_on_Γ hx) p₀ (fun _ _ => rfl) (fun _ _ => fderiv_const_apply p₀)

theorem gradient_pressure_on_Γ (p₀ : ℝ) {x : E3} (hx : x ∈ Γ) : gradient (pressure p₀) x = 0 := by
  rw [gradient_pressure]
  simp [K, hx.1, hx.2]

theorem hasAxialStrength_varying (p₀ : ℝ) : HasAxialStrength Γ varying (pressure p₀) 1 :=
  hasAxialStrength_of (isEquilibrium_varying p₀) (fun x _ v => varying_rot v x)
    (fun _ hx => varying_on_Γ hx) p₀
    (fun x hx => by simp [pressure, (s_eq_zero_iff x).2 hx])
    (fun _ hx => fderiv_eq_zero_of_gradient (gradient_pressure_on_Γ p₀ hx))

theorem fieldCurvature_resonant {x : E3} (hx : x ∈ Γ) : fieldCurvature resonant x = -x :=
  (axial_of_equivariant
    ((contDiffOn_resonant.contDiffAt (isOpen_U.mem_nhds (Γ_subset_U hx))).differentiableAt
      (by simp))
    (fun v => resonant_rot v x) (resonant_on_Γ hx) hx.1 hx.2).2.2

theorem fieldCurvature_varying {x : E3} (hx : x ∈ Γ) : fieldCurvature varying x = -x :=
  (axial_of_equivariant
    ((contDiffOn_varying.contDiffAt (isOpen_U.mem_nhds (Γ_subset_U hx))).differentiableAt
      (by simp))
    (fun v => varying_rot v x) (varying_on_Γ hx) hx.1 hx.2).2.2

end

end QS.RotationExample
