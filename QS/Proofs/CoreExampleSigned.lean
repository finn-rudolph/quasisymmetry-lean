module

public import QS.Defs.AngularAction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Lib.Vector3

/-! Reversal and shift of angular action data (`statements/CoreActionExtension.md`).

For `σ = ±1` and a real `C`, the action `Φ (σ v)` with generator `σ K`, primitive `σ Ψ + C` and
profiles `σ A`, `σ a` is again regular (`IsRegularAngularAction.signed`) or extended
(`IsExtendedAngularAction.signed`) action data. `σ = 1` shifts the primitive by a constant,
`σ = -1` reverses the orientation. Every orbit sign `ε` becomes `σ ε`. -/

@[expose] public section

namespace QS.CoreExample

open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

theorem sign_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num

theorem sign_mul_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num

theorem sign_mul_sign {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) :
    σ * ε = 1 ∨ σ * ε = -1 := by
  rcases hσ with h | h <;> rcases hε with h' | h' <;> rw [h, h'] <;> norm_num

theorem sameAngle_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : ℝ) :
    SameAngle (σ * v) 0 ↔ SameAngle v 0 := by
  rcases hσ with h | h <;> subst h
  · simp
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

/-- The angular description of `Φ`, `K` with sign `ε` gives that of `Φ (σ ·)`, `σ K` with
sign `σ ε`. -/
theorem angularOrbit_signed {X : ℝ × ℝ → E3} {M N : ℤ} {ε σ : ℝ}
    (h : HasAngularOrbit Φ K X M N ε) :
    HasAngularOrbit (fun v => Φ (σ * v)) (fun x => σ • K x) X M N (σ * ε) := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨?_, fun v => ?_⟩
  · show σ • K (X u) = fderiv ℝ X u ((σ * ε) • ((N : ℝ), (M : ℝ)))
    simp only [h1, mul_smul, map_smul]
  · show Φ (σ * v) (X u) = X (u + v • ((σ * ε) • ((N : ℝ), (M : ℝ))))
    rw [h2, smul_smul, smul_smul]
    congr 2
    ring_nf

theorem gradient_affine {x : E3} (hΨ : DifferentiableAt ℝ Ψ x) (σ C : ℝ) :
    gradient (fun y => σ * Ψ y + C) x = σ • gradient Ψ x := by
  have h : HasFDerivAt (fun y => σ * Ψ y + C) (σ • fderiv ℝ Ψ x) x :=
    (hΨ.hasFDerivAt.const_mul σ).add_const C
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  rw [map_smulₛₗ, toDual_gradient]
  simpa using h

theorem fderiv_smul_apply (σ : ℝ) (F : E3 → E3) (x w : E3) :
    fderiv ℝ (fun y => σ • F y) x w = σ • fderiv ℝ F x w := by
  have : (fun y => σ • F y) = σ • F := rfl
  rw [this, fderiv_const_smul_field]
  rfl

theorem lieBracket_smul_left' (σ : ℝ) (x : E3) :
    VectorField.lieBracket ℝ (fun y => σ • K y) B x = σ • VectorField.lieBracket ℝ K B x := by
  simp only [VectorField.lieBracket, fderiv_smul_apply, map_smul, smul_sub]

theorem divergence_smul (σ : ℝ) (x : E3) :
    divergence (fun y => σ • K y) x = σ * divergence K x := by
  simp only [divergence, partialDeriv, fderiv_smul_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- A free circle action run at speed `σ = ±1`. -/
theorem freeCircleAction_signed (h : IsFreeCircleAction V Φ K) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    IsFreeCircleAction V (fun v => Φ (σ * v)) (fun x => σ • K x) where
  smooth := by
    have hlin : ContDiff ℝ ∞ (fun p : ℝ × E3 => (σ * p.1, p.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
    exact h.smooth.comp hlin.contDiffOn (fun p hp => ⟨Set.mem_univ _, hp.2⟩)
  generator_smooth := h.generator_smooth.const_smul σ
  nonzero := fun x hx => smul_ne_zero (sign_ne_zero hσ) (h.nonzero x hx)
  image_eq := fun v => h.image_eq (σ * v)
  zero := fun x hx => by simpa using h.zero x hx
  add := fun x hx v w => by simp only [mul_add]; exact h.add x hx _ _
  free := fun x hx v => (h.free x hx (σ * v)).trans (sameAngle_sign hσ v)
  velocity := fun x hx v => by
    have h1 := h.velocity x hx (σ * v)
    have h2 : HasDerivAt (fun w : ℝ => σ * w) σ v := by
      simpa using (hasDerivAt_id v).const_mul σ
    exact h1.scomp v h2

theorem actionPrimitive_signed (h : IsActionPrimitive V B K Ψ) (hV : IsOpen V) (σ C : ℝ) :
    IsActionPrimitive V B (fun x => σ • K x) (fun x => σ * Ψ x + C) where
  smooth := (h.smooth.const_smul σ).add contDiffOn_const
  gradient_eq := fun x hx => by
    have hd : DifferentiableAt ℝ Ψ x :=
      (h.smooth.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    rw [gradient_affine hd, h.gradient_eq x hx, cross_smul_right]

/-- **Reversal and shift of regular action data.** -/
theorem regularAction_signed (h : IsRegularAngularAction V B s I Φ K Ψ A a)
    (hV : IsOpen V) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (C : ℝ) :
    IsRegularAngularAction V B s I (fun v => Φ (σ * v)) (fun x => σ • K x)
      (fun x => σ * Ψ x + C) (fun t => σ * A t) (fun t => σ * a t) := by
  have hσ0 := sign_ne_zero hσ
  have hKd : ∀ x ∈ V, DifferentiableAt ℝ K x := fun x hx =>
    (h.action.generator_smooth.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hΨd : ∀ x ∈ V, DifferentiableAt ℝ Ψ x := fun x hx =>
    (h.primitive.smooth.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  exact {
    action := freeCircleAction_signed h.action hσ
    orbit := fun t ht X M N b hX => by
      obtain ⟨ε, hε, hO⟩ := h.orbit t ht X M N b hX
      exact ⟨σ * ε, sign_mul_sign hσ hε, angularOrbit_signed hO⟩
    orientation := fun D hD X hX M N hph => by
      obtain ⟨ε, hε, hO⟩ := h.orientation D hD X hX M N hph
      exact ⟨σ * ε, sign_mul_sign hσ hε, fun t ht => angularOrbit_signed (hO t ht)⟩
    label_invariant := fun x hx v => h.label_invariant x hx (σ * v)
    strength_invariant := fun x hx v => h.strength_invariant x hx (σ * v)
    field_invariant := fun x hx v => h.field_invariant x hx (σ * v)
    volume_invariant := fun x hx v => h.volume_invariant x hx (σ * v)
    tangent := fun x hx => by rw [map_smul, h.tangent x hx, smul_zero]
    strength_deriv := fun x hx => by rw [map_smul, h.strength_deriv x hx, smul_zero]
    commute := fun x hx => by rw [lieBracket_smul_left', h.commute x hx, smul_zero]
    solenoidal := fun x hx => by rw [divergence_smul, h.solenoidal x hx, mul_zero]
    pairing_smooth := h.pairing_smooth.const_smul σ
    speed_smooth := h.speed_smooth.const_smul σ
    no_common_zero := fun t ht => by
      rcases h.no_common_zero t ht with h1 | h1
      · exact Or.inl (mul_ne_zero hσ0 h1)
      · exact Or.inr (mul_ne_zero hσ0 h1)
    primitive := actionPrimitive_signed h.primitive hV σ C
    radial := by
      obtain ⟨ψ, hψ, hψd, hψe⟩ := h.radial
      refine ⟨fun t => σ * ψ t + C, (hψ.const_smul σ).add contDiffOn_const,
        fun t ht => ((hψd t ht).const_mul σ).add_const C, fun x hx => by
          show σ * Ψ x + C = σ * ψ (s x) + C
          rw [hψe x hx]⟩
    pairing := fun x hx => by
      simp only [angularPairing, inner_smul_right]
      rw [← angularPairing, h.pairing x hx]
    speed := fun x hx => by
      rw [gradient_affine (hΨd x hx), h.speed x hx, smul_smul]
    decomposition := fun x hx => by
      rw [smul_comm, h.decomposition x hx, smul_add, smul_smul, smul_smul] }

/-- **Reversal and shift of extended action data.** -/
theorem extendedAction_signed {U Γ : Set E3}
    (h : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) (hU : IsOpen U) (hΓ : IsClosed Γ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (C : ℝ) :
    IsExtendedAngularAction U Γ B s I (fun v => Φ (σ * v)) (fun x => σ • K x)
      (fun x => σ * Ψ x + C) (fun t => σ * A t) (fun t => σ * a t) where
  regular := regularAction_signed h.regular (hU.sdiff hΓ) hσ C
  action := freeCircleAction_signed h.action hσ
  primitive := actionPrimitive_signed h.primitive hU σ C

end QS.CoreExample
