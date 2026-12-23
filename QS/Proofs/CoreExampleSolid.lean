module

public import QS.Proofs.RotationExampleCore
import QS.Proofs.AxialStrengthAxis
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Core lemmas for the vertical rotation (`QS.Proofs.RotationExampleCore`,
`QS.Proofs.RotationExampleFillings`) on an arbitrary solid `W ⊇ Γ`. In the rank-one examples of
`PrimitiveRanks` the solids are small neighbourhoods of `Γ`.

* `isMagneticAxis_W`: `Γ` is a magnetic axis of any field equal to `K` on `Γ`;
* `hasAxialStrength_W`, `hasCoreData_rot_W`: as `hasAxialStrength_of_smul`, `hasCoreData_rot`. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

variable {W : Set E3}

theorem isMagneticAxis_W {B : E3 → E3} (hΓ : Γ ⊆ W) (hBΓ : ∀ x ∈ Γ, B x = cross north x) :
    IsMagneticAxis W Γ B := by
  refine ⟨hΓ, (isMagneticAxis_of (B := B) fun t => ?_).2⟩
  have hx : frame t 1 0 0 ∈ Γ := by
    show q (frame t 1 0 0) = 1 ∧ (frame t 1 0 0) 2 = 0
    rw [q_frame, frame_apply2]; norm_num
  rw [hBΓ _ hx, cross_north_frame, neg_zero]

/-- The axial strength data at `F₀ = 1` for an equivariant equilibrium on `W ⊇ Γ`, equal to `K`
on `Γ`. -/
theorem hasAxialStrength_W {B : E3 → E3} {p : E3 → ℝ} (hΓ : Γ ⊆ W)
    (heq : IsEquilibrium W B p)
    (hrot : ∀ x ∈ W, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBx : ∀ x ∈ Γ, B x = cross north x) (p₀ : ℝ) (hp : ∀ x ∈ Γ, p x = p₀)
    (hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0) : HasAxialStrength Γ B p 1 := by
  have hBd : ∀ x ∈ Γ, DifferentiableAt ℝ B x := fun x hx =>
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds (hΓ hx))).differentiableAt (by simp)
  have hax : ∀ x ∈ Γ, strengthSq B x = 1 ∧ fderiv ℝ B x (B x) = -x ∧
      fieldCurvature B x = -x := fun x hx =>
    axial_of_equivariant (hBd x hx) (hrot x (hΓ hx)) (hBx x hx) hx.1 hx.2
  refine ⟨one_pos, fun x hx => (hax x hx).1, ⟨p₀, hp⟩, hdp, fun x hx => ?_, ?_⟩
  · rw [Axial.gradient_strengthSq_eq (hBd x hx) (heq.balance x (hΓ hx)) (hdp x hx),
      (hax x hx).2.1, (hax x hx).2.2]
    module
  · have hx : (!₂[1, 0, 0] : E3) ∈ Γ := ⟨by simp [q], by simp⟩
    refine ⟨!₂[1, 0, 0], hx, ?_⟩
    rw [(hax _ hx).2.2, norm_neg, norm_pos_iff]
    intro h
    have := congrArg (fun y : E3 => y 0) h
    simp at this

/-- **`HasCoreData` for the vertical rotation on `W ⊇ Γ`** at `F₀ = A₀ = 1`. -/
theorem hasCoreData_rot_W {B : E3 → E3} {p s Ψ : E3 → ℝ} {I : Set ℝ} {A a : ℝ → ℝ} {Ψ₀ : ℝ}
    (hΓ : Γ ⊆ W)
    (hext : IsExtendedAngularAction W Γ B s I (rotatePoint 0 north) (cross north) Ψ A a)
    (heq : IsEquilibrium W B p)
    (hrot : ∀ x ∈ W, ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x))
    (hBΓ : ∀ x ∈ Γ, B x = cross north x) (p₀ : ℝ) (hp : ∀ x ∈ Γ, p x = p₀)
    (hdp : ∀ x ∈ Γ, fderiv ℝ p x = 0) (hval : ∀ x ∈ Γ, Ψ x = Ψ₀)
    (hcrit : ∀ x ∈ Γ, fderiv ℝ Ψ x = 0) :
    HasCoreData W Γ B p s I (rotatePoint 0 north) (cross north) Ψ A a 1 1 Ψ₀ := by
  have hBd : ∀ x ∈ W, DifferentiableAt ℝ B x := fun x hx =>
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hx)).differentiableAt (by simp)
  exact {
    extended := hext
    strength_invariant := fun x hx v => strengthSq_equivariant (hrot x hx) v
    field_invariant := fun x hx v => field_invariant_rot (hrot x hx) v
    volume_invariant := fun x _ v => det_fderiv_rot v x
    commute := fun x hx => lieBracket_equivariant (hBd x hx) (hrot x hx)
    solenoidal := fun x _ => divergence_cross_north x
    axial := hasAxialStrength_W hΓ heq hrot hBΓ p₀ hp hdp
    curvature_pos := fun x hx => by
      rw [(axial_of_equivariant (hBd x (hΓ hx)) (hrot x (hΓ hx)) (hBΓ x hx) hx.1 hx.2).2.2,
        norm_neg]
      exact norm_pos_iff.2 (ne_zero_of_mem_Γ hx)
    orbit := fun x hx => range_rot_Γ hx
    pairing_pos := one_pos
    pairing := fun x hx => pairing_of_on_Γ hx (hBΓ x hx)
    generator := fun x hx => by rw [hBΓ x hx, div_one, one_smul]
    value := hval
    critical := hcrit }

end QS.CoreExample
