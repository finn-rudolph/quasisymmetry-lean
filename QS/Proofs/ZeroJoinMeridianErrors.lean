module

public import QS.Proofs.ZeroJoinMeridianInterpolation
public import QS.Proofs.ZeroJoinMeridianReference
import QS.Proofs.ZeroJoinAverage
import QS.Proofs.ZeroJoinFacts
import QS.Lib.Vector3

/-! Uniform error estimates on either closed slab. Interpolate the smooth residuals themselves.
This way only the order-zero estimate for angular averaging and pointwise reconstruction are
needed. -/

@[expose] public section

namespace QS.Meridian

open Filter Topology
open scoped ContDiff

variable {S C U : Set E3} {D : ℝ → Set E3} {F : ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] {g : E3 → E}
  {E' : Type} [NormedAddCommGroup E'] {g' : E3 → E'}
  {E'' : Type} [NormedAddCommGroup E''] {g'' : E3 → E''} {a b : ℝ}

theorem Bound.compare (h : Bound D F a g) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ ε, ∀ x ∈ D ε, ‖g' x‖ ≤ M * ‖g x‖) : Bound D F a g' := by
  obtain ⟨A, hA, ha⟩ := h
  refine ⟨M*A, by positivity, ?_⟩
  filter_upwards [ha] with ε he
  intro x hx
  rw [mul_assoc]
  exact (hle ε x hx).trans (mul_le_mul_of_nonneg_left (he x hx) hM)

theorem Bound.sum_bound (h : Bound D F a g) (h' : Bound D F a g')
    (hle : ∀ ε, ∀ x ∈ D ε, ‖g'' x‖ ≤ ‖g x‖ + ‖g' x‖) : Bound D F a g'' := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨B, hB, hb⟩ := h'
  refine ⟨A+B, by positivity, ?_⟩
  filter_upwards [ha, hb] with ε he he'
  intro x hx
  rw [add_mul]
  exact (hle ε x hx).trans (add_le_add (he x hx) (he' x hx))

theorem Bound.mul_bound (h : Bound D F a g) (h' : Bound D F b g') (hf : Rapid F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ ε, ∀ x ∈ D ε, ‖g'' x‖ ≤ ‖g x‖ * ‖g' x‖) :
    Bound D F (a+b) g'' := by
  obtain ⟨A, hA, h₁⟩ := h
  obtain ⟨B, hB, h₂⟩ := h'
  refine ⟨A*B, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with ε he he'
  intro x hx
  have hF := hf.nonneg ε
  rw [Real.rpow_add_of_nonneg hF ha hb, mul_mul_mul_comm]
  exact (hle ε x hx).trans (mul_le_mul (he x hx) (he' x hx) (norm_nonneg _) (by positivity))

theorem Order.quadratic (h : Order D F 1 g) (h' : Order D F 1 g') (hf : Rapid F)
    (hle : ∀ ε, ∀ x ∈ D ε, ‖g'' x‖ ≤ ‖g x‖ * ‖g' x‖) : Order D F 2 g'' := by
  intro b hb hb'
  have h0 : 0 < b/2 := by positivity
  have h1 : b/2 < 1 := by linarith
  have he := (h _ h0 h1).mul_bound (h' _ h0 h1) hf h0.le h0.le hle
  rwa [add_halves] at he

theorem Order.mul_norm (h : Order D F 1 g) (h' : Order D F 1 g') (hf : Rapid F) :
    Order D F 2 (fun x => ‖g x‖ * ‖g' x‖) :=
  h.quadratic h' hf fun _ _ _ => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem Slabs.amplitude_order (h : Slabs S C U D) (hg : ContinuousOn g U)
    (hf : Rapid (amplitude D g)) : Order D (amplitude D g) 1 g := by
  apply Bound.order _ hf
  refine ⟨1, zero_le_one, Eventually.of_forall fun ε x hx => ?_⟩
  rw [one_mul, Real.rpow_one]
  exact (h.amplitude_bounds hg ε).2 x hx

/-- Uniform estimates for the residuals and all their derivatives.
For an individual order j, instantiate the order predicate at 1-τ or 2-τ. -/
structure Estimates (f : Meridian) (D : ℝ → Set E3) (F : ℝ → ℝ)
    (v B : E3 → E3) (Ψ H : E3 → ℝ) : Prop where
  rapid : Rapid F
  departure : ∀ j : ℕ, Order D F 1 (iteratedFDeriv ℝ j v)
  primitive : ∀ j : ℕ, Order D F 1 (iteratedFDeriv ℝ j (Ψ - f.ψ))
  field : ∀ j : ℕ, Order D F 1 (iteratedFDeriv ℝ j (B - f.star))
  defect : ∀ j : ℕ, Order D F 1 (iteratedFDeriv ℝ j H)
  solenoidal : ∀ ε, ∀ x ∈ D ε, divergence v x = 0
  strain : ∀ j : ℕ, Order D F 2 (iteratedFDeriv ℝ j (f.strain v H))
  transport : ∀ j : ℕ, Order D F 2 (iteratedFDeriv ℝ j (f.transport H))

end QS.Meridian

namespace QS.JoinSetting

open Set Metric Filter Topology Meridian
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ c r τ : ℝ}
  {U : Set E3} {α : ℝ → ℝ} {D : ℝ → Set E3} {C : Set E3}
  (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
  (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
  (hs : Slabs (leaf V s t₀) C U D)

include h ha hs

theorem primitive_bound (hrot : ∀ ε, ∀ x ∈ D ε, ∀ φ, rotatePoint o e φ x ∈ D ε) :
    Bound D (amplitude D (K - rotationField o e)) 1 (Ψ - orbitMean o e Ψ) := by
  have hv := h.contDiffOn_departure.continuousOn.mono ha.subset
  have hcu := hs.inside.trans ha.subset
  obtain ⟨G, hG⟩ := hs.compact.exists_bound_of_continuousOn
    ((contDiffOn_gradient h.action.primitive.smooth h.band.label.isOpen).continuousOn.mono hcu)
  refine ⟨2 * Real.pi * max G 0, by positivity, Eventually.of_forall fun ε x hx => ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.rpow_one, mul_assoc]
  have hw := fun φ => hs.subset _ (hrot _ _ hx φ)
  exact h.abs_sub_orbitMean_le (fun φ => hcu (hw φ))
    (fun φ => (hG _ (hw φ)).trans (le_max_left _ _))
    (fun φ => (hs.amplitude_bounds hv ε).2 _ (hrot _ _ hx φ))

variable {F : ℝ → ℝ}

theorem grad_order (hf : Rapid F) (hp : Order D F 1 (Ψ - orbitMean o e Ψ)) :
    Order D F 1 (gradient Ψ - gradient (orbitMean o e Ψ)) := by
  have hΨ := h.action.primitive.smooth.mono ha.subset
  have hψ : ContDiffOn ℝ ∞ (orbitMean o e Ψ) U := ha.regular.smooth
  have hd := hs.fderiv_order hf (hΨ.sub hψ) hp
  intro b hb hb'
  refine (hd b hb hb').compare zero_le_one fun ε x hx => ?_
  have hu := hs.inside (hs.subset _ hx)
  rw [one_mul, fderiv_fun_sub (ha.regular.diff hΨ hu) (ha.regular.diff hψ hu),
    Pi.sub_apply, gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

theorem field_order (hf : Rapid F) (hv : Order D F 1 (K - rotationField o e))
    (hp : Order D F 1 (Ψ - orbitMean o e Ψ))
    (hg : Order D F 1 (gradient Ψ - gradient (orbitMean o e Ψ))) :
    Order D F 1 (B - (Meridian.reference o e Ψ α).star) := by
  obtain ⟨L, hL, hB⟩ := h.reference_bound ha hs.compact hs.inside
  intro b hb hb'
  obtain ⟨J, hJ, hj⟩ := hv _ hb hb'
  obtain ⟨P, hP, hp'⟩ := hp _ hb hb'
  obtain ⟨G, hG, hg'⟩ := hg _ hb hb'
  refine ⟨L * max J (max G P), by positivity, ?_⟩
  filter_upwards [hj, hp', hg'] with ε h₁ h₂ h₃
  intro x hx
  have hF := hf.nonneg ε
  rw [Pi.sub_apply, mul_assoc, max_mul_of_nonneg _ _ (by positivity),
    max_mul_of_nonneg _ _ (by positivity)]
  exact (hB x (hs.subset _ hx)).trans (mul_le_mul_of_nonneg_left
    (max_le_max (h₁ x hx) (max_le_max (h₃ x hx) (h₂ x hx))) hL)

theorem defect_order (hd : Order D F 1 (fderiv ℝ (K - rotationField o e))) :
    Order D F 1 (currentDefect B Φ) := by
  obtain ⟨L, hL, hH⟩ := h.defect_bound ha hs.compact hs.inside
  intro b hb hb'
  refine (hd _ hb hb').compare hL fun ε x hx => ?_
  rw [Real.norm_eq_abs]
  exact hH x (hs.subset _ hx)

theorem strain_order (hf : Rapid F) (hd : Order D F 1 (fderiv ℝ (K - rotationField o e)))
    (hB : Order D F 1 (B - (Meridian.reference o e Ψ α).star))
    (hg : Order D F 1 (gradient Ψ - gradient (orbitMean o e Ψ)))
    (hH : Order D F 1 (currentDefect B Φ)) :
    Order D F 2 ((Meridian.reference o e Ψ α).strain (K - rotationField o e) (currentDefect B Φ)) := by
  have h₁ := hd.mul_norm hB hf
  have h₂ := hH.mul_norm hg hf
  intro b hb hb'
  have hl : Bound D F b (fun x => 2 * (‖fderiv ℝ (K - rotationField o e) x‖ *
      ‖(B - (Meridian.reference o e Ψ α).star) x‖)) :=
    (h₁ b hb hb').compare (show (0:ℝ) ≤ 2 by norm_num) fun _ _ _ => by rw [norm_mul]; norm_num
  refine hl.sum_bound (h₂ b hb hb') fun ε x hx => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_mul, abs_norm, abs_abs, ← mul_assoc]
  exact h.strain_bound (ha.subset (hs.inside (hs.subset ε hx)))

/-- Full reference estimates for an invariant slab family with the segment geometry. -/
theorem estimates_of_slabs (hrot : ∀ ε, ∀ x ∈ D ε, ∀ φ, rotatePoint o e φ x ∈ D ε) :
    Estimates (Meridian.reference o e Ψ α) D (amplitude D (K - rotationField o e))
      (K - rotationField o e) B Ψ (currentDefect B Φ) := by
  have hv := h.contDiffOn_departure.mono ha.subset
  have hf := hs.rapid_amplitude hv h.flat
  have hv' := hs.amplitude_order hv.continuousOn hf
  have hd := hs.fderiv_order hf hv hv'
  have hp := (h.primitive_bound ha hs hrot).order hf
  have hg := h.grad_order ha hs hf hp
  have hB := h.field_order ha hs hf hv' hp hg
  have hH := h.defect_order ha hs hd
  have hHs := h.smooth_defect.mono ha.subset
  have hstrain := h.strain_order ha hs hf hd hB hg hH
  have htr : Order D (amplitude D (K - rotationField o e)) 2
      ((Meridian.reference o e Ψ α).transport (currentDefect B Φ)) :=
    (hs.fderiv_order hf hHs hH).quadratic hB hf fun ε _ hx =>
      h.transport_bound (ha.subset (hs.inside (hs.subset ε hx)))
        (ha.nonzero _ (hs.inside (hs.subset ε hx)))
  exact ⟨hf, fun j => hs.jets hf j hv hv',
    fun j => hs.jets hf j ((h.action.primitive.smooth.mono ha.subset).sub ha.regular.smooth) hp,
    fun j => hs.jets hf j ((h.band.equilibrium.field_smooth.mono ha.subset).sub
      ha.regular.smooth_star) hB,
    fun j => hs.jets hf j hHs hH,
    fun ε x hx => h.divergence_departure x (ha.subset (hs.inside (hs.subset ε hx))),
    fun j => hs.jets hf j (ha.regular.smooth_strain hv hHs) hstrain,
    fun j => hs.jets hf j (ha.regular.smooth_transport hHs) htr⟩

omit ha hs in
/-- Residual estimates with one profile, one open collar and both sides. -/
theorem meridian_estimates (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ (α : ℝ → ℝ) (U : Set E3), α c = A t₀ ∧ (Meridian.reference o e Ψ α).Adapted U V Ψ s A ∧
      ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
        let D := joinSlab (leaf V s t₀) o e Ψ c r τ
        Slabs (leaf V s t₀) (cthickening r (leaf V s t₀)) U D ∧
          Estimates (Meridian.reference o e Ψ α) D (amplitude D (K - rotationField o e))
            (K - rotationField o e) B Ψ (currentDefect B Φ) := by
  obtain ⟨α', U', hα, had, r₀, hr₀, hsl⟩ := h.meridian_slabs hc
  refine ⟨α', U', hα, had, r₀, hr₀, fun r hr τ hτ => ?_⟩
  have hS := hsl r hr τ hτ
  exact ⟨hS, h.estimates_of_slabs had hS fun _ _ hx =>
    rotatePoint_mem_joinSlab h.unit h.leaf_rotates hx⟩

end QS.JoinSetting
