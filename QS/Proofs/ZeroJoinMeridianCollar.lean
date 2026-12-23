module

public import QS.Proofs.ZeroJoinMeridian
import QS.Proofs.ZeroJoinFacts
import QS.Proofs.ZeroJoinReference
import QS.Proofs.ZeroJoinShrink
import QS.Proofs.ZeroJoinStrain
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The single open collar for both signs. Only the radial primitive is inverted. The pairing need
not be invertible and can vanish on a whole interval. -/

@[expose] public section

namespace QS

open Set Metric Filter Topology
open scoped ContDiff

noncomputable def Meridian.reference (o e : E3) (Ψ : E3 → ℝ) (α : ℝ → ℝ) : Meridian :=
  ⟨o, e, orbitMean o e Ψ, α⟩

/-- The relation of a reference to the original data on the same open set. -/
structure Meridian.Adapted (f : Meridian) (U V : Set E3) (Ψ s : E3 → ℝ) (A : ℝ → ℝ) : Prop where
  regular : f.Regular U
  subset : U ⊆ V
  actual : ∀ x ∈ U, f.pair (Ψ x) = A (s x)
  actualSmooth : ∀ x ∈ U, ContDiffAt ℝ ∞ f.pair (Ψ x)
  nonzero : ∀ x ∈ U, gradient Ψ x ≠ 0

namespace JoinSetting

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

private theorem scalar_iso {r : ℝ → ℝ} {u v : ℝ} (hr : HasDerivAt r v u) (hv : v ≠ 0) :
    ∃ L : ℝ ≃L[ℝ] ℝ, HasFDerivAt r (L : ℝ →L[ℝ] ℝ) u := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v hv), ?_⟩
  convert hr.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun y => ?_
  simp [ContinuousLinearEquiv.unitsEquivAut_apply]

variable (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
include h

/-- The pairing expressed as a smooth function of the primitive near its joining value. -/
theorem pairing_profile {c : ℝ} (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ α : ℝ → ℝ, α c = A t₀ ∧ (∀ᶠ u in 𝓝 c, ContDiffAt ℝ ∞ α u) ∧
      ∀ x ∈ leaf V s t₀, ∀ᶠ y in 𝓝 x, α (Ψ y) = A (s y) := by
  obtain ⟨r, hr, hd, hΨ⟩ := h.action.radial
  have ho := h.band.label.interval_open
  have ht := ho.mem_nhds h.mem
  have h0 : r t₀ = c := by
    obtain ⟨x, hx, hs⟩ := h.band.label.image_eq.symm ▸ h.mem
    rw [← hc x ⟨hx, hs⟩, hΨ x hx, hs]
  obtain ⟨L, hL⟩ := scalar_iso (hd t₀ h.mem) h.speed
  have hrt := hr.contDiffAt ht
  let H := hrt.toOpenPartialHomeomorph r hL (by simp)
  have hs : t₀ ∈ H.source := hrt.mem_toOpenPartialHomeomorph_source _ _
  have hu : r t₀ ∈ H.target := H.map_source hs
  have hleft : H.symm (r t₀) = t₀ := H.left_inv hs
  rw [← h0]
  refine ⟨A ∘ H.symm, by rw [Function.comp_apply, hleft], ?_, ?_⟩
  · have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ a t ≠ 0 :=
      (eventually_mem_set.mpr ht).and
        ((h.action.speed_smooth.continuousOn.continuousAt ht).eventually_ne h.speed)
    have hi : Tendsto H.symm (𝓝 (r t₀)) (𝓝 t₀) := by
      simpa only [ContinuousAt, hleft] using H.continuousAt_symm hu
    filter_upwards [H.open_target.mem_nhds hu, hi.eventually hnear] with u hut hu'
    obtain ⟨M, hM⟩ := scalar_iso (hd _ hu'.1) hu'.2
    exact (h.action.pairing_smooth.contDiffAt (ho.mem_nhds hu'.1)).comp u
      (H.contDiffAt_symm hut hM (hr.contDiffAt (ho.mem_nhds hu'.1)))
  · intro x hx
    have hv := h.band.label.isOpen.mem_nhds hx.1
    have hsx := h.band.label.smooth.continuousOn.continuousAt hv
    have hs' : H.source ∈ 𝓝 (s x) := by rw [hx.2]; exact H.open_source.mem_nhds hs
    filter_upwards [hv, hsx.preimage_mem_nhds hs'] with y hy hy'
    rw [Function.comp_apply, hΨ y hy, show H.symm (r (s y)) = s y from H.left_inv hy']

theorem leaf_rotates (x : E3) (hx : x ∈ leaf V s t₀) (φ : ℝ) :
    rotatePoint o e φ x ∈ leaf V s t₀ :=
  rotatePoint_mem_leaf h.action.action h.unit h.action.label_invariant
    (eqOn_of_matchesRotationToAllOrders h.flat) x hx φ

theorem grad_eq_on_leaf {x : E3} (hx : x ∈ leaf V s t₀) :
    gradient (orbitMean o e Ψ) x = gradient Ψ x := by
  obtain ⟨r, hr, hrV⟩ := (h.band.label.compact _ h.mem).exists_cthickening_subset_open
    h.band.label.isOpen (show leaf V s t₀ ⊆ V from fun _ hy => hy.1)
  rw [gradient, h.fderiv_orbitMean_eq_on_leaf hr hrV x hx]
  rfl

theorem grad_ne_on_leaf {x : E3} (hx : x ∈ leaf V s t₀) : gradient Ψ x ≠ 0 := by
  rw [h.action.speed x hx.1, hx.2]
  exact smul_ne_zero h.speed (h.band.label.regular _ hx.1)

/-- The collar works for both signs and the entire joining torus. The central level
of the averaged primitive in it is exactly the original joining leaf. -/
theorem meridian_collar {c : ℝ} (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ (α : ℝ → ℝ) (r : ℝ), 0 < r ∧ α c = A t₀ ∧
      (Meridian.reference o e Ψ α).Adapted (thickening r (leaf V s t₀)) V Ψ s A ∧
      ∀ x ∈ thickening r (leaf V s t₀), orbitMean o e Ψ x = c ↔ x ∈ leaf V s t₀ := by
  set S := leaf V s t₀
  obtain ⟨α, hα, hαs, hαA⟩ := h.pairing_profile hc
  obtain ⟨r, hr, hrV, hlevel⟩ := h.orbitMean_level hc
  have hψ := h.contDiffOn_orbitMean_collar hrV
  let U := {x | x ∈ thickening r S ∧ α (Ψ x) = A (s x) ∧
    ContDiffAt ℝ ∞ α (Ψ x) ∧ ContDiffAt ℝ ∞ α (orbitMean o e Ψ x) ∧
    rotationField o e x ≠ 0 ∧ gradient Ψ x ≠ 0 ∧ gradient (orbitMean o e Ψ) x ≠ 0}
  have hsub : S ⊆ interior U := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have hv := h.band.label.isOpen.mem_nhds hx.1
    have hw := isOpen_thickening.mem_nhds (self_subset_thickening hr S hx)
    have h₁ : Tendsto Ψ (𝓝 x) (𝓝 c) := by
      simpa only [ContinuousAt, hc x hx] using h.action.primitive.smooth.continuousOn.continuousAt hv
    have he : orbitMean o e Ψ x = c := orbitMean_eq_of_const h.leaf_rotates hc hx
    have h₂ : Tendsto (orbitMean o e Ψ) (𝓝 x) (𝓝 c) := by
      simpa only [ContinuousAt, he] using hψ.continuousOn.continuousAt hw
    have hR := (contDiff_rotationField o e).continuous.continuousAt.eventually_ne
      (h.rotationField_ne_zero x hx)
    have hG := ((contDiffOn_gradient h.action.primitive.smooth h.band.label.isOpen).continuousOn.continuousAt hv).eventually_ne (h.grad_ne_on_leaf hx)
    have hg := ((contDiffOn_gradient hψ isOpen_thickening).continuousOn.continuousAt hw).eventually_ne
      (show gradient (orbitMean o e Ψ) x ≠ 0 by rw [h.grad_eq_on_leaf hx]; exact h.grad_ne_on_leaf hx)
    filter_upwards [hw, hαA x hx, h₁.eventually hαs, h₂.eventually hαs, hR, hG, hg]
      with y hy hy' hs₁ hs₂ hRy hGy hgy
    exact ⟨hy, hy', hs₁, hs₂, hRy, hGy, hgy⟩
  obtain ⟨δ, hδ, hδU⟩ := (h.band.label.compact t₀ h.mem).exists_cthickening_subset_open
    isOpen_interior hsub
  have hs : thickening δ S ⊆ U :=
    (thickening_subset_cthickening δ S).trans (hδU.trans interior_subset)
  have hs' : thickening δ S ⊆ thickening r S := fun _ hx => (hs hx).1
  have hsc := hs'.trans (thickening_subset_cthickening r S)
  refine ⟨α, δ, hδ, hα, ⟨?_, hsc.trans hrV, fun _ hx => (hs hx).2.1,
    fun _ hx => (hs hx).2.2.1, fun _ hx => (hs hx).2.2.2.2.2.1⟩,
    fun x hx => ⟨hlevel x (hsc hx), orbitMean_eq_of_const h.leaf_rotates hc⟩⟩
  exact ⟨isOpen_thickening, h.unit, fun _ hx => rotatePoint_mem_thickening h.unit h.leaf_rotates hx,
    orbitMean_rotatePoint h.unit o Ψ, hψ.mono hs', fun _ hx => (hs hx).2.2.2.1,
    fun _ hx => (hs hx).2.2.2.2.1, fun _ hx => (hs hx).2.2.2.2.2.2⟩

end JoinSetting
end QS
