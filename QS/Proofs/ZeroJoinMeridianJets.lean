module

public import QS.Proofs.ZeroJoinMeridianErrors
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The reference and the solution have the same ambient jets on the join.
This follows directly from the estimates at the common boundary. -/

public section

namespace QS.Meridian

open Set Filter Topology
open scoped ContDiff

variable {U : Set E3} {D : ℝ → Set E3} {F : ℝ → ℝ} {f : Meridian}
  {v B : E3 → E3} {Ψ H : E3 → ℝ} {x : E3}

theorem Order.eq_zero {E : Type} [NormedAddCommGroup E] {g : E3 → E} {a : ℝ}
    (hg : Order D F a g) (ha : 0 < a) (hf : Rapid F)
    (hx : ∀ᶠ ε in 𝓝[>] (0:ℝ), x ∈ D ε) : g x = 0 := by
  have hp : 0 < a/2 := by positivity
  obtain ⟨L, hL, hl⟩ := hg _ hp (by linarith)
  have ht : Tendsto (fun ε : ℝ => L * (ε / 4)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ => L * (ε / 4)) 0 := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0)
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [hx, hl, hf.toInterpolation.mesh hp] with ε hx' h₁ h₂
  exact (h₁ _ hx').trans (mul_le_mul_of_nonneg_left h₂ hL)

theorem Estimates.joining_jets (he : Estimates f D F v B Ψ H) (hr : f.Regular U)
    (hB : ContDiffOn ℝ ∞ B U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (hxU : x ∈ U)
    (hx : ∀ᶠ ε in 𝓝[>] (0:ℝ), x ∈ D ε) (j : ℕ) :
    iteratedFDeriv ℝ j Ψ x = iteratedFDeriv ℝ j f.ψ x ∧
    iteratedFDeriv ℝ j B x = iteratedFDeriv ℝ j f.star x ∧
    iteratedFDeriv ℝ j H x = 0 := by
  have hu := hr.isOpen.mem_nhds hxU
  have h₁ := (he.primitive j).eq_zero one_pos he.rapid hx
  have h₂ := (he.field j).eq_zero one_pos he.rapid hx
  rw [iteratedFDeriv_sub_apply ((hΨ.contDiffAt hu).of_le (by simp))
    ((hr.smooth.contDiffAt hu).of_le (by simp)), sub_eq_zero] at h₁
  rw [iteratedFDeriv_sub_apply ((hB.contDiffAt hu).of_le (by simp))
    ((hr.smooth_star.contDiffAt hu).of_le (by simp)), sub_eq_zero] at h₂
  exact ⟨h₁, h₂, (he.defect j).eq_zero one_pos he.rapid hx⟩

end QS.Meridian

namespace QS.JoinSetting

open Set Filter Metric Topology Meridian

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ c r τ : ℝ}
  {U : Set E3} {α : ℝ → ℝ}

theorem meridian_jets (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    (hc : ∀ x ∈ leaf V s t₀, Ψ x = c)
    (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A)
    (hs : Slabs (leaf V s t₀) (cthickening r (leaf V s t₀)) U
      (joinSlab (leaf V s t₀) o e Ψ c r τ))
    {x : E3} (hx : x ∈ leaf V s t₀) (j : ℕ) :
    iteratedFDeriv ℝ j Ψ x = iteratedFDeriv ℝ j (orbitMean o e Ψ) x ∧
    iteratedFDeriv ℝ j B x = iteratedFDeriv ℝ j (Meridian.reference o e Ψ α).star x ∧
    iteratedFDeriv ℝ j (currentDefect B Φ) x = 0 := by
  have he := h.estimates_of_slabs ha hs fun _ _ hy => rotatePoint_mem_joinSlab h.unit h.leaf_rotates hy
  have hC := self_subset_cthickening (δ := r) (leaf V s t₀) hx
  refine he.joining_jets ha.regular (h.band.equilibrium.field_smooth.mono ha.subset)
    (h.action.primitive.smooth.mono ha.subset) (hs.inside hC) ?_ j
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine ⟨hC, ?_⟩
  rw [orbitMean_eq_of_const h.leaf_rotates hc hx, sub_self, mul_zero]
  exact ⟨le_rfl, hε.le⟩

end QS.JoinSetting
