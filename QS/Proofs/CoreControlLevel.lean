module

public import QS.Proofs.CoreControlMeridian
import QS.Proofs.CoreActionImplicit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-! Each level `g = t`, `0 < t < b`, of a star-shaped axisymmetric primitive is a
smooth curve `α ↦ (1 + ρ(α) cos α, ρ(α) sin α)` in the meridian variables (`IsLevelRadius`,
`Axi.isLevelRadius`). Along each ray `g` increases strictly from `0` (`IsStar`) to at least `b`
at radius `r` (`IsBoundary`), so the level meets the ray once, at `ρ(α) ∈ (0, r)`; `ρ` is smooth
by the implicit function theorem (`CoreAction.exists_implicit_root`) and uniqueness. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample
open scoped ContDiff Topology

noncomputable section

/-- A smooth periodic polar radius of the level `g = t` about `(1, 0)`, unique in `(0, r)`. -/
structure IsLevelRadius (A : Axi) (r t : ℝ) (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  periodic : Function.Periodic ρ (2 * π)
  pos : ∀ α, 0 < ρ α
  lt : ∀ α, ρ α < r
  level : ∀ α, A.g (1 + ρ α * cos α) (ρ α * sin α) = t
  unique : ∀ α s, 0 < s → s < r → A.g (1 + s * cos α) (s * sin α) = t → s = ρ α

namespace Axi

variable {A : Axi} {r b t : ℝ}

/-- The polar radius of the level `t` in direction `α`. -/
def levelRadius (A : Axi) (r t α : ℝ) : ℝ :=
  Classical.epsilon fun s => s ∈ Set.Ioo 0 r ∧ A.g (1 + s * cos α) (s * sin α) = t

theorem one_add_mul_cos_pos (hr : r ^ 2 < 1) {s α : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    0 < 1 + s * cos α := by
  have hs2 : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs hsr 2
  have h1 : (s * cos α) ^ 2 ≤ r ^ 2 := by
    have := cos_sq_le_one α
    rw [mul_pow]
    nlinarith [sq_nonneg s]
  exact one_add_pos_of_sq_le hr h1

theorem exists_level_ray (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hbd : A.IsBoundary r b) (ht : t ∈ Set.Ioo 0 b) (α : ℝ) :
    ∃ s, s ∈ Set.Ioo 0 r ∧ A.g (1 + s * cos α) (s * sin α) = t := by
  have hpos : ∀ s ∈ Set.Icc 0 r, 0 < 1 + s * cos α := fun s hs =>
    one_add_mul_cos_pos hr hs.1 hs.2
  have hcont := continuousOn_ray (z := sin α) hA hpos
  have h0 : A.g (1 + 0 * cos α) (0 * sin α) = 0 := by simpa using g_one_zero hc0
  have h1 : b ≤ A.g (1 + r * cos α) (r * sin α) :=
    hbd _ _ (by linear_combination r ^ 2 * sin_sq_add_cos_sq α)
  have hmem : t ∈ Set.Ioo (A.g (1 + 0 * cos α) (0 * sin α)) (A.g (1 + r * cos α) (r * sin α)) :=
    ⟨by rw [h0]; exact ht.1, by linarith [ht.2]⟩
  obtain ⟨s, hs, hst⟩ := intermediate_value_Ioo hr0.le hcont hmem
  exact ⟨s, hs, hst⟩

theorem strictMonoOn_polar (hA : A.Good) (hr : r ^ 2 < 1) (hstar : A.IsStar r) (α : ℝ) :
    StrictMonoOn (fun s => A.g (1 + s * cos α) (s * sin α)) (Set.Icc 0 r) :=
  strictMonoOn_ray hA hr hstar (by nlinarith [sin_sq_add_cos_sq α])
    (by nlinarith [sin_sq_add_cos_sq α])

theorem levelRadius_spec (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hbd : A.IsBoundary r b) (ht : t ∈ Set.Ioo 0 b) (α : ℝ) :
    A.levelRadius r t α ∈ Set.Ioo 0 r ∧
      A.g (1 + A.levelRadius r t α * cos α) (A.levelRadius r t α * sin α) = t :=
  Classical.epsilon_spec (exists_level_ray hA hc0 hr0 hr hbd ht α)

theorem levelRadius_unique (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hstar : A.IsStar r) (hbd : A.IsBoundary r b) (ht : t ∈ Set.Ioo 0 b) (α s : ℝ) (hs : 0 < s)
    (hsr : s < r) (hst : A.g (1 + s * cos α) (s * sin α) = t) : s = A.levelRadius r t α := by
  obtain ⟨hmem, hroot⟩ := levelRadius_spec hA hc0 hr0 hr hbd ht α
  exact (strictMonoOn_polar hA hr hstar α).injOn ⟨hs.le, hsr.le⟩ ⟨hmem.1.le, hmem.2.le⟩
    (hst.trans hroot.symm)

theorem contDiffAt_levelRadius (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hstar : A.IsStar r) (hbd : A.IsBoundary r b) (ht : t ∈ Set.Ioo 0 b) (α₀ : ℝ) :
    ContDiffAt ℝ ∞ (A.levelRadius r t) α₀ := by
  set O : Set (ℝ × ℝ) := {p | 0 < p.2} ∩ {p | p.2 < r} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  set f : ℝ × ℝ → ℝ := fun p => A.g (1 + p.2 * cos p.1) (p.2 * sin p.1) - t with hfdef
  have hf : ContDiffOn ℝ ∞ f O := by
    have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((1 + p.2 * cos p.1, p.2 * sin p.1) : ℝ × ℝ)) := by
      fun_prop
    have := (contDiffOn_g hA).comp hm.contDiffOn
      (s := O) fun p hp => one_add_mul_cos_pos hr hp.1.le hp.2.le
    exact this.sub contDiffOn_const
  obtain ⟨hmem, hroot⟩ := levelRadius_spec hA hc0 hr0 hr hbd ht α₀
  set s₀ := A.levelRadius r t α₀ with hs₀
  have hu : (α₀, s₀) ∈ O := ⟨hmem.1, hmem.2⟩
  have h0 : f (α₀, s₀) = 0 := by simp only [hfdef]; rw [hroot]; ring
  have hd : 0 < fderiv ℝ f (α₀, s₀) (0, 1) := by
    have hdiff : DifferentiableAt ℝ f (α₀, s₀) :=
      (hf.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)
    have hray := (hasDerivAt_ray (u := cos α₀) (z := sin α₀) hA
      (one_add_mul_cos_pos (α := α₀) hr hmem.1.le hmem.2.le)).sub_const t
    rw [CoreAction.fderiv_apply_zero_one hdiff hray]
    have hsq : (s₀ * cos α₀) ^ 2 + (s₀ * sin α₀) ^ 2 = s₀ ^ 2 := by
      linear_combination s₀ ^ 2 * sin_sq_add_cos_sq α₀
    have h := hstar (s₀ * cos α₀) (s₀ * sin α₀) (by rw [hsq]; exact pow_pos hmem.1 2)
      (by rw [hsq]; exact pow_le_pow_left₀ hmem.1.le hmem.2.le 2)
    have : 0 < s₀ * (cos α₀ * A.Pv (1 + s₀ * cos α₀) (s₀ * sin α₀) +
        sin α₀ * A.Zv (1 + s₀ * cos α₀) (s₀ * sin α₀)) := by linarith
    exact pos_of_mul_pos_right this hmem.1.le
  obtain ⟨ε, hε, W, hW, hαW, τ, hτ, hτ0, hτW, hbox⟩ :=
    CoreAction.exists_implicit_root hO hf hu h0 hd
  have heq : ∀ α ∈ W, A.levelRadius r t α = τ α := fun α hα => by
    obtain ⟨h1, h2, -⟩ := hτW α hα
    have hO' := hbox α hα (τ α) h1
    have h2' : A.g (1 + τ α * cos α) (τ α * sin α) = t := by
      simp only [hfdef] at h2; linarith
    exact (levelRadius_unique hA hc0 hr0 hr hstar hbd ht α (τ α) hO'.1 hO'.2 h2').symm
  exact (hτ.contDiffAt (hW.mem_nhds hαW)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hW.mem_nhds hαW) heq)

/-- **The level radius.** -/
theorem isLevelRadius (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hstar : A.IsStar r) (hbd : A.IsBoundary r b) (ht : t ∈ Set.Ioo 0 b) :
    IsLevelRadius A r t (A.levelRadius r t) where
  smooth := contDiff_iff_contDiffAt.2 fun α =>
    contDiffAt_levelRadius hA hc0 hr0 hr hstar hbd ht α
  periodic := fun α => by simp only [levelRadius, cos_add_two_pi, sin_add_two_pi]
  pos := fun α => (levelRadius_spec hA hc0 hr0 hr hbd ht α).1.1
  lt := fun α => (levelRadius_spec hA hc0 hr0 hr hbd ht α).1.2
  level := fun α => (levelRadius_spec hA hc0 hr0 hr hbd ht α).2
  unique := levelRadius_unique hA hc0 hr0 hr hstar hbd ht

end Axi

end

end QS.CoreExample
