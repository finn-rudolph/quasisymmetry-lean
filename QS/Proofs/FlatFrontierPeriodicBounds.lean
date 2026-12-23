module

public import QS.Proofs.FlatFrontierAnglePeriod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniformity of the nonvanishing coefficient and of derivatives
in a sufficiently small periodic collar. -/

public section

namespace QS.FrontierStrip

open Set Filter Topology
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ε L : ℝ} {f : Plane → F}

theorem SmoothPeriod.reduce (h : SmoothPeriod ε L f) (hL : 0 < L)
    {x : ℝ} (hx : x ∈ Icc 0 ε) (m : ℝ) :
    ∃ b ∈ Icc 0 L, f (x,m) = f (x,b) := by
  have hp : Function.Periodic (fun b => f (x,b)) L := by
    intro b
    simpa using h.step (x,b) hx
  obtain ⟨b,hb,he⟩ := hp.exists_mem_Ico₀ hL m
  exact ⟨b,Ico_subset_Icc_self hb,he⟩

theorem SmoothPeriod.bound_one (h : SmoothPeriod ε L f) (hL : 0 < L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ Icc 0 ε, ∀ m : ℝ, ‖f (x,m)‖ ≤ K := by
  have hc : ContinuousOn f (Icc 0 ε ×ˢ Icc 0 L) :=
    fun y hy => (h.smooth y hy.1).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 K,le_max_left _ _,fun x hx m => ?_⟩
  obtain ⟨b,hb,he⟩ := h.reduce hL hx m
  rw [he]
  exact (hK _ ⟨hx,hb⟩).trans (le_max_right _ _)

theorem shrink {p : Plane → Prop} (hp : ∀ m ∈ Icc 0 L, ∀ᶠ y in 𝓝 ((0:ℝ),m), p y) :
    ∃ δ > 0, ∀ x ∈ Icc 0 δ, ∀ m ∈ Icc 0 L, p (x,m) := by
  have hs : ({0} : Set ℝ) ×ˢ Icc 0 L ⊆ interior {y | p y} := by
    rintro ⟨x,m⟩ ⟨hx,hm⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (hp m hm)
  obtain ⟨U,V,ho,_,hU,hV,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hU rfl))
  refine ⟨δ/2,half_pos hδ,fun x hx m hm => interior_subset (h ⟨hd ?_,hV hm⟩)⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self hδ)

theorem SmoothPeriod.lower {g : Plane → ℝ} (h : SmoothPeriod ε L g) (hL : 0 < L)
    (hε : 0 < ε) (h0 : ∀ m, g (0,m) ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ η ∈ Ioc 0 ε, ∀ x ∈ Icc 0 η, ∀ m : ℝ, 1 ≤ K * |g (x,m)| := by
  obtain ⟨δ,hδ,hh⟩ := shrink (L := L) (p := fun y => g y ≠ 0) fun m _ =>
    (h.smooth (0,m) ⟨le_rfl,hε.le⟩).continuousAt.eventually_ne (h0 m)
  have he {x} (hx : x ∈ Icc 0 (min ε δ)) : x ∈ Icc 0 ε :=
    ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  have hne {x} (hx : x ∈ Icc 0 (min ε δ)) (m : ℝ) : g (x,m) ≠ 0 := by
    obtain ⟨b,hb,hb'⟩ := h.reduce hL (he hx) m
    rw [hb']
    exact hh x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩ b hb
  have hi : SmoothPeriod (min ε δ) L (fun y => (g y)⁻¹) :=
    ⟨fun y hy => (h.smooth _ (he hy)).inv (hne hy y.2),
      fun y hy => congrArg (·⁻¹) (h.step _ (he hy))⟩
  obtain ⟨K,hK,hb⟩ := hi.bound_one hL
  refine ⟨K,hK,min ε δ,⟨lt_min hε hδ,min_le_left _ _⟩,fun x hx m => ?_⟩
  have hu := hb x hx m
  rw [norm_inv,Real.norm_eq_abs,← one_div,div_le_iff₀ (abs_pos.mpr (hne hx m))] at hu
  exact hu

end QS.FrontierStrip
