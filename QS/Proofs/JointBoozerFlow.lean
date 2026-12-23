module

public import QS.Proofs.JointBoozerChange
import QS.Lib.SmoothFlowGlobal
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Flows of the frame fields (`statements/JointBoozerAtlas.md`, part 1).

* `flow_smooth` gives the ODE result for the local smooth family. Along a trajectory over a
  compact time interval, the flow of a smooth field exists on a neighbourhood of the initial
  point, for a slightly longer time, and is jointly smooth. The general proof is
  `QS.SmoothFlow.flow_smooth` in `QS.Lib.SmoothFlowGlobal`.
* `eq_of_ode` is uniqueness on `[0, 1]` for a `C¹` field without any global Lipschitz bound
  (the two trajectories have compact images).
* `contDiffOn_frameVec`: the field `(a, x) ↦ (0, W_a x)` on `ℝ² × E3`, whose flow carries all
  the leaf flows at once, is smooth on `ℝ² × V`. -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff Topology

/-- Smooth dependence of a flow on the initial point, along a given trajectory over `[0, T]`
(proved in `QS/Lib/SmoothFlowGlobal.lean`). -/
theorem flow_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) {x₀ : E} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → E} (hγ : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt γ (W (γ τ)) (Set.Icc 0 T) τ ∧ γ τ ∈ Ω)
    (h0 : γ 0 = x₀) :
    ∃ N ∈ 𝓝 x₀, ∃ δ > 0, ∃ φ : ℝ × E → E, ContDiffOn ℝ ∞ φ (Set.Ioo (-δ) (T + δ) ×ˢ N) ∧
      ∀ x ∈ N, φ (0, x) = x ∧ ∀ τ ∈ Set.Ioo (-δ) (T + δ),
        φ (τ, x) ∈ Ω ∧ HasDerivAt (fun τ => φ (τ, x)) (W (φ (τ, x))) τ :=
  QS.SmoothFlow.flow_smooth hΩ hW hT hγ h0

/-- Uniqueness on `[0, 1]` for a field that is `C¹` on an open set containing both
trajectories. -/
theorem eq_of_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    {W : E → E} (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {f g : ℝ → E}
    (hf : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (W (f τ)) τ ∧ f τ ∈ Ω)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (W (g τ)) τ ∧ g τ ∈ Ω) (h0 : f 0 = g 0) :
    f 1 = g 1 := by
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    fun τ hτ => (hf τ hτ).1.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Set.Icc 0 1) :=
    fun τ hτ => (hg τ hτ).1.continuousAt.continuousWithinAt
  set K := f '' Set.Icc 0 1 ∪ g '' Set.Icc 0 1
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hfc).union (isCompact_Icc.image_of_continuousOn hgc)
  have hKΩ : K ⊆ Ω := by
    rintro _ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact (hf τ hτ).2
    · exact (hg τ hτ).2
  have hloc : LocallyLipschitzOn K W := by
    intro x hx
    obtain ⟨L, t, ht, hL⟩ := (hW x (hKΩ hx)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => K) (K := L)
    (a := 0) (b := 1) (fun _ _ => hL) hfc
    (fun τ hτ => (hf τ (Set.Ico_subset_Icc_self hτ)).1.hasDerivWithinAt)
    (fun τ hτ => Or.inl ⟨τ, Set.Ico_subset_Icc_self hτ, rfl⟩) hgc
    (fun τ hτ => (hg τ (Set.Ico_subset_Icc_self hτ)).1.hasDerivWithinAt)
    (fun τ hτ => Or.inr ⟨τ, Set.Ico_subset_Icc_self hτ, rfl⟩) h0
  exact this ⟨zero_le_one, le_rfl⟩

/-- The frame field with its two values as variables. -/
noncomputable def frameVec (B : E3 → E3) (s : E3 → ℝ) (q : (ℝ × ℝ) × E3) : (ℝ × ℝ) × E3 :=
  (0, frameField B s q.1.1 q.1.2 q.2)

theorem contDiffAt_frameVec {B : E3 → E3} {s : E3 → ℝ} {q : (ℝ × ℝ) × E3} {n : WithTop ℕ∞}
    (hB : ContDiffAt ℝ n B q.2) (hs : ContDiffAt ℝ (n + 1) s q.2) (hB0 : B q.2 ≠ 0) :
    ContDiffAt ℝ n (frameVec B s) q := by
  unfold frameVec frameField
  refine contDiffAt_const.prodMk ?_
  have hB' : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E3 => B q.2) q := hB.comp q contDiffAt_snd
  have hG : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E3 => gradient s q.2) q :=
    (contDiffAt_gradient hs).comp q contDiffAt_snd
  have hN : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E3 => ‖B q.2‖ ^ 2) q := hB'.norm_sq ℝ
  have hNi : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E3 => (‖B q.2‖ ^ 2)⁻¹) q :=
    hN.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hB0))
  have h1 : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E3 => q.1.1 • B q.2) q :=
    (contDiffAt_fst.comp q contDiffAt_fst).smul hB'
  have h2 : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E3 => q.1.2 • cross (gradient s q.2) (B q.2)) q :=
    (contDiffAt_snd.comp q contDiffAt_fst).smul (contDiffAt_cross hG hB')
  exact hNi.smul (h1.add h2)

theorem FrameHyp.contDiffOn_frameVec {V : Set E3} {B : E3 → E3} {s : E3 → ℝ}
    (hF : FrameHyp V B s) : ContDiffOn ℝ ∞ (frameVec B s) (Set.univ ×ˢ V) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_frameVec (hF.contDiffAt_field hq.2) (hF.contDiffAt_label hq.2)
    (hF.nonzero _ hq.2)

theorem FrameHyp.contDiffAt_frameVec {V : Set E3} {B : E3 → E3} {s : E3 → ℝ}
    (hF : FrameHyp V B s) {q : (ℝ × ℝ) × E3} (hq : q.2 ∈ V) : ContDiffAt ℝ 1 (frameVec B s) q :=
  (hF.contDiffOn_frameVec.contDiffAt
    ((isOpen_univ.prod hF.isOpen).mem_nhds ⟨trivial, hq⟩)).of_le (WithTop.coe_le_coe.2 le_top)

end QS.JointBoozer
