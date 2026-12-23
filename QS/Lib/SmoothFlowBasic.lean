module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! Flows of an autonomous vector field `W : E → E` on an open set `Ω`.

* `IsFlow W Ω ψ a b N`: for every `x ∈ N`, `τ ↦ ψ (τ, x)` starts at `x`, stays in `Ω` and solves
  `ẏ = W y` on the open interval `(a, b)`.
* `eqOn_Ioo_of_ode`, `eqOn_Icc_of_ode`: uniqueness for a field that is `C¹` near the
  trajectories, without any global Lipschitz bound.
* `exists_local_flow`: a continuous local flow near a point (Picard–Lindelöf, keeping the
  values in a ball inside `Ω`).
* `IsFlow.neg_time`: time reversal. -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ψ` is a flow of `W` in `Ω` for times in `(a, b)` and initial points in `N`. -/
def IsFlow (W : E → E) (Ω : Set E) (ψ : ℝ × E → E) (a b : ℝ) (N : Set E) : Prop :=
  ∀ x ∈ N, ψ (0, x) = x ∧ ∀ τ ∈ Ioo a b, ψ (τ, x) ∈ Ω ∧
    HasDerivAt (fun τ => ψ (τ, x)) (W (ψ (τ, x))) τ

theorem IsFlow.mono {W : E → E} {Ω : Set E} {ψ : ℝ × E → E} {a b a' b' : ℝ} {N N' : Set E}
    (h : IsFlow W Ω ψ a b N) (ha : a ≤ a') (hb : b' ≤ b) (hN : N' ⊆ N) :
    IsFlow W Ω ψ a' b' N' :=
  fun x hx => ⟨(h x (hN hx)).1, fun τ hτ => (h x (hN hx)).2 τ ⟨ha.trans_lt hτ.1, hτ.2.trans_le hb⟩⟩

/-- A field that is `C¹` at every point of `Ω` is Lipschitz on every compact subset of `Ω`. -/
theorem exists_lipschitzOnWith_of_compact {Ω : Set E} {W : E → E}
    (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L, LipschitzOnWith L W K := by
  have hloc : LocallyLipschitzOn K W := by
    intro x hx
    obtain ⟨L, t, ht, hL⟩ := (hW x (hKΩ hx)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  exact hloc.exists_lipschitzOnWith_of_compact hK

/-- Uniqueness on a closed interval, from the left end point. -/
theorem eqOn_Icc_of_ode {Ω : Set E} {W : E → E} (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {f g : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (W (f t)) (Icc a b) t ∧ f t ∈ Ω)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (W (g t)) (Icc a b) t ∧ g t ∈ Ω)
    (h0 : f a = g a) : EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).1.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).1.continuousWithinAt
  set K := f '' Icc a b ∪ g '' Icc a b
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hfc).union (isCompact_Icc.image_of_continuousOn hgc)
  have hKΩ : K ⊆ Ω := by
    rintro _ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact (hf τ hτ).2
    · exact (hg τ hτ).2
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_compact hW hK hKΩ
  have hmem : ∀ t ∈ Ico a b, Icc a b ∈ 𝓝[Ici t] t := fun t ht =>
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => K) (K := L)
    (fun _ _ => hL) hfc
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin (hmem t ht))
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hgc
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin (hmem t ht))
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h0

/-- Uniqueness on an open interval, from any interior point. -/
theorem eqOn_Ioo_of_ode {Ω : Set E} {W : E → E} (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {f g : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (W (f t)) t ∧ f t ∈ Ω)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (W (g t)) t ∧ g t ∈ Ω)
    (h0 : f t₀ = g t₀) : EqOn f g (Ioo a b) := by
  intro t ht
  have h1 : a < min t t₀ := lt_min ht.1 ht₀.1
  have h2 : max t t₀ < b := max_lt ht.2 ht₀.2
  have h3 : min t t₀ ≤ t := min_le_left _ _
  have h4 : min t t₀ ≤ t₀ := min_le_right _ _
  have h5 : t ≤ max t t₀ := le_max_left _ _
  have h6 : t₀ ≤ max t t₀ := le_max_right _ _
  have hsub : Icc ((a + min t t₀) / 2) ((b + max t t₀) / 2) ⊆ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfc : ContinuousOn f (Icc ((a + min t t₀) / 2) ((b + max t t₀) / 2)) := fun s hs =>
    (hf s (hsub hs)).1.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc ((a + min t t₀) / 2) ((b + max t t₀) / 2)) := fun s hs =>
    (hg s (hsub hs)).1.continuousAt.continuousWithinAt
  set K := f '' Icc ((a + min t t₀) / 2) ((b + max t t₀) / 2) ∪
    g '' Icc ((a + min t t₀) / 2) ((b + max t t₀) / 2)
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hfc).union (isCompact_Icc.image_of_continuousOn hgc)
  have hKΩ : K ⊆ Ω := by
    rintro _ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact (hf τ (hsub hτ)).2
    · exact (hg τ (hsub hτ)).2
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_compact hW hK hKΩ
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => W) (s := fun _ => K) (K := L)
    (fun _ _ => hL) (t₀ := t₀) ⟨by linarith, by linarith⟩ hfc
    (fun s hs => (hf s (hsub (Ioo_subset_Icc_self hs))).1)
    (fun s hs => Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩) hgc
    (fun s hs => (hg s (hsub (Ioo_subset_Icc_self hs))).1)
    (fun s hs => Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩) h0
    ⟨by linarith, by linarith⟩

/-- Two flows on a common domain agree there. -/
theorem IsFlow.eqOn {Ω : Set E} {W : E → E} (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {ψ φ : ℝ × E → E} {a b : ℝ} (hab : (0 : ℝ) ∈ Ioo a b) {N : Set E}
    (hψ : IsFlow W Ω ψ a b N) (hφ : IsFlow W Ω φ a b N) : EqOn ψ φ (Ioo a b ×ˢ N) := by
  rintro ⟨τ, x⟩ ⟨hτ, hx⟩
  exact eqOn_Ioo_of_ode (f := fun τ => ψ (τ, x)) (g := fun τ => φ (τ, x)) hW hab
    (fun t ht => ⟨((hψ x hx).2 t ht).2, ((hψ x hx).2 t ht).1⟩)
    (fun t ht => ⟨((hφ x hx).2 t ht).2, ((hφ x hx).2 t ht).1⟩)
    (by simp only [(hψ x hx).1, (hφ x hx).1]) hτ

/-- Time reversal: `(τ, x) ↦ ψ (-τ, x)` is a flow of `-W`. -/
theorem IsFlow.neg_time {W : E → E} {Ω : Set E} {ψ : ℝ × E → E} {a b : ℝ} {N : Set E}
    (h : IsFlow W Ω ψ a b N) : IsFlow (-W) Ω (fun q => ψ (-q.1, q.2)) (-b) (-a) N := by
  intro x hx
  refine ⟨by simpa using (h x hx).1, fun τ hτ => ?_⟩
  have hτ' : -τ ∈ Ioo a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨hm, hd⟩ := (h x hx).2 (-τ) hτ'
  refine ⟨hm, ?_⟩
  have := hd.scomp τ (hasDerivAt_neg τ)
  simpa [Function.comp_def] using this

/-- **Local existence** (Picard–Lindelöf): near a point `p ∈ Ω` where `W` is `C¹`, there is a
continuous flow for a short time, with values in `Ω`. -/
theorem exists_local_flow [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E}
    {p : E} (hp : p ∈ Ω) (hW : ContDiffAt ℝ 1 W p) :
    ∃ ε > 0, ∃ r > 0, ∃ ψ : ℝ × E → E, IsFlow W Ω ψ (-ε) ε (ball p r) ∧
      ContinuousOn ψ (Ioo (-ε) ε ×ˢ ball p r) := by
  classical
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hW
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
  set a' : ℝ≥0 := min a ⟨ρ / 2, by positivity⟩
  have ha'pos : (0 : ℝ) < a' := by
    have hr0 : (0 : ℝ) < r := hr
    have : (0 : ℝ) < a := by
      have := (hpl 0).mul_max_le
      have h1 : (0 : ℝ) ≤ L * max ((0 + ε) - 0) (0 - (0 - ε)) :=
        mul_nonneg L.2 (le_max_of_le_left (by linarith))
      linarith
    simp only [a']
    exact lt_min this (by positivity)
  set r' : ℝ≥0 := a' / 2
  have hr' : r' < a' := by
    simp only [r']
    exact NNReal.half_lt_self (by exact_mod_cast ha'pos.ne')
  obtain ⟨ε', hε', hpl'⟩ := (hpl 0).exists_shrink_radius hε (min_le_left _ _) hr'
  have ha'Ω : closedBall p a' ⊆ Ω := by
    refine (closedBall_subset_ball ?_).trans hρΩ
    simp only [a']
    exact (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hfix (x : E) (hx : x ∈ closedBall p r') := ODE.FunSpace.exists_isFixedPt_next hpl' hx
  choose α hα using hfix
  set β : E → ℝ → E := fun x => if hx : x ∈ closedBall p r' then (α x hx).compProj else fun _ => x
    with hβ
  have hβ0 : ∀ x ∈ closedBall p r', β x 0 = x := by
    intro x hx
    simp only [hβ, hx, ↓reduceDIte]
    have :=ODE.FunSpace.compProj_val (α := α x hx) (t := ⟨0, by simp [hε'.le]⟩)
    rw [this, ← hα x hx, ODE.FunSpace.next_apply₀]
  have hβd : ∀ x ∈ closedBall p r', ∀ t ∈ Icc (0 - ε') (0 + ε'),
      HasDerivWithinAt (β x) (W (β x t)) (Icc (0 - ε') (0 + ε')) t := by
    intro x hx t ht
    simp only [hβ, hx, ↓reduceDIte]
    rw [ODE.FunSpace.compProj_apply]
    apply ODE.hasDerivWithinAt_picard_Icc (⟨0, by simp [hε'.le]⟩ : Icc (0 - ε') (0 + ε')).2
      hpl'.continuousOn_uncurry (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hpl'.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα x hx]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hβmem : ∀ x ∈ closedBall p r', ∀ t, β x t ∈ closedBall p a' := by
    intro x hx t
    simp only [hβ, hx, ↓reduceDIte]
    exact (α x hx).compProj_mem_closedBall hpl'.mul_max_le
  have hβlip : ∃ L' : ℝ≥0, ∀ t ∈ Icc (0 - ε') (0 + ε'),
      LipschitzOnWith L' (β · t) (closedBall p r') := by
    obtain ⟨L', h⟩ := ODE.FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hpl'
    refine ⟨L', fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp only [hβ, hx, hy, ↓reduceDIte]
    rw [ODE.FunSpace.compProj_apply, ODE.FunSpace.compProj_apply,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply, ← ODE.FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc (0 - ε') (0 + ε')) := ⟨⟨0, by simp [hε'.le]⟩⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
  obtain ⟨L', hL'⟩ := hβlip
  have hcont : ContinuousOn (fun q : E × ℝ => β q.1 q.2) (closedBall p r' ×ˢ Icc (0 - ε') (0 + ε')) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ L'
      (fun x hx => fun t ht => (hβd x hx t ht).continuousWithinAt) hL'
  have hr'pos : (0 : ℝ) < r' := by
    simp only [r', NNReal.coe_div]
    push_cast
    linarith
  refine ⟨ε', hε', r', hr'pos, fun q => β q.2 q.1, fun x hx => ?_, ?_⟩
  · have hx' : x ∈ closedBall p r' := ball_subset_closedBall hx
    refine ⟨hβ0 x hx', fun τ hτ => ⟨ha'Ω (hβmem x hx' τ), ?_⟩⟩
    have hτ' : τ ∈ Icc (0 - ε') (0 + ε') := by
      simp only [zero_sub, zero_add]; exact Ioo_subset_Icc_self hτ
    have hIcc : Icc (0 - ε') (0 + ε') ∈ 𝓝 τ := by
      simp only [zero_sub, zero_add]; exact Icc_mem_nhds hτ.1 hτ.2
    exact (hβd x hx' τ hτ').hasDerivAt hIcc
  · refine hcont.comp continuous_swap.continuousOn ?_
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    refine ⟨ball_subset_closedBall hx, ?_⟩
    simp only [zero_sub, zero_add]
    exact Ioo_subset_Icc_self hτ

end QS.SmoothFlow
