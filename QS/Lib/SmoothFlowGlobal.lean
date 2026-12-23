module

public import QS.Lib.SmoothFlowLocal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Real

/-! Smooth flows along a compact trajectory (general ODE theory).

* `step_flow`: continuation of a `C^n` flow on `(-δ, s + δ) × N` by a local `C^n` flow near the
  point reached at time `s`.
* `exists_flow_along n`: along a solution `γ` on `[0, T]` in `Ω` of a smooth field, there is a
  `C^n` flow on `(-δ, T + δ) × N` for a neighbourhood `N` of `γ 0` (continuous induction, by a
  supremum argument).
* `contDiffOn_of_isFlow n`: every flow of a smooth field on `(a, b) × N` with `a < 0 < b`, `N`
  open, is `C^n` there (uniqueness against the flows above; time reversal for negative times).
* `flow_smooth`: the smooth flow along a trajectory, used in `JointBoozerAtlas`. -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric Filter
open scoped Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One continuation step.** A `C^n` flow `φ` up to time `s + δ` and a local `C^n` flow `ψ`
near the points `φ (s, x)` combine to a `C^n` flow up to time `s + ε`. -/
theorem step_flow {n : ℕ} {Ω : Set E} {W : E → E} (hW1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x)
    {s δ ε : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (hε : 0 < ε) {N U : Set E}
    {φ ψ : ℝ × E → E} (hφ : IsFlow W Ω φ (-δ) (s + δ) N)
    (hφn : ContDiffOn ℝ n φ (Ioo (-δ) (s + δ) ×ˢ N))
    (hψ : IsFlow W Ω ψ (-ε) ε U) (hψn : ContDiffOn ℝ n ψ (Ioo (-ε) ε ×ˢ U)) :
    ∃ φ' : ℝ × E → E, IsFlow W Ω φ' (-δ) (s + ε) (N ∩ {x | φ (s, x) ∈ U}) ∧
      ContDiffOn ℝ n φ' (Ioo (-δ) (s + ε) ×ˢ (N ∩ {x | φ (s, x) ∈ U})) := by
  classical
  set N' := N ∩ {x | φ (s, x) ∈ U} with hN'def
  set c := max (-δ) (s - ε) with hcdef
  have hc1 : -δ ≤ c := le_max_left _ _
  have hc2 : s - ε ≤ c := le_max_right _ _
  have hcs : c < s := max_lt (by linarith) (by linarith)
  set φ' : ℝ × E → E := fun q => if q.1 ≤ s then φ q else ψ (q.1 - s, φ (s, q.2)) with hφ'def
  -- the second piece solves the equation
  have hg : ∀ x ∈ N', ∀ t, c < t → t < s + ε →
      ψ (t - s, φ (s, x)) ∈ Ω ∧
        HasDerivAt (fun t => ψ (t - s, φ (s, x))) (W (ψ (t - s, φ (s, x)))) t := by
    intro x hx t ht1 ht2
    have hts : t - s ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
    obtain ⟨hm, hd⟩ := (hψ _ hx.2).2 (t - s) hts
    exact ⟨hm, hd.comp_sub_const t s⟩
  -- agreement of the two pieces near time `s`
  have hagree : ∀ x ∈ N', ∀ t, c < t → t ≤ s → φ (t, x) = ψ (t - s, φ (s, x)) := by
    intro x hx t ht1 ht2
    have hI : t ∈ Ioo c (min (s + δ) (s + ε)) := ⟨ht1, lt_min (by linarith) (by linarith)⟩
    refine eqOn_Ioo_of_ode (f := fun t => φ (t, x)) (g := fun t => ψ (t - s, φ (s, x))) hW1
      (t₀ := s) ⟨hcs, lt_min (by linarith) (by linarith)⟩ (fun t' ht' => ?_)
      (fun t' ht' => ?_) ?_ hI
    · have ht'' : t' ∈ Ioo (-δ) (s + δ) :=
        ⟨lt_of_le_of_lt hc1 ht'.1, lt_of_lt_of_le ht'.2 (min_le_left _ _)⟩
      exact ⟨((hφ x hx.1).2 t' ht'').2, ((hφ x hx.1).2 t' ht'').1⟩
    · obtain ⟨hm, hd⟩ := hg x hx t' ht'.1 (lt_of_lt_of_le ht'.2 (min_le_right _ _))
      exact ⟨hd, hm⟩
    · simp only [sub_self, (hψ _ hx.2).1]
  have heq1 : ∀ q : ℝ × E, q.1 ≤ s → φ' q = φ q := fun q hq => by simp [φ', hq]
  have heq2 : ∀ q : ℝ × E, q.2 ∈ N' → c < q.1 → φ' q = ψ (q.1 - s, φ (s, q.2)) := by
    intro q hq hc
    by_cases h : q.1 ≤ s
    · rw [heq1 q h]
      exact hagree q.2 hq q.1 hc h
    · simp [φ', h]
  refine ⟨φ', fun x hx => ⟨?_, fun τ hτ => ?_⟩, ?_⟩
  · rw [heq1 (0, x) hs]
    exact (hφ x hx.1).1
  · rcases lt_or_ge τ s with hτs | hτs
    · have hτ' : τ ∈ Ioo (-δ) (s + δ) := ⟨hτ.1, by linarith⟩
      obtain ⟨hm, hd⟩ := (hφ x hx.1).2 τ hτ'
      have hev : (fun t => φ' (t, x)) =ᶠ[𝓝 τ] fun t => φ (t, x) :=
        Filter.eventually_of_mem (Iio_mem_nhds hτs) fun t ht => heq1 (t, x) (le_of_lt ht)
      rw [heq1 (τ, x) hτs.le]
      exact ⟨hm, hd.congr_of_eventuallyEq hev⟩
    · have hcτ : c < τ := lt_of_lt_of_le hcs hτs
      obtain ⟨hm, hd⟩ := hg x hx τ hcτ hτ.2
      have hev : (fun t => φ' (t, x)) =ᶠ[𝓝 τ] fun t => ψ (t - s, φ (s, x)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hcτ) fun t ht => heq2 (t, x) hx ht
      rw [heq2 (τ, x) hx hcτ]
      exact ⟨hm, hd.congr_of_eventuallyEq hev⟩
  · have hφs : ContDiffOn ℝ n (fun x => φ (s, x)) N := by
      refine hφn.comp (contDiff_const.prodMk contDiff_id).contDiffOn ?_
      intro x hx
      exact ⟨⟨by linarith, by linarith⟩, hx⟩
    apply contDiffOn_of_locally_contDiffOn
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rcases lt_or_ge t s with hts | hts
    · refine ⟨Iio s ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hts, trivial⟩, ?_⟩
      have hsub : Ioo (-δ) (s + ε) ×ˢ N' ∩ Iio s ×ˢ univ ⊆ Ioo (-δ) (s + δ) ×ˢ N := by
        rintro ⟨t', x'⟩ ⟨⟨ht', hx'⟩, ht'', -⟩
        exact ⟨⟨ht'.1, by simp only [mem_Iio] at ht''; linarith⟩, hx'.1⟩
      refine (hφn.mono hsub).congr fun q hq => heq1 q (le_of_lt hq.2.1)
    · have hct : c < t := lt_of_lt_of_le hcs hts
      refine ⟨Ioi c ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hct, trivial⟩, ?_⟩
      have hin : ContDiffOn ℝ n (fun q : ℝ × E => (q.1 - s, φ (s, q.2)))
          (Ioo (-δ) (s + ε) ×ˢ N' ∩ Ioi c ×ˢ univ) := by
        refine (contDiffOn_fst.sub contDiffOn_const).prodMk ?_
        exact hφs.comp contDiffOn_snd (fun q hq => hq.1.2.1)
      have hmaps : MapsTo (fun q : ℝ × E => (q.1 - s, φ (s, q.2)))
          (Ioo (-δ) (s + ε) ×ˢ N' ∩ Ioi c ×ˢ univ) (Ioo (-ε) ε ×ˢ U) := by
        rintro ⟨t', x'⟩ ⟨⟨ht', hx'⟩, ht'', -⟩
        simp only [mem_Ioi] at ht''
        exact ⟨⟨by linarith, by linarith [ht'.2]⟩, hx'.2⟩
      exact (hψn.comp hin hmaps).congr fun q hq => heq2 q hq.1.2 hq.2.1

/-- **Continuation along a trajectory**, with `C^n` regularity. -/
theorem exists_flow_along (n : ℕ) [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) {x₀ : E} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E}
    (hγ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt γ (W (γ τ)) (Icc 0 T) τ ∧ γ τ ∈ Ω)
    (h0 : γ 0 = x₀) :
    ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∃ δ > 0, ∃ φ : ℝ × E → E, IsFlow W Ω φ (-δ) (T + δ) N ∧
      ContDiffOn ℝ n φ (Ioo (-δ) (T + δ) ×ˢ N) := by
  have hW1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x := fun x hx =>
    (hW.contDiffAt (hΩ.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  set P : ℝ → Prop := fun s => ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∃ δ > 0, ∃ φ : ℝ × E → E,
    IsFlow W Ω φ (-δ) (s + δ) N ∧ ContDiffOn ℝ n φ (Ioo (-δ) (s + δ) ×ˢ N) with hPdef
  have hmono : ∀ s s', s' ≤ s → P s → P s' := by
    rintro s s' hs ⟨N, hN, hx₀, δ, hδ, φ, hφ, hφn⟩
    exact ⟨N, hN, hx₀, δ, hδ, φ, hφ.mono le_rfl (by linarith) subset_rfl,
      hφn.mono (prod_mono (Ioo_subset_Ioo_right (by linarith)) subset_rfl)⟩
  have hP0 : P 0 := by
    obtain ⟨ε, hε, r, hr, ψ, hψ, hψn⟩ :=
      exists_local_flow_contDiff n hΩ hW (h0 ▸ (hγ 0 ⟨le_rfl, hT⟩).2)
    refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, ε, hε, ψ, ?_, ?_⟩
    · simpa using hψ
    · simpa using hψn
  set S := {s | s ∈ Icc 0 T ∧ P s} with hSdef
  have hS0 : 0 ∈ S := ⟨⟨le_rfl, hT⟩, hP0⟩
  have hSbdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  set s₀ := sSup S with hs₀def
  have hs₀0 : 0 ≤ s₀ := le_csSup hSbdd hS0
  have hs₀T : s₀ ≤ T := csSup_le ⟨0, hS0⟩ (fun s hs => hs.1.2)
  obtain ⟨ε, hε, r, hr, ψ, hψ, hψn⟩ := exists_local_flow_contDiff n hΩ hW (hγ s₀ ⟨hs₀0, hs₀T⟩).2
  have hγc : ContinuousWithinAt γ (Icc 0 T) s₀ := (hγ s₀ ⟨hs₀0, hs₀T⟩).1.continuousWithinAt
  obtain ⟨η, hη, hηb⟩ := Metric.continuousWithinAt_iff.mp hγc r hr
  have hmin : 0 < min η (ε / 2) := lt_min hη (half_pos hε)
  obtain ⟨s, hsS, hs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩
    (show s₀ - min η (ε / 2) < s₀ by linarith)
  have hss₀ : s ≤ s₀ := le_csSup hSbdd hsS
  have hγs : γ s ∈ ball (γ s₀) r := by
    refine hηb hsS.1 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left η (ε / 2)]
  obtain ⟨N, hN, hx₀, δ, hδ, φ, hφ, hφn⟩ := hsS.2
  have hs0 : 0 ≤ s := hsS.1.1
  have hφγ : φ (s, x₀) = γ s := by
    have hsub : ∀ t ∈ Icc 0 s, t ∈ Ioo (-δ) (s + δ) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsT : ∀ t ∈ Icc 0 s, t ∈ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hsS.1.2⟩
    have := eqOn_Icc_of_ode hW1 (f := fun τ => φ (τ, x₀)) (g := γ) (a := 0) (b := s)
      (fun t ht => ⟨((hφ x₀ hx₀).2 t (hsub t ht)).2.hasDerivWithinAt,
        ((hφ x₀ hx₀).2 t (hsub t ht)).1⟩)
      (fun t ht => ⟨((hγ t (hsT t ht)).1).mono (Icc_subset_Icc_right hsS.1.2),
        (hγ t (hsT t ht)).2⟩)
      (by simp [(hφ x₀ hx₀).1, h0])
    exact this ⟨hs0, le_rfl⟩
  obtain ⟨φ', hφ', hφ'n⟩ := step_flow hW1 hs0 hδ hε hφ hφn hψ hψn
  have hPs : P (s + ε / 2) := by
    have hcs : ContinuousOn (fun x => φ (s, x)) N :=
      hφn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨⟨by linarith, by linarith⟩, hx⟩)
    refine ⟨N ∩ {x | φ (s, x) ∈ ball (γ s₀) r}, hcs.isOpen_inter_preimage hN isOpen_ball,
      ⟨hx₀, by simpa [hφγ] using hγs⟩, min δ (ε / 2), lt_min hδ (half_pos hε), φ',
      hφ'.mono (neg_le_neg (min_le_left _ _)) ?_ subset_rfl, hφ'n.mono ?_⟩
    · linarith [min_le_right δ (ε / 2)]
    · refine prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) ?_) subset_rfl
      linarith [min_le_right δ (ε / 2)]
  rcases le_or_gt (s + ε / 2) T with hle | hlt
  · exfalso
    have hmem : s + ε / 2 ∈ S := ⟨⟨by linarith, hle⟩, hPs⟩
    have := le_csSup hSbdd hmem
    linarith [min_le_right η (ε / 2)]
  · exact hmono _ _ hlt.le hPs

/-- A flow of a smooth field is `C^n` at points with nonnegative time. -/
theorem contDiffAt_of_isFlow_nonneg (n : ℕ) [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) {φ : ℝ × E → E} {a b : ℝ}
    {N : Set E} (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) (hφ : IsFlow W Ω φ a b N)
    {q : ℝ × E} (hq : q ∈ Ioo a b ×ˢ N) (h0 : 0 ≤ q.1) : ContDiffAt ℝ n φ q := by
  obtain ⟨t₁, x₁⟩ := q
  obtain ⟨ht₁, hx₁⟩ := hq
  simp only at h0
  have hW1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x := fun x hx =>
    (hW.contDiffAt (hΩ.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hIcc : Icc 0 t₁ ⊆ Ioo a b := fun τ hτ => ⟨hab.1.trans_le hτ.1, hτ.2.trans_lt ht₁.2⟩
  obtain ⟨N₁, hN₁, hx₁N₁, δ₁, hδ₁, φ₁, hφ₁, hφ₁n⟩ := exists_flow_along n hΩ hW h0
    (γ := fun τ => φ (τ, x₁))
    (fun τ hτ => ⟨((hφ x₁ hx₁).2 τ (hIcc hτ)).2.hasDerivWithinAt,
      ((hφ x₁ hx₁).2 τ (hIcc hτ)).1⟩) (hφ x₁ hx₁).1
  have hab₂ : (0 : ℝ) ∈ Ioo (max a (-δ₁)) (min b (t₁ + δ₁)) :=
    ⟨max_lt hab.1 (by linarith), lt_min hab.2 (by linarith)⟩
  have heq := IsFlow.eqOn hW1 hab₂
    (hφ.mono (le_max_left _ _) (min_le_left _ _) inter_subset_left)
    (hφ₁.mono (le_max_right _ _) (min_le_right _ _) inter_subset_right)
  have hnhds : Ioo (max a (-δ₁)) (min b (t₁ + δ₁)) ×ˢ (N ∩ N₁) ∈ 𝓝 (t₁, x₁) :=
    (isOpen_Ioo.prod (hN.inter hN₁)).mem_nhds
      ⟨⟨max_lt ht₁.1 (by linarith), lt_min ht₁.2 (by linarith)⟩, hx₁, hx₁N₁⟩
  have hφ₁at : ContDiffAt ℝ n φ₁ (t₁, x₁) :=
    hφ₁n.contDiffAt ((isOpen_Ioo.prod hN₁).mem_nhds ⟨⟨by linarith, by linarith⟩, hx₁N₁⟩)
  exact hφ₁at.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds heq)

/-- **Every flow of a smooth field is `C^n`** on its domain `(a, b) × N`. -/
theorem contDiffOn_of_isFlow (n : ℕ) [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) {φ : ℝ × E → E} {a b : ℝ}
    {N : Set E} (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) (hφ : IsFlow W Ω φ a b N) :
    ContDiffOn ℝ n φ (Ioo a b ×ˢ N) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rcases le_or_gt 0 q.1 with h0 | h0
  · exact contDiffAt_of_isFlow_nonneg n hΩ hW hN hab hφ hq h0
  · have h := contDiffAt_of_isFlow_nonneg n hΩ hW.neg hN (a := -b) (b := -a)
      ⟨by linarith [hab.2], by linarith [hab.1]⟩ hφ.neg_time (q := (-q.1, q.2))
      ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩ (by simp only; linarith)
    have hl : ContDiffAt ℝ n (fun q : ℝ × E => (-q.1, q.2)) q :=
      (contDiff_fst.neg.prodMk contDiff_snd).contDiffAt
    have := h.comp q hl
    simpa [Function.comp_def] using this

/-- **Smooth flow along a trajectory.** For a field `W` that is `C^∞` on an open set `Ω` of a
finite-dimensional space and a solution `γ` of `γ' = W ∘ γ` on `[0, T]` in `Ω`, the flow exists on
`(-δ, T + δ) × N` for a neighbourhood `N` of `γ 0`, stays in `Ω` and is jointly `C^∞`. -/
theorem flow_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) {x₀ : E} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → E} (hγ : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt γ (W (γ τ)) (Set.Icc 0 T) τ ∧ γ τ ∈ Ω)
    (h0 : γ 0 = x₀) :
    ∃ N ∈ 𝓝 x₀, ∃ δ > 0, ∃ φ : ℝ × E → E, ContDiffOn ℝ ∞ φ (Set.Ioo (-δ) (T + δ) ×ˢ N) ∧
      ∀ x ∈ N, φ (0, x) = x ∧ ∀ τ ∈ Set.Ioo (-δ) (T + δ),
        φ (τ, x) ∈ Ω ∧ HasDerivAt (fun τ => φ (τ, x)) (W (φ (τ, x))) τ := by
  obtain ⟨N, hN, hx₀, δ, hδ, φ, hφ, -⟩ := exists_flow_along 0 hΩ hW hT hγ h0
  refine ⟨N, hN.mem_nhds hx₀, δ, hδ, φ, ?_, hφ⟩
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_of_isFlow n hΩ hW hN ⟨by linarith, by linarith⟩ hφ

end QS.SmoothFlow
