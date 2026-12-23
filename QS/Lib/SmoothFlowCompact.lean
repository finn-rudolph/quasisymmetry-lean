module

public import QS.Lib.SmoothFlowProps
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Compactness.Compact

/-! A flow for a uniform time near a compact set, and two facts on the derivative of a
flow in the initial point.

* `exists_isFlow_of_compact`: a flow of a `C¹` field on a neighbourhood of a compact subset of
  `Ω`, for times in `(-ε, ε)` (finite cover by the local flows of `exists_local_flow`; a flow is
  a condition on each initial point separately, so the local flows need not be glued).
* `exists_tube`: for smaller times the flow keeps the compact set inside the neighbourhood.
* `injective_fderiv_of_isFlow`: `D_x φ(τ, x)` is injective where `φ(τ, x)` lies in the domain
  of initial points (left inverse `φ(-τ, ·)`, group law).
* `fderiv_flow_field`: `D_x φ(τ, x)(W x) = W (φ(τ, x))`. -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric Filter
open scoped Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A flow near a compact set** for a uniform time. -/
theorem exists_isFlow_of_compact [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E}
    (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε > 0, ∃ N : Set E, IsOpen N ∧ K ⊆ N ∧ ∃ φ : ℝ × E → E, IsFlow W Ω φ (-ε) ε N := by
  classical
  refine hK.induction_on
    (p := fun S => ∃ ε > 0, ∃ N : Set E, IsOpen N ∧ S ⊆ N ∧ ∃ φ : ℝ × E → E,
      IsFlow W Ω φ (-ε) ε N) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, ∅, isOpen_empty, empty_subset _, fun q => q.2, fun x hx => hx.elim⟩
  · rintro S S' hSS' ⟨ε, hε, N, hN, hS'N, φ, hφ⟩
    exact ⟨ε, hε, N, hN, hSS'.trans hS'N, φ, hφ⟩
  · rintro S S' ⟨ε, hε, N, hN, hSN, φ, hφ⟩ ⟨ε', hε', N', hN', hSN', φ', hφ'⟩
    refine ⟨min ε ε', lt_min hε hε', N ∪ N', hN.union hN', union_subset_union hSN hSN',
      fun q => if q.2 ∈ N then φ q else φ' q, ?_⟩
    intro x hx
    by_cases hxN : x ∈ N
    · simp only [hxN, ite_true]
      exact (hφ.mono (neg_le_neg (min_le_left _ _)) (min_le_left _ _) le_rfl) x hxN
    · have hxN' : x ∈ N' := hx.resolve_left hxN
      simp only [hxN, ite_false]
      exact (hφ'.mono (neg_le_neg (min_le_right _ _)) (min_le_right _ _) le_rfl) x hxN'
  · intro x hx
    obtain ⟨ε, hε, r, hr, φ, hφ, -⟩ := exists_local_flow hΩ (hKΩ hx) (hW x (hKΩ hx))
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ε, hε, ball x r,
      isOpen_ball, subset_rfl, φ, hφ⟩

/-- **The tube.** For a continuous flow on `(-ε, ε) × N` and a compact `K ⊆ N`, small times keep
`K` inside `N`. -/
theorem exists_tube {Ω : Set E} {W : E → E} {φ : ℝ × E → E} {ε : ℝ} (hε : 0 < ε) {N K : Set E}
    (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N) (hφ : IsFlow W Ω φ (-ε) ε N)
    (hc : ContinuousOn φ (Ioo (-ε) ε ×ˢ N)) :
    ∃ δ > 0, δ < ε ∧ ∀ τ ∈ Icc (-δ) δ, ∀ x ∈ K, φ (τ, x) ∈ N := by
  have hU : IsOpen (Ioo (-ε) ε ×ˢ N ∩ φ ⁻¹' N) :=
    hc.isOpen_inter_preimage (isOpen_Ioo.prod hN) hN
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ Ioo (-ε) ε ×ˢ N ∩ φ ⁻¹' N := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    rw [mem_singleton_iff] at hτ
    subst hτ
    refine ⟨⟨⟨by linarith, hε⟩, hKN hx⟩, ?_⟩
    show φ (0, x) ∈ N
    rw [(hφ x (hKN hx)).1]
    exact hKN hx
  obtain ⟨U, V, hUo, -, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo 0 (h0U rfl)
  refine ⟨min (δ / 2) (ε / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun τ hτ x hx => ?_⟩
  have hτU : τ ∈ U := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have h1 := min_le_left (δ / 2) (ε / 2)
    constructor <;> linarith [hτ.1, hτ.2]
  exact (hUV ⟨hτU, hKV hx⟩).2

variable [FiniteDimensional ℝ E]

/-- **The derivative in the initial point is injective** where the flow stays in its domain. -/
theorem injective_fderiv_of_isFlow {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E}
    (hW : ContDiffOn ℝ ∞ W Ω) {φ : ℝ × E → E} {ε : ℝ} (hε : 0 < ε) {N : Set E} (hN : IsOpen N)
    (hφ : IsFlow W Ω φ (-ε) ε N) {τ : ℝ} (hτ : τ ∈ Ioo (-ε) ε) {x : E} (hx : x ∈ N)
    (hτx : φ (τ, x) ∈ N) : Function.Injective (fderiv ℝ (fun y => φ (τ, y)) x) := by
  have hab : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hW1 : ∀ y ∈ Ω, ContDiffAt ℝ 1 W y := fun y hy =>
    (hW.contDiffAt (hΩ.mem_nhds hy)).of_le (by exact_mod_cast le_top)
  have hsm : ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ N) := contDiffOn_infty_of_isFlow hΩ hW hN hab hφ
  have hU : IsOpen (Ioo (-ε) ε ×ˢ N) := isOpen_Ioo.prod hN
  have hdiff : ∀ t ∈ Ioo (-ε) ε, ∀ y ∈ N, DifferentiableAt ℝ (fun z => φ (t, z)) y := by
    intro t ht y hy
    have h1 : DifferentiableAt ℝ φ (t, y) :=
      (hsm.contDiffAt (hU.mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp)
    exact h1.comp y ((differentiableAt_const _).prodMk differentiableAt_id)
  have hτ' : -τ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hcont : ContinuousOn (fun y => φ (τ, y)) N :=
    hsm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hτ, hy⟩)
  have hV : IsOpen (N ∩ (fun y => φ (τ, y)) ⁻¹' N) := hcont.isOpen_inter_preimage hN hN
  have heq : (fun y => φ (-τ, φ (τ, y))) =ᶠ[𝓝 x] id := by
    filter_upwards [hV.mem_nhds ⟨hx, hτx⟩] with y hy
    have := hφ.add_time hW1 hab hy.1 hτ hy.2 hτ' (by simpa using hab)
    rw [neg_add_cancel, (hφ y hy.1).1] at this
    exact this.symm
  have hcomp : fderiv ℝ (fun y => φ (-τ, φ (τ, y))) x =
      (fderiv ℝ (fun z => φ (-τ, z)) (φ (τ, x))).comp (fderiv ℝ (fun y => φ (τ, y)) x) :=
    fderiv_comp (g := fun z => φ (-τ, z)) (f := fun y => φ (τ, y)) x
      (hdiff _ hτ' _ hτx) (hdiff _ hτ _ hx)
  have hid : fderiv ℝ (fun y => φ (-τ, φ (τ, y))) x = ContinuousLinearMap.id ℝ E := by
    rw [heq.fderiv_eq, fderiv_id]
  intro v w hvw
  have := congrArg (fun L : E →L[ℝ] E => L v) hid
  have h2 := congrArg (fun L : E →L[ℝ] E => L w) hid
  simp only [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
  rw [← this, ← h2, hvw]

/-- **The derivative of the flow carries the field:** `D_x φ(τ, x)(W x) = W(φ(τ, x))`. -/
theorem fderiv_flow_field {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E}
    (hW : ContDiffOn ℝ ∞ W Ω) {φ : ℝ × E → E} {ε : ℝ} (hε : 0 < ε) {N : Set E} (hN : IsOpen N)
    (hφ : IsFlow W Ω φ (-ε) ε N) {τ : ℝ} (hτ : τ ∈ Ioo (-ε) ε) {x : E} (hx : x ∈ N) :
    fderiv ℝ (fun y => φ (τ, y)) x (W x) = W (φ (τ, x)) := by
  have hab : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hW1 : ∀ y ∈ Ω, ContDiffAt ℝ 1 W y := fun y hy =>
    (hW.contDiffAt (hΩ.mem_nhds hy)).of_le (by exact_mod_cast le_top)
  have hsm : ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ N) := contDiffOn_infty_of_isFlow hΩ hW hN hab hφ
  have hU : IsOpen (Ioo (-ε) ε ×ˢ N) := isOpen_Ioo.prod hN
  have hd : DifferentiableAt ℝ (fun z => φ (τ, z)) x := by
    have h1 : DifferentiableAt ℝ φ (τ, x) :=
      (hsm.contDiffAt (hU.mem_nhds ⟨hτ, hx⟩)).differentiableAt (by simp)
    exact h1.comp x ((differentiableAt_const _).prodMk differentiableAt_id)
  -- the trajectory near time `0`
  have hγ := ((hφ x hx).2 0 hab).2
  rw [(hφ x hx).1] at hγ
  have hγc : ContinuousAt (fun t => φ (t, x)) 0 := hγ.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-ε) ε ∧ φ (t, x) ∈ N ∧ τ + t ∈ Ioo (-ε) ε := by
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-ε) ε := Ioo_mem_nhds (by linarith) hε
    have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), φ (t, x) ∈ N :=
      hγc.preimage_mem_nhds (by rw [(hφ x hx).1]; exact hN.mem_nhds hx)
    have hc3 : ContinuousAt (fun t : ℝ => τ + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), τ + t ∈ Ioo (-ε) ε :=
      hc3.preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds hτ)
    exact e1.and (e2.and e3)
  have heq : (fun t => φ (τ + t, x)) =ᶠ[𝓝 0] fun t => φ (τ, φ (t, x)) := by
    filter_upwards [hev] with t ht
    exact hφ.add_time hW1 hab hx ht.1 ht.2.1 hτ ht.2.2
  have h1 : HasDerivAt (fun t => φ (τ + t, x)) (W (φ (τ, x))) 0 := by
    have h := HasDerivAt.comp_const_add (f := fun t => φ (t, x)) τ 0
      (by rw [add_zero]; exact ((hφ x hx).2 τ hτ).2)
    simpa using h
  have h2 : HasDerivAt (fun t => φ (τ, φ (t, x))) (fderiv ℝ (fun y => φ (τ, y)) x (W x)) 0 := by
    have hd' : HasFDerivAt (fun y => φ (τ, y)) (fderiv ℝ (fun y => φ (τ, y)) x) (φ (0, x)) := by
      rw [(hφ x hx).1]; exact hd.hasFDerivAt
    have := hd'.comp_hasDerivAt (0 : ℝ) (((hφ x hx).2 0 hab).2)
    rw [(hφ x hx).1] at this
    simpa [Function.comp_def] using this
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2 |>.symm

end QS.SmoothFlow
