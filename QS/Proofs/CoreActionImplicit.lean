module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import QS.Lib.SmoothFlowBasic
import QS.Lib.SmoothFlowGlobal
import QS.Lib.SmoothFlowProps
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import QS.Lib.Vector3

/-! Helpers for return times near a periodic orbit.

* `exists_implicit_root`: a smooth root `τ(y)` of `f(y, ·)` near a simple root, unique in a box.
* `eq_of_ode`: two solutions of a `C¹` field that agree at one time agree everywhere.
* `orbit_shift_period`: periodic solution curves compose along orbits, with constant period.
* `exists_fixed_of_iterates`: a continuous map of an interval with an orbit inside it has a fixed
  point there.
* `smul_eq_triple`, `cross_cross_right`: vector identities for a frame `e, n, e × n`. -/

public section

namespace QS.CoreAction

open Set Filter Topology Metric
open scoped ContDiff

/-- A nonzero scalar map is invertible. -/
theorem isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have hL : ∀ x, L x = x * L 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
    rw [hL]
    field_simp
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hL 1, one_mul]
    field_simp

/-- **Implicit root.** If `f` is smooth on an open set of `E × ℝ` and `∂ₜ f > 0` at a root
`(y₀, t₀)`, there is a smooth root `τ` near `y₀`, unique in a box around `t₀`. -/
theorem exists_implicit_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {O : Set (E × ℝ)} (hO : IsOpen O) {f : E × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) {y₀ : E} {t₀ : ℝ} (hu : (y₀, t₀) ∈ O) (h0 : f (y₀, t₀) = 0)
    (hd : 0 < fderiv ℝ f (y₀, t₀) (0, 1)) :
    ∃ ε > 0, ∃ W : Set E, IsOpen W ∧ y₀ ∈ W ∧ ∃ τ : E → ℝ, ContDiffOn ℝ ∞ τ W ∧ τ y₀ = t₀ ∧
      (∀ y ∈ W, τ y ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ f (y, τ y) = 0 ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), f (y, t) = 0 → t = τ y) ∧
      ∀ y ∈ W, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), (y, t) ∈ O := by
  -- a box where `∂ₜ f > 0`
  have hgc : ContinuousOn (fun q => fderiv ℝ f q (0, 1)) O :=
    (hf.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hOg : IsOpen (O ∩ (fun q => fderiv ℝ f q (0, 1)) ⁻¹' Ioi 0) :=
    hgc.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hOg (y₀, t₀) ⟨hu, hd⟩
  set ε := ρ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hbox : ∀ y ∈ ball y₀ ε, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      (y, t) ∈ O ∧ 0 < fderiv ℝ f (y, t) (0, 1) := by
    intro y hy t ht
    have : (y, t) ∈ ball (y₀, t₀) ρ := by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq]
      refine max_lt (by linarith [mem_ball.1 hy]) ?_
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact hball this
  -- strict monotonicity in `t`
  have hderiv : ∀ y ∈ ball y₀ ε, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      HasDerivAt (fun t => f (y, t)) (fderiv ℝ f (y, t) (0, 1)) t := by
    intro y hy t ht
    have hfd : HasFDerivAt f (fderiv ℝ f (y, t)) (y, t) :=
      ((hf.contDiffAt (hO.mem_nhds (hbox y hy t ht).1)).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => (y, t)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    exact hfd.comp_hasDerivAt t hl
  have hmono : ∀ y ∈ ball y₀ ε, StrictMonoOn (fun t => f (y, t)) (Icc (t₀ - ε) (t₀ + ε)) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
      (hderiv y hy t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv y hy t (Ioo_subset_Icc_self ht)).deriv]
    exact (hbox y hy t (Ioo_subset_Icc_self ht)).2
  -- signs at the ends of the box near `y₀`
  have hlo : f (y₀, t₀ - ε / 2) < 0 := by
    rw [← h0]
    exact hmono y₀ (mem_ball_self hε0) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hhi : 0 < f (y₀, t₀ + ε / 2) := by
    rw [← h0]
    exact hmono y₀ (mem_ball_self hε0) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hcont : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ContinuousAt (fun y => f (y, t)) y₀ := fun t ht =>
    (hf.continuousOn.continuousAt (hO.mem_nhds (hbox y₀ (mem_ball_self hε0) t ht).1)).comp
      (f := fun y => (y, t)) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨r₁, hr₁, hr₁lo⟩ := Metric.eventually_nhds_iff.1
    ((hcont (t₀ - ε / 2) ⟨by linarith, by linarith⟩).eventually (gt_mem_nhds hlo))
  obtain ⟨r₂, hr₂, hr₂hi⟩ := Metric.eventually_nhds_iff.1
    ((hcont (t₀ + ε / 2) ⟨by linarith, by linarith⟩).eventually (lt_mem_nhds hhi))
  set r := min ε (min r₁ r₂) with hr
  have hr0 : 0 < r := lt_min hε0 (lt_min hr₁ hr₂)
  have hrε : ∀ y ∈ ball y₀ r, y ∈ ball y₀ ε := fun y hy =>
    ball_subset_ball (min_le_left _ _) hy
  -- the root
  have hex : ∀ y, ∃ t, y ∈ ball y₀ r → t ∈ Ioo (t₀ - ε / 2) (t₀ + ε / 2) ∧ f (y, t) = 0 := by
    intro y
    by_cases hy : y ∈ ball y₀ r
    · have hy1 : dist y y₀ < r₁ := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
      have hy2 : dist y y₀ < r₂ := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
      have hc : ContinuousOn (fun t => f (y, t)) (Icc (t₀ - ε / 2) (t₀ + ε / 2)) := fun t ht =>
        (hderiv y (hrε y hy) t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo (by linarith) hc
        (show (0 : ℝ) ∈ Ioo (f (y, t₀ - ε / 2)) (f (y, t₀ + ε / 2)) from
          ⟨hr₁lo hy1, hr₂hi hy2⟩)
      exact ⟨t, fun _ => ⟨ht, ht0⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose τ hτ using hex
  have huniq : ∀ y ∈ ball y₀ r, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), f (y, t) = 0 → t = τ y := by
    intro y hy t ht hft
    obtain ⟨hτI, hτ0⟩ := hτ y hy
    exact (hmono y (hrε y hy)).injOn (Ioo_subset_Icc_self ht)
      ⟨by linarith [hτI.1], by linarith [hτI.2]⟩ (show f (y, t) = f (y, τ y) by rw [hft, hτ0])
  have hτy₀ : τ y₀ = t₀ :=
    (huniq y₀ (mem_ball_self hr0) t₀ ⟨by linarith, by linarith⟩ h0).symm
  refine ⟨ε, hε0, ball y₀ r, isOpen_ball, mem_ball_self hr0, τ, ?_, hτy₀, fun y hy =>
    ⟨⟨by linarith [(hτ y hy).1.1], by linarith [(hτ y hy).1.2]⟩, (hτ y hy).2, huniq y hy⟩,
    fun y hy t ht => (hbox y (hrε y hy) t (Ioo_subset_Icc_self ht)).1⟩
  -- smoothness from the implicit function theorem at each point
  intro y' hy'
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hτI, hτ0⟩ := hτ y' hy'
  have hbox' := hbox y' (hrε y' hy') (τ y') ⟨by linarith [hτI.1], by linarith [hτI.2]⟩
  have cdf : ContDiffAt ℝ ∞ f (y', τ y') := hf.contDiffAt (hO.mem_nhds hbox'.1)
  have hinv : (fderiv ℝ f (y', τ y') ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    isInvertible_of_apply_one_ne_zero (by simpa using hbox'.2.ne')
  set ψ := cdf.implicitFunction (by simp) hinv with hψ
  have hψ0 : ψ y' = τ y' := cdf.implicitFunction_apply_self (by simp) hinv
  have hψc : ContDiffAt ℝ ∞ ψ y' := cdf.contDiffAt_implicitFunction (by simp) hinv
  have hev1 := cdf.eventually_apply_implicitFunction (by simp) hinv
  have hev2 : ∀ᶠ y in 𝓝 y', ψ y ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    hψc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      rw [hψ0]; exact ⟨by linarith [hτI.1], by linarith [hτI.2]⟩))
  have hev3 : ∀ᶠ y in 𝓝 y', y ∈ ball y₀ r := isOpen_ball.mem_nhds hy'
  refine hψc.congr_of_eventuallyEq ?_
  filter_upwards [hev1, hev2, hev3] with y h1 h2 h3
  exact (huniq y h3 (ψ y) h2 (by rw [h1]; exact hτ0)).symm

/-- Two solutions of a `C¹` field in `Ω` that agree at one time agree at all times. -/
theorem eq_of_ode {Ω : Set E3} {W : E3 → E3} (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {f g : ℝ → E3}
    (hf : ∀ t, HasDerivAt f (W (f t)) t ∧ f t ∈ Ω) (hg : ∀ t, HasDerivAt g (W (g t)) t ∧ g t ∈ Ω)
    {t₀ : ℝ} (h0 : f t₀ = g t₀) (t : ℝ) : f t = g t :=
  SmoothFlow.eqOn_Ioo_of_ode hW (a := -(|t| + |t₀| + 1)) (b := |t| + |t₀| + 1) (t₀ := t₀)
    ⟨by linarith [neg_abs_le t₀, abs_nonneg t], by linarith [le_abs_self t₀, abs_nonneg t]⟩
    (fun s _ => hf s) (fun s _ => hg s) h0
    ⟨by linarith [neg_abs_le t, abs_nonneg t₀], by linarith [le_abs_self t, abs_nonneg t₀]⟩

/-- **Orbits of a family of solution curves.** If each `Θ · y`, `y ∈ S ⊆ N`, solves a `C¹`
field `V` on `N`, stays in `S`, starts at `y` and returns to `y` exactly at the multiples of
`T y > 0`, then `Θ` composes along orbits and `T` is constant along them. -/
theorem orbit_shift_period {N S : Set E3} {V : E3 → E3} (hV1 : ∀ y ∈ N, ContDiffAt ℝ 1 V y)
    (hSN : S ⊆ N) {Θ : ℝ → E3 → E3} {T : E3 → ℝ}
    (horb : ∀ y ∈ S, 0 < T y ∧ Θ 0 y = y ∧
      (∀ t, Θ t y ∈ S ∧ HasDerivAt (fun t => Θ t y) (V (Θ t y)) t) ∧
      ∀ t, Θ t y = y ↔ ∃ k : ℤ, t = k * T y) :
    (∀ y ∈ S, ∀ s t, Θ t (Θ s y) = Θ (s + t) y) ∧ ∀ y ∈ S, ∀ s, T (Θ s y) = T y := by
  have hΘsol : ∀ y ∈ S, ∀ t, HasDerivAt (fun t => Θ t y) (V (Θ t y)) t ∧ Θ t y ∈ N :=
    fun y hy t => ⟨((horb y hy).2.2.1 t).2, hSN ((horb y hy).2.2.1 t).1⟩
  have hΘshift : ∀ y ∈ S, ∀ s t, Θ t (Θ s y) = Θ (s + t) y := by
    intro y hy s t
    have hz := ((horb y hy).2.2.1 s).1
    refine eq_of_ode hV1 (hΘsol _ hz) (fun t => ⟨?_, hSN ((horb y hy).2.2.1 (s + t)).1⟩)
      (t₀ := 0) (by rw [(horb _ hz).2.1, add_zero]) t
    exact ((horb y hy).2.2.1 (s + t)).2.comp_const_add s t
  have hΘret : ∀ y ∈ S, ∀ s t, Θ (s + t) y = Θ s y ↔ Θ t y = y := by
    intro y hy s t
    constructor
    · intro h
      have := eq_of_ode hV1 (f := fun r => Θ (r + t) y) (g := fun r => Θ r y)
        (fun r => ⟨((horb y hy).2.2.1 (r + t)).2.comp_add_const r t,
          hSN ((horb y hy).2.2.1 (r + t)).1⟩) (hΘsol y hy) (t₀ := s)
        h 0
      simpa [(horb y hy).2.1] using this
    · intro h
      have := eq_of_ode hV1 (f := fun r => Θ (r + t) y) (g := fun r => Θ r y)
        (fun r => ⟨((horb y hy).2.2.1 (r + t)).2.comp_add_const r t,
          hSN ((horb y hy).2.2.1 (r + t)).1⟩) (hΘsol y hy) (t₀ := 0)
        (by simp only [zero_add, (horb y hy).2.1]; exact h) s
      simpa [add_comm] using this
  refine ⟨hΘshift, fun y hy s => ?_⟩
  have hz := ((horb y hy).2.2.1 s).1
  have hiff : ∀ t, Θ t (Θ s y) = Θ s y ↔ Θ t y = y := fun t => by
    rw [hΘshift y hy, hΘret y hy]
  have hTz := (horb _ hz).1
  have hTy := (horb y hy).1
  obtain ⟨k, hk⟩ := ((horb y hy).2.2.2 (T (Θ s y))).1
    ((hiff _).1 (((horb _ hz).2.2.2 _).2 ⟨1, by simp⟩))
  obtain ⟨k', hk'⟩ := ((horb _ hz).2.2.2 (T y)).1
    ((hiff _).2 (((horb y hy).2.2.2 _).2 ⟨1, by simp⟩))
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := by
      by_contra h
      push Not at h
      nlinarith
    exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast this)
  have hk'1 : (1 : ℝ) ≤ k' := by
    have : (0 : ℝ) < k' := by
      by_contra h
      push Not at h
      nlinarith
    exact_mod_cast (show (0 : ℤ) < k' by exact_mod_cast this)
  nlinarith

/-- The partial derivative in the last variable, from a derivative along the line. -/
theorem fderiv_apply_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {p : E} {t f' : ℝ} (hd : DifferentiableAt ℝ f (p, t))
    (h : HasDerivAt (fun s => f (p, s)) f' t) : fderiv ℝ f (p, t) (0, 1) = f' :=
  (hd.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t p) (hasDerivAt_id t))).unique h

/-- **Fixed point from a bounded orbit.** A map continuous on `[α, β]` with an orbit in
`[α, β]` has a fixed point there: at the infimum of the orbit it moves up, at the supremum down. -/
theorem exists_fixed_of_iterates {g : ℝ → ℝ} {α β : ℝ} (hg : ContinuousOn g (Icc α β))
    {b : ℕ → ℝ} (hb : ∀ k, b k ∈ Icc α β) (hstep : ∀ k, b (k + 1) = g (b k)) :
    ∃ z ∈ Icc α β, g z = z := by
  have hbdd : BddBelow (range b) := ⟨α, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩
  have hbdd' : BddAbove (range b) := ⟨β, by rintro _ ⟨k, rfl⟩; exact (hb k).2⟩
  set m := sInf (range b) with hm
  set M := sSup (range b) with hM
  have hmk : ∀ k, m ≤ b k := fun k => csInf_le hbdd (mem_range_self k)
  have hMk : ∀ k, b k ≤ M := fun k => le_csSup hbdd' (mem_range_self k)
  have hmI : m ∈ Icc α β := ⟨le_csInf (range_nonempty b) (by rintro _ ⟨k, rfl⟩; exact (hb k).1),
    (hmk 0).trans (hb 0).2⟩
  have hMI : M ∈ Icc α β := ⟨(hb 0).1.trans (hMk 0),
    csSup_le (range_nonempty b) (by rintro _ ⟨k, rfl⟩; exact (hb k).2)⟩
  have hgm : m ≤ g m := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg m hmI) (m - g m) (by linarith)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_csInf_lt (range_nonempty b)
      (show sInf (range b) < m + δ by linarith)
    have := hδg (hb k) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmk k])
    rw [Real.dist_eq, abs_lt] at this
    have h1 := hmk (k + 1)
    rw [hstep] at h1
    linarith [this.2]
  have hgM : g M ≤ M := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg M hMI) (g M - M) (by linarith)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty b)
      (show M - δ < sSup (range b) by linarith)
    have := hδg (hb k) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hMk k])
    rw [Real.dist_eq, abs_lt] at this
    have h1 := hMk (k + 1)
    rw [hstep] at h1
    linarith [this.1]
  have hmM : m ≤ M := (hmk 0).trans (hMk 0)
  have hsub : Icc m M ⊆ Icc α β := Icc_subset_Icc hmI.1 hMI.2
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hmM ((hg.mono hsub).sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc (g M - M) (g m - m) from ⟨by linarith, by linarith⟩)
  exact ⟨z, hsub hz, by simp only [Pi.sub_apply, id] at hz0; linarith⟩

/-- Cramer's rule in `E3`: `⟪a, b × c⟫ v = ⟪v, b × c⟫ a + ⟪v, c × a⟫ b + ⟪v, a × b⟫ c`. -/
theorem smul_eq_triple (a b c v : E3) :
    inner ℝ a (cross b c) • v = inner ℝ v (cross b c) • a + inner ℝ v (cross c a) • b +
      inner ℝ v (cross a b) • c := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The right triple product `a × (b × c) = ⟪a, c⟫ b - ⟪a, b⟫ c`. -/
theorem cross_cross_right (a b c : E3) :
    cross a (cross b c) = inner ℝ a c • b - inner ℝ a b • c := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The triple product with a repeated vector vanishes. -/
theorem inner_cross_self_left (a b : E3) : inner ℝ a (cross a b) = 0 := by
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3]; ring

theorem inner_cross_self_right (a b : E3) : inner ℝ b (cross a b) = 0 := by
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3]; ring

end QS.CoreAction
