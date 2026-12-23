module

public import QS.Lib.SmoothFlowGlobal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Order.Filter.Basic

/-! Solutions on a compact time interval, global existence along a function that
grows at unit rate with compact bands, and the smooth time map (general ODE theory).

* `IsSolIcc W Ω T γ`: `γ' = W ∘ γ` on `[0, T]`, with values in `Ω`.
* `timeMap W Ω τ x`: the value at time `τ` of a solution from `x` on `[0, τ]` (by choice; unique
  by `timeMap_eq` for a `C¹` field).
* `exists_solIcc_of_compact`: if `Df (W) = 1` on `Ω` and the band `f x ≤ f ≤ f x + T` of `Ω` is
  compact, the solution from `x` exists on `[0, T]` (uniform local time on the compact band by
  `IsCompact.induction_on`, then concatenation).
* `contDiffAt_timeMap`: `x ↦ timeMap W Ω (T x) x` is smooth at `x₀` where `T ≥ 0` is smooth and
  the trajectory from `x₀` exists on `[0, T x₀]` (`flow_smooth` in `SmoothFlowGlobal`). -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : E → E} {Ω : Set E}

/-- `γ` solves `γ' = W ∘ γ` on `[0, T]` with values in `Ω`. -/
def IsSolIcc (W : E → E) (Ω : Set E) (T : ℝ) (γ : ℝ → E) : Prop :=
  ∀ τ ∈ Icc 0 T, HasDerivWithinAt γ (W (γ τ)) (Icc 0 T) τ ∧ γ τ ∈ Ω

theorem IsSolIcc.mono {T T' : ℝ} {γ : ℝ → E} (h : IsSolIcc W Ω T γ) (hT' : T' ≤ T) :
    IsSolIcc W Ω T' γ := by
  intro τ hτ
  have hτ' : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hT'⟩
  exact ⟨(h τ hτ').1.mono (Icc_subset_Icc le_rfl hT'), (h τ hτ').2⟩

theorem IsSolIcc.unique (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {T : ℝ} {γ δ : ℝ → E}
    (hγ : IsSolIcc W Ω T γ) (hδ : IsSolIcc W Ω T δ) (h0 : γ 0 = δ 0) : EqOn γ δ (Icc 0 T) :=
  eqOn_Icc_of_ode hW hγ hδ h0

/-- The value at time `τ` of a solution from `x` on `[0, τ]`, chosen when one exists. -/
noncomputable def timeMap (W : E → E) (Ω : Set E) (τ : ℝ) (x : E) : E :=
  Classical.epsilon (fun γ : ℝ → E => γ 0 = x ∧ IsSolIcc W Ω τ γ) τ

theorem timeMap_eq (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {T : ℝ} {γ : ℝ → E} {x : E}
    (hγ : IsSolIcc W Ω T γ) (hT : 0 ≤ T) (h0 : γ 0 = x) : timeMap W Ω T x = γ T := by
  have hs := Classical.epsilon_spec (p := fun δ : ℝ → E => δ 0 = x ∧ IsSolIcc W Ω T δ)
    ⟨γ, h0, hγ⟩
  exact hs.2.unique hW hγ (hs.1.trans h0.symm) ⟨hT, le_rfl⟩

/-- Time reversal on `[0, T]`. -/
theorem IsSolIcc.reverse {T : ℝ} {γ : ℝ → E} (hγ : IsSolIcc W Ω T γ) :
    IsSolIcc (-W) Ω T (fun σ => γ (T - σ)) := by
  intro σ hσ
  have hσ' : T - σ ∈ Icc 0 T := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  obtain ⟨hd, hm⟩ := hγ (T - σ) hσ'
  refine ⟨?_, hm⟩
  have hmaps : MapsTo (fun σ => T - σ) (Icc 0 T) (Icc 0 T) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hc := hd.scomp σ ((hasDerivAt_id' σ).const_sub T).hasDerivWithinAt hmaps
  simpa [Function.comp_def] using hc

/-- A function growing at unit rate along `W` grows at unit rate along every solution. -/
theorem IsSolIcc.first_integral {T : ℝ} {γ : ℝ → E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ y ∈ Ω, HasFDerivAt f (f' y) y) (hfW : ∀ y ∈ Ω, f' y (W y) = 1)
    (hγ : IsSolIcc W Ω T γ) : ∀ τ ∈ Icc 0 T, f (γ τ) = f (γ 0) + τ := by
  have h0 : ∀ y ∈ (univ : Set ℝ), ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) y :=
    fun _ _ => contDiffAt_const
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => f (γ t) - t) ((fun _ : ℝ => (0 : ℝ))
      (f (γ t) - t)) (Icc 0 T) t ∧ (f (γ t) - t) ∈ (univ : Set ℝ) := by
    intro t ht
    obtain ⟨hd, hm⟩ := hγ t ht
    have h1 := (hf _ hm).comp_hasDerivWithinAt t hd
    have h2 := h1.sub (hasDerivWithinAt_id t (Icc 0 T))
    have h3 : HasDerivWithinAt (fun t => f (γ t) - t) (f' (γ t) (W (γ t)) - 1) (Icc 0 T) t :=
      h2
    rw [hfW _ hm, sub_self] at h3
    exact ⟨h3, trivial⟩
  have hc : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ : ℝ => f (γ 0)) ((fun _ : ℝ => (0 : ℝ))
      (f (γ 0))) (Icc 0 T) t ∧ f (γ 0) ∈ (univ : Set ℝ) :=
    fun t _ => ⟨hasDerivWithinAt_const _ _ _, trivial⟩
  have key := eqOn_Icc_of_ode (Ω := univ) (W := fun _ : ℝ => (0 : ℝ))
    (f := fun t => f (γ t) - t) (g := fun _ => f (γ 0)) h0 hd hc
    (show f (γ 0) - 0 = f (γ 0) by ring)
  intro τ hτ
  have := key hτ
  simp only at this
  linarith

/-- Concatenation of a solution on `[0, a]` with a solution on `[0, b - a]` from its end. -/
theorem IsSolIcc.concat {γ ψ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : IsSolIcc W Ω a γ)
    (hψ : IsSolIcc W Ω (b - a) ψ) (h0 : ψ 0 = γ a) :
    IsSolIcc W Ω b (fun τ => if τ ≤ a then γ τ else ψ (τ - a)) := by
  set γ' : ℝ → E := fun τ => if τ ≤ a then γ τ else ψ (τ - a) with hγ'
  have e1 : EqOn γ' γ (Icc 0 a) := fun τ hτ => by simp [γ', hτ.2]
  have e2 : EqOn γ' (fun τ => ψ (τ - a)) (Icc a b) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with h | h
    · subst h
      simp [γ', h0]
    · simp [γ', not_le.2 h]
  have hA : ∀ τ ∈ Icc 0 a, HasDerivWithinAt γ' (W (γ' τ)) (Icc 0 a) τ ∧ γ' τ ∈ Ω := by
    intro τ hτ
    rw [e1 hτ]
    exact ⟨(hγ τ hτ).1.congr e1 (e1 hτ), (hγ τ hτ).2⟩
  have hB : ∀ τ ∈ Icc a b, HasDerivWithinAt γ' (W (γ' τ)) (Icc a b) τ ∧ γ' τ ∈ Ω := by
    intro τ hτ
    have hτ' : τ - a ∈ Icc 0 (b - a) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨hd, hm⟩ := hψ (τ - a) hτ'
    have hmaps : MapsTo (fun τ => τ - a) (Icc a b) (Icc 0 (b - a)) :=
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hc := hd.scomp τ ((hasDerivAt_id' τ).sub_const a).hasDerivWithinAt hmaps
    have hc' : HasDerivWithinAt (fun τ => ψ (τ - a)) (W (ψ (τ - a))) (Icc a b) τ := by
      simpa [Function.comp_def] using hc
    rw [e2 hτ]
    exact ⟨hc'.congr e2 (e2 hτ), hm⟩
  intro τ hτ
  rcases lt_trichotomy τ a with h | h | h
  · obtain ⟨hd, hm⟩ := hA τ ⟨hτ.1, h.le⟩
    refine ⟨hd.mono_of_mem_nhdsWithin ?_, hm⟩
    exact mem_nhdsWithin.2 ⟨Iio a, isOpen_Iio, h, fun r hr => ⟨hr.2.1, le_of_lt hr.1⟩⟩
  · subst h
    have hu := (hA τ ⟨hτ.1, le_rfl⟩).1.union (hB τ ⟨le_rfl, hτ.2⟩).1
    rw [Icc_union_Icc_eq_Icc hτ.1 hτ.2] at hu
    exact ⟨hu, (hA τ ⟨hτ.1, le_rfl⟩).2⟩
  · obtain ⟨hd, hm⟩ := hB τ ⟨h.le, hτ.2⟩
    refine ⟨hd.mono_of_mem_nhdsWithin ?_, hm⟩
    exact mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, h, fun r hr => ⟨le_of_lt hr.1, hr.2.2⟩⟩

/-- A uniform time of local existence on a compact subset of `Ω`. -/
theorem exists_uniform_local [CompleteSpace E] (hΩ : IsOpen Ω)
    (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε > 0, ∀ y ∈ K, ∃ ψ : ℝ → E, ψ 0 = y ∧ IsSolIcc W Ω ε ψ := by
  refine hK.induction_on
    (p := fun S => ∃ ε > 0, ∀ y ∈ S, ∃ ψ : ℝ → E, ψ 0 = y ∧ IsSolIcc W Ω ε ψ) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun y hy => hy.elim⟩
  · rintro S S' hSS' ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun y hy => h y (hSS' hy)⟩
  · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', fun y hy => ?_⟩
    rcases hy with hy | hy
    · obtain ⟨ψ, h0, hψ⟩ := h y hy
      exact ⟨ψ, h0, hψ.mono (min_le_left _ _)⟩
    · obtain ⟨ψ, h0, hψ⟩ := h' y hy
      exact ⟨ψ, h0, hψ.mono (min_le_right _ _)⟩
  · intro x hx
    obtain ⟨ε, hε, r, hr, ψ, hψ, -⟩ := exists_local_flow hΩ (hKΩ hx) (hW x (hKΩ hx))
    refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ε / 2, by positivity,
      fun y hy => ⟨fun τ => ψ (τ, y), (hψ y hy).1, ?_⟩⟩
    intro τ hτ
    have hτ' : τ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨hm, hd⟩ := (hψ y hy).2 τ hτ'
    exact ⟨hd.hasDerivWithinAt, hm⟩

/-- **Global existence along a compact band.** If `f` grows at unit rate along `W` and the band
`f x ≤ f ≤ f x + T` of `Ω` is compact, the solution from `x` exists on `[0, T]`. -/
theorem exists_solIcc_of_compact [CompleteSpace E] (hΩ : IsOpen Ω)
    (hW : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ y ∈ Ω, HasFDerivAt f (f' y) y) (hfW : ∀ y ∈ Ω, f' y (W y) = 1) {x : E}
    (hx : x ∈ Ω) {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCompact {y | y ∈ Ω ∧ f x ≤ f y ∧ f y ≤ f x + T}) :
    ∃ γ : ℝ → E, γ 0 = x ∧ IsSolIcc W Ω T γ := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local hΩ hW hK (fun y hy => hy.1)
  have hxK : x ∈ {y | y ∈ Ω ∧ f x ≤ f y ∧ f y ≤ f x + T} := ⟨hx, le_rfl, by linarith⟩
  have key : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x ∧ IsSolIcc W Ω (min T ((n + 1) * ε)) γ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨ψ, h0, hψ⟩ := hloc x hxK
      refine ⟨ψ, h0, hψ.mono ?_⟩
      simp
    | succ n ih =>
      obtain ⟨γ, h0, hγ⟩ := ih
      have e : ((↑(n + 1) : ℝ) + 1) * ε = (↑n + 1) * ε + ε := by push_cast; ring
      rw [e]
      by_cases hTa : T ≤ (↑n + 1) * ε
      · rw [min_eq_left hTa] at hγ
        rw [min_eq_left (by linarith)]
        exact ⟨γ, h0, hγ⟩
      · push Not at hTa
        set a := (↑n + 1) * ε with ha
        rw [min_eq_right hTa.le] at hγ
        have ha0 : 0 ≤ a := by positivity
        have hfa := hγ.first_integral hf hfW a ⟨ha0, le_rfl⟩
        rw [h0] at hfa
        have haK : γ a ∈ {y | y ∈ Ω ∧ f x ≤ f y ∧ f y ≤ f x + T} :=
          ⟨(hγ a ⟨ha0, le_rfl⟩).2, by linarith, by linarith⟩
        obtain ⟨ψ, hψ0, hψ⟩ := hloc (γ a) haK
        have hb : a ≤ min T (a + ε) := le_min hTa.le (by linarith)
        refine ⟨fun τ => if τ ≤ a then γ τ else ψ (τ - a), by simp [ha0, h0], ?_⟩
        exact hγ.concat hb (hψ.mono (by linarith [min_le_right T (a + ε)])) hψ0
  obtain ⟨n, hn⟩ := exists_nat_ge (T / ε)
  obtain ⟨γ, h0, hγ⟩ := key n
  have hTn : T ≤ (n + 1) * ε := by
    have := (div_le_iff₀ hε).1 hn
    nlinarith
  rw [min_eq_left hTn] at hγ
  exact ⟨γ, h0, hγ⟩

/-- **The time map is smooth** where the time is smooth and nonnegative and the trajectory from
the base point exists. -/
theorem contDiffAt_timeMap [FiniteDimensional ℝ E] (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω)
    {T : E → ℝ} {x₀ : E} (hT : ContDiffAt ℝ ∞ T x₀) (hT0 : ∀ᶠ x in 𝓝 x₀, 0 ≤ T x)
    {γ : ℝ → E} (hγ : IsSolIcc W Ω (T x₀) γ) (h0 : γ 0 = x₀) :
    ContDiffAt ℝ ∞ (fun x => timeMap W Ω (T x) x) x₀ := by
  have hW1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x := fun x hx =>
    (hW.contDiffAt (hΩ.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hTx₀ : 0 ≤ T x₀ := hT0.self_of_nhds
  obtain ⟨N, hN, δ, hδ, φ, hφs, hφ⟩ := flow_smooth hΩ hW hTx₀ hγ h0
  have hTc : ContinuousAt T x₀ := hT.continuousAt
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ N ∧ T x ∈ Ioo (-δ) (T x₀ + δ) ∧ 0 ≤ T x :=
    (Filter.eventually_of_mem hN fun x hx => hx).and
      ((hTc.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and hT0)
  have heq : (fun x => timeMap W Ω (T x) x) =ᶠ[𝓝 x₀] fun x => φ (T x, x) := by
    filter_upwards [hev] with x hx
    obtain ⟨hxN, hxT, hx0⟩ := hx
    refine timeMap_eq (γ := fun τ => φ (τ, x)) hW1 ?_ hx0 (hφ x hxN).1
    intro τ hτ
    have hτ' : τ ∈ Ioo (-δ) (T x₀ + δ) := ⟨by linarith [hτ.1], by linarith [hτ.2, hxT.2]⟩
    obtain ⟨hm, hd⟩ := (hφ x hxN).2 τ hτ'
    exact ⟨hd.hasDerivWithinAt, hm⟩
  have hφat : ContDiffAt ℝ ∞ φ (T x₀, x₀) :=
    hφs.contDiffAt (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) hN)
  exact (ContDiffAt.comp (f := fun x => (T x, x)) x₀ hφat (hT.prodMk contDiffAt_id)).congr_of_eventuallyEq
    heq

end QS.SmoothFlow
