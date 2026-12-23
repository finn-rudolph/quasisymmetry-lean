module

public import QS.Lib.AnalyticFlow
public import QS.Lib.SmoothFlowBand
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Complete flows on a union of compact invariant sets (step B1)

If every point of an open set lies in a compact subset that no trajectory
leaves, in either direction of time, then the field has a flow for all
times. Solutions on a compact set extend by a uniform time step. For an
analytic field the flow is jointly analytic. The file also collects the
group law, uniqueness, first integrals and the alternative that a
trajectory is injective or returns.
-/

@[expose] public section

namespace QS.SmoothFlow

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → E} {U K : Set E} {φ : ℝ × E → E}

/-- A complete flow `φ (t, x)` of an analytic field `W` on an open set `U`:
defined for all times, starting at `x`, staying in `U`, with velocity `W`. -/
structure AnalyticFlow (W : E → E) (U : Set E) (φ : ℝ × E → E) : Prop where
  isOpen : IsOpen U
  field : AnalyticOnNhd ℝ W U
  zero : ∀ {x}, x ∈ U → φ (0, x) = x
  mem : ∀ {x}, x ∈ U → ∀ t, φ (t, x) ∈ U
  deriv : ∀ {x}, x ∈ U → ∀ t, HasDerivAt (fun r => φ (r, x)) (W (φ (t, x))) t

namespace AnalyticFlow

/-- A complete flow is a flow on every time interval. -/
theorem restrict (h : AnalyticFlow W U φ) (a b : ℝ) : IsFlow W U φ a b U :=
  fun _ hx => ⟨h.zero hx, fun t _ => ⟨h.mem hx t, h.deriv hx t⟩⟩

/-- A complete flow of an analytic field is jointly analytic. -/
theorem analytic [FiniteDimensional ℝ E] (h : AnalyticFlow W U φ) {x : E} (hx : x ∈ U)
    (t : ℝ) : AnalyticAt ℝ φ (t, x) := by
  apply (h.restrict (min 0 t - 1) (max 0 t + 1)).analyticOnNhd h.isOpen h.field h.isOpen
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  exact ⟨⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩, hx⟩

/-- Any trajectory in `U` defined for all times is the one given by the flow. -/
theorem unique [CompleteSpace E] (h : AnalyticFlow W U φ) {x : E} (hx : x ∈ U)
    {γ : ℝ → E} (hm : ∀ t, γ t ∈ U) (hd : ∀ t, HasDerivAt γ (W (γ t)) t)
    (h0 : γ 0 = x) (t : ℝ) : φ (t, x) = γ t := by
  refine eqOn_Ioo_of_ode (a := min 0 t - 1) (b := max 0 t + 1) (t₀ := 0)
    (f := fun r => φ (r, x)) (g := γ) (W := W) (Ω := U)
    (fun y hy => (h.field y hy).contDiffAt)
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    (fun r _ => ⟨h.deriv hx r, h.mem hx r⟩) (fun r _ => ⟨hd r, hm r⟩)
    ((h.zero hx).trans h0.symm)
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩

/-- The group law `φ_{t+s} = φ_t ∘ φ_s`. -/
theorem add [CompleteSpace E] (h : AnalyticFlow W U φ) {x : E} (hx : x ∈ U)
    (t s : ℝ) : φ (t + s, x) = φ (t, φ (s, x)) :=
  (h.unique (h.mem hx s) (γ := fun r => φ (r + s, x)) (fun _ => h.mem hx _)
    (fun r => (h.deriv hx (r+s)).comp_add_const r s) (by simp) t).symm

/-- A function whose derivative along the field vanishes is constant on trajectories. -/
theorem first_integral (h : AnalyticFlow W U φ) {f : E → ℝ}
    (hf : DifferentiableOn ℝ f U) (hv : ∀ y ∈ U, fderiv ℝ f y (W y) = 0)
    {x : E} (hx : x ∈ U) (t : ℝ) : f (φ (t, x)) = f x := by
  have he := (h.restrict (min 0 t - 1) (max 0 t + 1)).first_integral
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    (fun y hy => (hf.differentiableAt (h.isOpen.mem_nhds hy)).hasFDerivAt)
    hv hx (τ := t) ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  simpa using he

/-- If a trajectory takes the same value at two times, it returns after their difference. -/
theorem return_of_eq [CompleteSpace E] (h : AnalyticFlow W U φ) {x : E} (hx : x ∈ U)
    {t r : ℝ} (he : φ (t, x) = φ (r, x)) : φ (t - r, x) = x := by
  rw [sub_eq_neg_add, h.add hx, he, ← h.add hx, neg_add_cancel, h.zero hx]

/-- A trajectory is injective in time, or it returns to its start after a positive time. -/
theorem injective_or_return [CompleteSpace E] (h : AnalyticFlow W U φ) {x : E} (hx : x ∈ U) :
    Function.Injective (fun t => φ (t, x)) ∨ ∃ t > 0, φ (t, x) = x := by
  by_cases hi : Function.Injective (fun t => φ (t, x))
  · exact Or.inl hi
  rw [Function.Injective] at hi
  push Not at hi
  obtain ⟨t, r, he, hn⟩ := hi
  right
  rcases hn.lt_or_gt with htr | htr
  · exact ⟨r-t, sub_pos.mpr htr, h.return_of_eq hx he.symm⟩
  · exact ⟨t-r, sub_pos.mpr htr, h.return_of_eq hx he⟩

end AnalyticFlow

/-- The set `K` traps the field `W` in `U`: a solution that starts in `K`
stays in `K` as long as it remains in `U`. -/
def Traps (W : E → E) (U K : Set E) : Prop :=
  ∀ {γ : ℝ → E} {T : ℝ}, γ 0 ∈ K → IsSolIcc W U T γ → ∀ r ∈ Icc 0 T, γ r ∈ K

private theorem forward [CompleteSpace E] (ho : IsOpen U) (hw : ∀ x ∈ U, ContDiffAt ℝ 1 W x)
    (hc : IsCompact K) (hk : K ⊆ U) (hi : Traps W U K) {x : E} (hx : x ∈ K)
    (T : ℝ) : ∃ γ, γ 0 = x ∧ IsSolIcc W U T γ := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local ho hw hc hk
  have key : ∀ n : ℕ, ∃ γ, γ 0 = x ∧ IsSolIcc W U (n * ε) γ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨γ, h0, hγ⟩ := hloc x hx
      exact ⟨γ, h0, hγ.mono (by simpa using hε.le)⟩
    | succ n ih =>
      obtain ⟨γ, h0, hγ⟩ := ih
      have hn : 0 ≤ (n : ℝ) * ε := by positivity
      obtain ⟨ψ, hp, hψ⟩ := hloc _ (hi (h0 ▸ hx) hγ _ ⟨hn, le_rfl⟩)
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨_, ?_, hγ.concat (le_add_of_nonneg_right hε.le) (hψ.mono (by linarith)) hp⟩
      simp [hn, h0]
  obtain ⟨n, hn⟩ := exists_nat_ge (T / ε)
  obtain ⟨γ, h0, hγ⟩ := key n
  exact ⟨γ, h0, hγ.mono ((div_le_iff₀ hε).mp hn)⟩

private theorem half_solution [CompleteSpace E] (ho : IsOpen U)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 1 W x) (hc : IsCompact K) (hk : K ⊆ U) (hi : Traps W U K)
    {x : E} (hx : x ∈ K) :
    ∃ γ, γ 0 = x ∧ ∀ t ∈ Ici (0 : ℝ), γ t ∈ U ∧ HasDerivWithinAt γ (W (γ t)) (Ici 0) t := by
  let γ := fun t => timeMap W U t x
  have he (T : ℝ) : IsSolIcc W U T γ ∧ γ 0 = x := by
    obtain ⟨ψ, h0, hψ⟩ := forward ho hw hc hk hi hx (max T 0)
    have hγ : EqOn γ ψ (Icc 0 (max T 0)) := fun r hr => timeMap_eq hw (hψ.mono hr.2) hr.1 h0
    refine ⟨fun t ht => ?_, (hγ ⟨le_rfl, le_max_right _ _⟩).trans h0⟩
    have hg := hγ.mono (Icc_subset_Icc_right (le_max_left T 0))
    obtain ⟨hd, hm⟩ := hψ.mono (le_max_left _ _) t ht
    rw [hg ht]
    exact ⟨hd.congr hg (hg ht), hm⟩
  refine ⟨γ, (he 0).2, fun t ht => ?_⟩
  obtain ⟨hd, hm⟩ := (he (t + 1)).1 t ⟨ht, by linarith⟩
  exact ⟨hm, hd.mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds (show t < t+1 by linarith)))⟩

/-- Step B1. An analytic field on an open set has a complete flow if every
point lies in a compact subset that traps the field forwards and backwards. -/
theorem exists_analyticFlow [FiniteDimensional ℝ E] (ho : IsOpen U) (hw : AnalyticOnNhd ℝ W U)
    (ht : ∀ x ∈ U, ∃ K, IsCompact K ∧ K ⊆ U ∧ x ∈ K ∧ Traps W U K ∧ Traps (-W) U K) :
    ∃ φ, AnalyticFlow W U φ := by
  classical
  have hex (x) (hx : x ∈ U) :
      ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, γ t ∈ U ∧ HasDerivAt γ (W (γ t)) t := by
    obtain ⟨K, hc, hk, hxK, h₁, h₂⟩ := ht x hx
    have hw' : ∀ x ∈ U, ContDiffAt ℝ 1 W x := fun y hy => (hw y hy).contDiffAt
    obtain ⟨f, hf, hd⟩ := half_solution ho hw' hc hk h₁ hxK
    obtain ⟨g, hg, he⟩ := half_solution ho (fun y hy => (hw' y hy).neg) hc hk h₂ hxK
    let γ (t : ℝ) := if 0 ≤ t then f t else g (-t)
    have hpos : EqOn γ f (Ici 0) := fun t h => by simp [γ, show 0 ≤ t from h]
    have hneg : EqOn γ (fun t => g (-t)) (Iic 0) := by
      intro t ht
      rcases lt_or_eq_of_le ht with ht | rfl
      · simp [γ, ht.not_ge]
      · simp [γ, hf, hg]
    have hA (t) (ht : t ∈ Ici (0 : ℝ)) :
        γ t ∈ U ∧ HasDerivWithinAt γ (W (γ t)) (Ici 0) t := by
      rw [hpos ht]
      exact ⟨(hd _ ht).1, (hd _ ht).2.congr hpos (hpos ht)⟩
    have hB (t) (ht : t ∈ Iic (0 : ℝ)) :
        γ t ∈ U ∧ HasDerivWithinAt γ (W (γ t)) (Iic 0) t := by
      have hm : MapsTo (fun t : ℝ => -t) (Iic 0) (Ici 0) := fun _ hu => neg_nonneg.mpr hu
      obtain ⟨hU, hD⟩ := he _ (hm ht)
      have hd' : HasDerivWithinAt (fun r => g (-r)) (W (g (-t))) (Iic 0) t := by
        simpa [Function.comp_def] using hD.scomp t (hasDerivAt_neg t).hasDerivWithinAt hm
      rw [hneg ht]
      exact ⟨hU, hd'.congr hneg (hneg ht)⟩
    refine ⟨γ, by simp [γ, hf], fun t => ?_⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact ⟨(hB t h.le).1, (hB t h.le).2.hasDerivAt (Iic_mem_nhds h)⟩
    · have hD := (hA 0 le_rfl).2.union (hB 0 le_rfl).2
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at hD
      exact ⟨(hA 0 le_rfl).1, hD⟩
    · exact ⟨(hA t h.le).1, (hA t h.le).2.hasDerivAt (Ici_mem_nhds h)⟩
  choose! γ h0 hd using hex
  exact ⟨fun z => γ z.2 z.1, ho, hw, fun hx => h0 _ hx,
    fun hx t => (hd _ hx t).1, fun hx t => (hd _ hx t).2⟩

end QS.SmoothFlow
