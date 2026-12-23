module

public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.PropagateFlat
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-! Chart facts and rapid decay of the slab maxima.
* The chart is periodic in `m` and `θ` on the two-sided collar, so a smooth function of
  the chart has every derivative bounded on the half-width strip (`periodic_bound`).
* The departure is flat on the join (`PropagateFlat`), hence flat at `r = 0` in the chart
  (`departure_chart_flat`, by the Faà di Bruno bound).
* Taylor expansion along the `r`-lines gives `departure_flat_of_valid`. -/

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff Nat

/-! ### Periodic functions of the chart coordinates -/

/-- Iterated derivatives inherit a period from the function on an open set. -/
theorem iteratedFDeriv_periodic_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ × ℝ → E} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (p : ℝ × ℝ × ℝ)
    (hg : ∀ y ∈ O, g (y + p) = g y) (j : ℕ) {y : ℝ × ℝ × ℝ} (hy : y ∈ O) :
    iteratedFDeriv ℝ j g (y + p) = iteratedFDeriv ℝ j g y := by
  rw [← iteratedFDeriv_comp_add_right]
  have h : (fun z => g (z + p)) =ᶠ[𝓝 y] g := by
    filter_upwards [hO.mem_nhds hy] with z hz using hg z hz
  exact (h.iteratedFDeriv ℝ j).eq_of_nhds

/-- A function of the chart coordinates, smooth and doubly periodic on the open two-sided
collar of width `ε`, has every derivative bounded on the strip of width `ε / 2`. -/
public theorem periodic_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ × ℝ → E} {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hs : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε → ContDiffAt ℝ ∞ g y)
    (hm : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε → g (y + (0, L, 0)) = g y)
    (hθ : ∀ y : ℝ × ℝ × ℝ, |y.1| < ε → g (y + (0, 0, 2 * Real.pi)) = g y) (j : ℕ) :
    ∃ C : ℝ, ∀ y ∈ strip (ε / 2), ‖iteratedFDeriv ℝ j g y‖ ≤ C := by
  set O : Set (ℝ × ℝ × ℝ) := {y | |y.1| < ε} with hOdef
  have hO : IsOpen O := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 (ε / 2) ×ˢ (Icc 0 L ×ˢ Icc 0 (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hlt : ∀ r ∈ Icc 0 (ε / 2), |r| < ε := fun r hr => by
    rw [abs_of_nonneg hr.1]; linarith [hr.2]
  have hcont : ContinuousOn (iteratedFDeriv ℝ j g) K := fun y hy =>
    ((hs y (hlt y.1 hy.1)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, ?_⟩
  rintro ⟨r, m, θ⟩ ⟨hr, -⟩
  have hrO : ∀ m' θ' : ℝ, ((r, m', θ') : ℝ × ℝ × ℝ) ∈ O := fun _ _ => hlt r hr
  have perm : Function.Periodic (fun m' => iteratedFDeriv ℝ j g (r, m', θ)) L := by
    intro m'
    have := iteratedFDeriv_periodic_of_open hO (0, L, 0) hm j (hrO m' θ)
    simpa using this
  obtain ⟨m', hm', em⟩ := perm.exists_mem_Ico₀ hL m
  have perθ : Function.Periodic (fun θ' => iteratedFDeriv ℝ j g (r, m', θ')) (2 * Real.pi) := by
    intro θ'
    have := iteratedFDeriv_periodic_of_open hO (0, 0, 2 * Real.pi) hθ j (hrO m' θ')
    simpa using this
  obtain ⟨θ', hθ', eθ⟩ := perθ.exists_mem_Ico₀ Real.two_pi_pos θ
  have e : iteratedFDeriv ℝ j g (r, m, θ) = iteratedFDeriv ℝ j g (r, m', θ') := by
    rw [em, eθ]
  rw [e]
  exact hC _ ⟨hr, ⟨hm'.1, hm'.2.le⟩, ⟨hθ'.1, hθ'.2.le⟩⟩

/-! ### The chart of a valid collar -/

public theorem strip_mono' {a b : ℝ} (h : a ≤ b) : strip a ⊆ strip b :=
  fun _ hy => ⟨⟨hy.1.1, hy.1.2.trans h⟩, hy.2⟩

public theorem mem_box_of_abs_lt (d : FlatCollar) {y : ℝ × ℝ × ℝ} (hy : |y.1| < d.ε) : y ∈ d.box :=
  ⟨⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2.le⟩, trivial⟩

public theorem mem_box_of_strip (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ} {τ : ℝ}
    (hτ : τ ≤ d.ε) (hy : y ∈ strip τ) : y ∈ d.box :=
  ⟨⟨(neg_nonpos.mpr hd.width.le).trans hy.1.1, hy.1.2.trans hτ⟩, trivial⟩

/-- The chart has period `L` in the meridian coordinate on the collar. -/
public theorem chart_add_L (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.box) :
    d.χ (y + (0, d.L, 0)) = d.χ y := by
  have hu : y + (0, d.L, 0) ∈ d.box := ⟨by simpa using hy.1, trivial⟩
  refine (hd.fibers _ hu _ hy).mpr ⟨by simp, ⟨1, by simp⟩, ⟨0, by simp⟩⟩

/-- The chart has period `2π` in the azimuth on the collar. -/
public theorem chart_add_two_pi (d : FlatCollar) (hd : d.Valid) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ d.box) : d.χ (y + (0, 0, 2 * Real.pi)) = d.χ y := by
  have hu : y + (0, 0, 2 * Real.pi) ∈ d.box := ⟨by simpa using hy.1, trivial⟩
  refine (hd.fibers _ hu _ hy).mpr ⟨by simp, ⟨0, by simp⟩, ⟨1, by simp⟩⟩

/-- A function smooth on an open set containing the collar, read in the chart. -/
public theorem contDiffAt_comp_chart (d : FlatCollar) (hd : d.Valid) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E} {U : Set E3} (hU : IsOpen U)
    (hWU : d.W ⊆ U) (hf : ContDiffOn ℝ ∞ f U) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.box) :
    ContDiffAt ℝ ∞ (fun z => f (d.χ z)) y :=
  (hf.contDiffAt (hU.mem_nhds (hWU (hd.chart y hy).2.2.1))).comp y (hd.chart y hy).1

/-- Bounded derivatives on the half-width strip for a function smooth near the collar. -/
public theorem chart_bound (d : FlatCollar) (hd : d.Valid) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E} {U : Set E3} (hU : IsOpen U)
    (hWU : d.W ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ∃ C : ℝ, ∀ y ∈ strip (d.ε / 2), ‖iteratedFDeriv ℝ j (fun z => f (d.χ z)) y‖ ≤ C :=
  periodic_bound hd.width hd.length
    (fun y hy => contDiffAt_comp_chart d hd hU hWU hf (d.mem_box_of_abs_lt hy))
    (fun y hy => by rw [chart_add_L d hd (d.mem_box_of_abs_lt hy)])
    (fun y hy => by rw [chart_add_two_pi d hd (d.mem_box_of_abs_lt hy)]) j

/-! ### Flatness on the join -/

/-- The Faà di Bruno bound at one point, for an outer map smooth on an open set. -/
public theorem norm_iteratedFDeriv_comp_le_at {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : F → G} {f : E → F} {U : Set F} {x : E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hf : ContDiffAt ℝ ∞ f x) (hfx : f x ∈ U) (n : ℕ) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨u, hu, hfu⟩ := (contDiffAt_infty.mp hf n).contDiffOn le_rfl (by simp)
  obtain ⟨t, htu, hto, hxt⟩ := mem_nhds_iff.mp hu
  have hft : ContDiffOn ℝ n f t := hfu.mono htu
  set s := t ∩ f ⁻¹' U
  have hso : IsOpen s := hft.continuousOn.isOpen_inter_preimage hto hU
  have hxs : x ∈ s := ⟨hxt, hfx⟩
  have hgn : ContDiffOn ℝ n g U := hg.of_le (by simp)
  have key := norm_iteratedFDerivWithin_comp_le hgn (hft.mono inter_subset_left) le_rfl
    hU.uniqueDiffOn hso.uniqueDiffOn (fun z hz => hz.2) hxs (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hU hfx]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hso hxs]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hso hxs] at key

/-- The departure is smooth on the band. -/
public theorem departure_smooth (d : FlatCollar) (hd : d.Valid) :
    ContDiffOn ℝ ∞ d.departure d.V :=
  hd.frontier.translation.action.generator_smooth.sub
    (contDiff_rotationField d.o d.e).contDiffOn

/-- The departure vanishes to all orders on the join, from the known side below. -/
public theorem departure_flat_leaf (d : FlatCollar) (hd : d.Valid) :
    ∀ x ∈ leaf d.V d.s d.t₀, ∀ i : ℕ, iteratedFDeriv ℝ i d.departure x = 0 := by
  have h := hd.frontier
  obtain ⟨c, hc, hcI⟩ : ∃ c < d.t₀, Ioo c d.t₀ ⊆ d.I := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp h.band.label.interval_open d.t₀ h.mem
    refine ⟨d.t₀ - δ, by linarith, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hmatch : MatchesRotationOn d.V d.s (Ioo c d.t₀) d.Z d.o d.e :=
    fun t ht => hd.below t ⟨hcI ht, ht.2⟩
  intro x hx i
  exact matchesRotationToAllOrders_of_below h.band.label.isOpen h.band.label.smooth
    h.band.label.regular h.translation.action.generator_smooth hc hmatch x hx i

/-- The departure in the chart vanishes to all orders at `r = 0`. -/
public theorem departure_chart_flat (d : FlatCollar) (hd : d.Valid) (m θ : ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun z => d.departure (d.χ z)) (0, m, θ) = 0 := by
  have h0 : ((0, m, θ) : ℝ × ℝ × ℝ) ∈ d.box :=
    ⟨⟨neg_nonpos.mpr hd.width.le, hd.width.le⟩, trivial⟩
  have hV : d.χ (0, m, θ) ∈ d.V := hd.sub (hd.chart _ h0).2.2.1
  have hleaf : d.χ (0, m, θ) ∈ leaf d.V d.s d.t₀ := by
    rw [← hd.central]
    exact ⟨(0, m, θ), ⟨⟨le_rfl, le_rfl⟩, trivial⟩, rfl⟩
  set D : ℝ := 1 + ∑ l ∈ Finset.range (i + 1),
    ‖iteratedFDeriv ℝ l d.χ ((0, m, θ) : ℝ × ℝ × ℝ)‖
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have key := norm_iteratedFDeriv_comp_le_at hd.frontier.band.label.isOpen (departure_smooth d hd)
    (hd.chart _ h0).1 hV i (C := 0) (D := D)
    (fun l _ => by rw [departure_flat_leaf d hd _ hleaf l, norm_zero])
    (fun l h1 hl => by
      have hle : ‖iteratedFDeriv ℝ l d.χ ((0, m, θ) : ℝ × ℝ × ℝ)‖ ≤ D := by
        have := Finset.single_le_sum
          (f := fun l => ‖iteratedFDeriv ℝ l d.χ ((0, m, θ) : ℝ × ℝ × ℝ)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
        linarith
      exact hle.trans (le_self_pow₀ hD1 (by omega)))
  rw [mul_zero, zero_mul] at key
  exact norm_le_zero_iff.mp key

/-! ### Rapid decay of the slab maxima -/

/-- Taylor along the `r`-lines with a vanishing jet at `r = 0`: one derivative per power. -/
theorem flat_strip_bound (ε' : ℝ) (M : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ × ℝ → E} {B : ℝ},
      (∀ y ∈ strip ε', ContDiffAt ℝ ∞ g y) →
      (∀ m θ : ℝ, ∀ i : ℕ, iteratedFDeriv ℝ i g (0, m, θ) = 0) →
      (∀ y ∈ strip ε', ‖iteratedFDeriv ℝ M g y‖ ≤ B) →
      ∀ y ∈ strip ε', ‖g y‖ ≤ B * y.1 ^ M := by
  induction M with
  | zero =>
    intro E _ _ g B _ _ hB y hy
    simpa using hB y hy
  | succ M ih =>
    intro E _ _ g B hs hz hB y hy
    have hd : ∀ y ∈ strip ε', ContDiffAt ℝ ∞ (fderiv ℝ g) y :=
      fun y hy => (hs y hy).fderiv_right (by simp)
    have hDz : ∀ m θ : ℝ, ∀ i : ℕ, iteratedFDeriv ℝ i (fderiv ℝ g) (0, m, θ) = 0 := by
      intro m θ i
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hz m θ (i + 1), norm_zero]
    have hDB : ∀ y ∈ strip ε', ‖iteratedFDeriv ℝ M (fderiv ℝ g) y‖ ≤ B := by
      intro y hy
      rw [norm_iteratedFDeriv_fderiv]
      exact hB y hy
    have h1 := ih hd hDz hDB
    obtain ⟨r, m, θ⟩ := y
    have hr : r ∈ Icc 0 ε' := hy.1
    have hz0 : g (0, m, θ) = 0 := by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), hz m θ 0, norm_zero]
    have hconv : Convex ℝ (strip ε') := (convex_Icc 0 ε').prod convex_univ
    have hz : ((0, m, θ) : ℝ × ℝ × ℝ) ∈ strip ε' := ⟨⟨le_rfl, hr.1.trans hr.2⟩, trivial⟩
    have hseg : segment ℝ ((0, m, θ) : ℝ × ℝ × ℝ) (r, m, θ) ⊆ strip ε' :=
      hconv.segment_subset hz hy
    have hpt : ∀ z ∈ segment ℝ ((0, m, θ) : ℝ × ℝ × ℝ) (r, m, θ), z.1 ≤ r := by
      intro z hz'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz'
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add]
      nlinarith [hr.1]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hz)
    have hmv := (convex_segment ((0, m, θ) : ℝ × ℝ × ℝ) (r, m, θ)).norm_image_sub_le_of_norm_fderiv_le
      (f := g) (C := B * r ^ M)
      (fun z hz' => ((hs z (hseg hz')).differentiableAt (by simp)))
      (fun z hz' => (h1 z (hseg hz')).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hseg hz').1.1 (hpt z hz') M) hB0))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [hz0, sub_zero] at hmv
    have hn : ‖((r, m, θ) : ℝ × ℝ × ℝ) - (0, m, θ)‖ = r := by
      simp [Prod.norm_def, abs_of_nonneg hr.1, hr.1]
    rw [hn] at hmv
    simpa [pow_succ, mul_assoc] using hmv

/-- Rapid decay of the slab maxima for a valid collar. -/
public theorem departure_flat_of_valid (d : FlatCollar) (hd : d.Valid) :
    ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M := by
  intro M
  have hε := hd.width
  obtain ⟨B, hB⟩ := chart_bound d hd hd.frontier.band.label.isOpen hd.sub (departure_smooth d hd) M
  have hs : ∀ y ∈ strip (d.ε / 2), ContDiffAt ℝ ∞ (fun z => d.departure (d.χ z)) y :=
    fun y hy => contDiffAt_comp_chart d hd hd.frontier.band.label.isOpen hd.sub
      (departure_smooth d hd) (mem_box_of_strip d hd (by linarith) hy)
  have hT := flat_strip_bound (d.ε / 2) M hs (departure_chart_flat d hd) hB
  -- the slab maxima are attained, and increase with the slab
  have hatt : ∀ τ ∈ Ioc 0 d.ε, ∃ y ∈ strip τ, ‖d.departure (d.χ y)‖ = d.F τ := by
    intro τ hτ
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := (hd.maximum τ hτ).1
    exact ⟨y, hy, he⟩
  have hmono : ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ d.F d.ε := by
    intro τ hτ
    obtain ⟨y, hy, he⟩ := hatt τ hτ
    rw [← he]
    exact (hd.maximum d.ε ⟨hε, le_rfl⟩).2 ⟨d.χ y, ⟨y, strip_mono' hτ.2 hy, rfl⟩, rfl⟩
  have hFε : 0 ≤ d.F d.ε := by
    obtain ⟨y, -, he⟩ := hatt d.ε ⟨hε, le_rfl⟩
    rw [← he]; exact norm_nonneg _
  refine ⟨max B 0 + d.F d.ε * (2 / d.ε) ^ M + 1, by positivity, fun τ hτ => ?_⟩
  have hτM : 0 ≤ τ ^ M := pow_nonneg hτ.1.le M
  rcases le_or_gt τ (d.ε / 2) with hτs | hτl
  · obtain ⟨y, hy, he⟩ := hatt τ hτ
    have hy' : y ∈ strip (d.ε / 2) := strip_mono' hτs hy
    have := hT y hy'
    rw [← he]
    calc ‖d.departure (d.χ y)‖ ≤ B * y.1 ^ M := this
      _ ≤ max B 0 * τ ^ M := mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ hy.1.1 hy.1.2 M) (pow_nonneg hy.1.1 M) (le_max_right _ _)
      _ ≤ (max B 0 + d.F d.ε * (2 / d.ε) ^ M + 1) * τ ^ M := by
          apply mul_le_mul_of_nonneg_right _ hτM
          have : 0 ≤ d.F d.ε * (2 / d.ε) ^ M := by positivity
          linarith
  · have h1 : (1 : ℝ) ≤ 2 / d.ε * τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    have hpow : (1 : ℝ) ≤ (2 / d.ε) ^ M * τ ^ M := by
      rw [← mul_pow]; exact one_le_pow₀ h1
    calc d.F τ ≤ d.F d.ε := hmono τ hτ
      _ ≤ d.F d.ε * ((2 / d.ε) ^ M * τ ^ M) := le_mul_of_one_le_right hFε hpow
      _ = d.F d.ε * (2 / d.ε) ^ M * τ ^ M := by ring
      _ ≤ (max B 0 + d.F d.ε * (2 / d.ε) ^ M + 1) * τ ^ M := by
          apply mul_le_mul_of_nonneg_right _ hτM
          have : 0 ≤ max B 0 := le_max_right _ _
          linarith

end QS.FlatCollar
