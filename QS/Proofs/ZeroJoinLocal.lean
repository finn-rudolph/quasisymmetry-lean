module

public import QS.Proofs.ZeroJoinEstimates
public import QS.Proofs.ZeroJoinFixed
public import QS.Proofs.ZeroJoinHigh
import QS.Proofs.ZeroJoinMean
import QS.Proofs.ZeroJoinLeaves
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Thickening

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). The global estimate and the local
conclusion.

`eq_zero_on_slab_of_modes` is the summation: the zero mode, the finitely many fixed modes
`0 < |n| ≤ n₀` and the high modes `|n| > n₀`, each `o(F)` with the summable weight
`1/(1+n²)`, give `sup_{D_ε} |v| ≤ F/2` for one small `ε`, hence `v = 0` there. It is stated
for any field `v` and any invariant compact leaf, with the three estimates as hypotheses.
`JoinSetting.local_rotation` applies this summation with the common mean and
high-mode bounds. Only the four tests and the fixed-mode estimate vary. -/

public section

namespace QS

open Filter Topology Set Metric Real

/-- **The global estimate.** The three mode estimates at one side force `v = 0` on a slab. -/
theorem eq_zero_on_slab_of_modes {o e : E3} (he : ‖e‖ = 1) {S : Set E3} (hScpt : IsCompact S)
    (hS : ∀ x ∈ S, ∀ φ, rotatePoint o e φ x ∈ S) {Ψ : E3 → ℝ} {c r τ : ℝ} {v : E3 → E3}
    (hv : ContinuousOn v (cthickening r S)) {n₀ : ℕ}
    (h0 : ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
      (∀ y ∈ joinSlab S o e Ψ c r τ ε, ∀ i, |v y i| ≤ M) →
      ∀ x ∈ joinSlab S o e Ψ c r τ ε, ∀ i, ‖azimuthalMode o e v x i 0‖ ≤ η * M)
    (h1 : ∀ n : ℤ, n ≠ 0 → ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
      (∀ y ∈ joinSlab S o e Ψ c r τ ε, ∀ i, |v y i| ≤ M) →
      ∀ x ∈ joinSlab S o e Ψ c r τ ε, ∀ i, ‖azimuthalMode o e v x i n‖ ≤ η * M)
    (h2 : ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
      (∀ y ∈ joinSlab S o e Ψ c r τ ε, ∀ i, |v y i| ≤ M) →
      ∀ x ∈ joinSlab S o e Ψ c r τ ε, ∀ i, ∀ n : ℤ, n ≠ 0 → (n₀ : ℤ) ≤ |n| →
        ‖azimuthalMode o e v x i n‖ ≤ η * M / (n : ℝ) ^ 2) :
    ∃ ε > 0, ∀ x ∈ joinSlab S o e Ψ c r τ ε, v x = 0 := by
  set Wt := ∑' n : ℤ, modeWeight n with hWt
  have hWt0 : 0 ≤ Wt := tsum_nonneg fun n => (modeWeight_pos n).le
  set b := 1 / (2 * (Wt + 1)) with hbdef
  have hb : 0 < b := by positivity
  have hsmall : b * Wt ≤ 1 / 2 := by
    rw [hbdef, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ev : ∀ {Q : ℝ → Prop}, (∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, Q ε) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε :=
    fun ⟨_, hε₀, hQ⟩ => Filter.mem_of_superset (Ioc_mem_nhdsGT hε₀) hQ
  have hη₁ : 0 < b / (1 + (n₀ : ℝ) ^ 2) := by positivity
  have hη₂ : 0 < b / 2 := by positivity
  have E0 := ev (h0 b hb)
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.Icc (-(n₀ : ℤ)) n₀, n ≠ 0 →
      ∀ M : ℝ, (∀ y ∈ joinSlab S o e Ψ c r τ ε, ∀ i, |v y i| ≤ M) →
      ∀ x ∈ joinSlab S o e Ψ c r τ ε, ∀ i,
        ‖azimuthalMode o e v x i n‖ ≤ b / (1 + (n₀ : ℝ) ^ 2) * M := by
    refine (Filter.eventually_all_finset _).2 fun n _ => ?_
    by_cases hn : n = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hn h
    · filter_upwards [ev (h1 n hn _ hη₁)] with ε hε _ using hε
  have E2 := ev (h2 (b / 2) hη₂)
  obtain ⟨ε, hε0, hε1, hε2, hεpos⟩ :=
    (E0.and (E1.and (E2.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0)))).exists
  refine ⟨ε, hεpos, ?_⟩
  have hDsub : joinSlab S o e Ψ c r τ ε ⊆ cthickening r S := fun x hx => hx.1
  obtain ⟨C, hC⟩ := hScpt.cthickening.exists_bound_of_continuousOn hv
  refine eq_zero_of_mode_bounds (fun x hx φ => rotatePoint_mem_joinSlab he hS hx φ)
    (hv.mono hDsub) ⟨C, fun y hy i => ?_⟩ (b := b) hsmall ?_
  · exact (PiLp.norm_apply_le (v y) i).trans (hC y (hDsub hy))
  intro M hM x hx i n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx i)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [modeWeight_zero, mul_one]
    exact hε0 M hM x hx i
  rcases le_or_gt |n| n₀ with hle | hlt
  · have hmem : n ∈ Finset.Icc (-(n₀ : ℤ)) n₀ := Finset.mem_Icc.2 (abs_le.1 hle)
    calc ‖azimuthalMode o e v x i n‖ ≤ b / (1 + (n₀ : ℝ) ^ 2) * M := hε1 n hmem hn M hM x hx i
      _ = b * M * (1 / (1 + (n₀ : ℝ) ^ 2)) := by ring
      _ ≤ b * M * modeWeight n :=
        mul_le_mul_of_nonneg_left (le_modeWeight_of_abs_le hle) (by positivity)
  · calc ‖azimuthalMode o e v x i n‖ ≤ b / 2 * M / (n : ℝ) ^ 2 := hε2 M hM x hx i n hn hlt.le
      _ = b * M / 2 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ b * M / 2 * (2 * modeWeight n) :=
        mul_le_mul_of_nonneg_left (inv_sq_le_two_modeWeight hn) (by positivity)
      _ = b * M * modeWeight n := by ring

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- Local vanishing from the reference, the four tests and the fixed modes. -/
theorem JoinSetting.local_rotation (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {c r₀ : ℝ} {α : ℝ → ℝ} {U : Set E3} (hc : ∀ x ∈ leaf V s t₀, Ψ x = c)
    (ha : (Meridian.reference o e Ψ α).Adapted U V Ψ s A) (hr₀ : 0 < r₀)
    (hin : ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      Meridian.Inputs (Meridian.reference o e Ψ α) (leaf V s t₀)
        (cthickening r (leaf V s t₀)) U (joinSlab (leaf V s t₀) o e Ψ c r τ)
        (K - rotationField o e) B Ψ (currentDefect B Φ))
    (tests : ∀ x ∈ leaf V s t₀, Meridian.High.Tests (Meridian.reference o e Ψ α) x)
    (fixed : ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ n : ℤ, n ≠ 0 →
      ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
        (∀ y ∈ joinSlab (leaf V s t₀) o e Ψ c r τ ε, ∀ i,
          |(K - rotationField o e) y i| ≤ M) →
        ∀ x ∈ joinSlab (leaf V s t₀) o e Ψ c r τ ε, ∀ i,
          ‖azimuthalMode o e (K - rotationField o e) x i n‖ ≤ η * M) :
    ∃ W : Set E3, IsOpen W ∧ leaf V s t₀ ⊆ W ∧
      ∀ x ∈ W, K x = rotationField o e x := by
  obtain ⟨r₁, hr₁, H0⟩ := h.mean_mode hc
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hr0 : r ∈ Ioc 0 r₀ := ⟨hr, min_le_left _ _⟩
  have hrV := (hin r hr0 1 (Or.inl rfl)).slabs.inside.trans ha.subset
  have hv := (h.action.action.generator_smooth.continuousOn.sub
    (contDiff_rotationField o e).continuous.continuousOn).mono hrV
  obtain ⟨W, hWo, hSW, -, hW⟩ := exists_open_of_slabs h.unit
    h.action.primitive.smooth.continuousOn h.leaf_rotates hr hrV hc
    (v := K - rotationField o e) fun τ hτ => by
      obtain ⟨n₀, hn₀⟩ := (h.uniform ha (hin r hr0 τ hτ) tests).cartesian
      exact eq_zero_on_slab_of_modes h.unit (h.band.label.compact _ h.mem) h.leaf_rotates hv
        (H0 r ⟨hr, min_le_right _ _⟩ τ hτ) (fixed r hr0 τ hτ) hn₀
  exact ⟨W, hWo, hSW, fun x hx => sub_eq_zero.1 (hW x hx)⟩

/-- The collar from a neighbourhood: if `K = R` on an open set containing the joining leaf,
then on all full leaves of a two-sided open interval around `t₀` inside `D`. -/
theorem collar_of_open {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) {K : E3 → E3} {o e : E3} {D : Set ℝ}
    (hD : IsBandInterval I D) {t₀ : ℝ} (ht₀ : t₀ ∈ D) {W : Set E3} (hW : IsOpen W)
    (hSW : leaf V s t₀ ⊆ W) (hKW : ∀ x ∈ W, K x = rotationField o e x) :
    ∃ E : Set ℝ, IsBandInterval D E ∧ t₀ ∈ E ∧ MatchesRotationOn V s E K o e := by
  obtain ⟨δ, hδ, hleaf⟩ := leaves_subset_of_open band (hD.1 ht₀) hW hSW
  obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1 hD.2.1 t₀ ht₀
  set ρ := min δ δ'
  have hρ : 0 < ρ := lt_min hδ hδ'
  have hmem : t₀ ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
  refine ⟨Set.Ioo (t₀ - ρ) (t₀ + ρ), ⟨fun t ht => hball ?_, isOpen_Ioo, Set.ordConnected_Ioo,
    ⟨t₀, hmem⟩⟩, hmem, fun t ht x hx => hKW x (hleaf t ?_ hx)⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right δ δ']
  · rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left δ δ']

end QS
