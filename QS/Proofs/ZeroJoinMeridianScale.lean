module

public import QS.Proofs.ZeroJoinMeridianSegments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Flatness on a compact joining leaf gives F ≤ εⁿ for every fixed n and
small positive ε. This also covers the case F = 0. -/

@[expose] public section

namespace QS.Meridian

open Set Filter Topology
open scoped ContDiff

variable {S C U : Set E3} {D : ℝ → Set E3}

/-- Uniform constants in the flat Taylor estimate. The segment, including
its two ends, need only lie in the fixed compact set. -/
theorem flat_segment_bound (ho : IsOpen U) (hc : IsCompact C) (hCU : C ⊆ U) (m : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E3 → E},
      ContDiffOn ℝ ∞ v U → (∀ z ∈ S, ∀ i : ℕ, iteratedFDeriv ℝ i v z = 0) →
      ∃ L ≥ 0, ∀ z ∈ S, ∀ x : E3, segment ℝ z x ⊆ C → ‖v x‖ ≤ L * ‖x - z‖ ^ m := by
  induction m with
  | zero =>
    intro E _ _ v hv _
    obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn (hv.continuousOn.mono hCU)
    refine ⟨max L 0, le_max_right _ _, fun _ _ x hx => ?_⟩
    rw [pow_zero, mul_one]
    exact (hL _ (hx (right_mem_segment ..))).trans (le_max_left _ _)
  | succ m ih =>
    intro E _ _ v hv hz
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ v) U := hv.fderiv_of_isOpen ho (by simp)
    obtain ⟨L, hL, hB⟩ := ih hd (fun z h i => by
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hz z h, norm_zero])
    refine ⟨L, hL, fun z h x hx => ?_⟩
    have hvz : v z = 0 := by rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), hz z h, norm_zero]
    rw [pow_succ, ← mul_assoc, ← sub_zero (v x), ← hvz]
    refine (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hv.contDiffAt (ho.mem_nhds (hCU (hx hy)))).differentiableAt (by simp))
      (fun y hy => ?_) (left_mem_segment ..) (right_mem_segment ..)
    exact (hB z h y (((convex_segment z x).segment_subset (left_mem_segment ..) hy).trans hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hy) m) hL)

/-- F, the supremum of Euclidean norms on a closed slab. -/
noncomputable def amplitude {E : Type} [NormedAddCommGroup E] (D : ℝ → Set E3)
    (v : E3 → E) (ε : ℝ) : ℝ := sSup (insert 0 ((fun y => ‖v y‖) '' D ε))

/-- Scales below every power of ε, including identically zero scales. -/
structure Rapid (F : ℝ → ℝ) : Prop where
  nonneg : ∀ ε, 0 ≤ F ε
  small : ∀ n : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≤ ε ^ n

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E3 → E}

omit [NormedSpace ℝ E] in
theorem amplitude_le {ε M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ D ε, ‖v x‖ ≤ M) :
    amplitude D v ε ≤ M := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact hM
  · exact hb x hx

namespace Slabs

variable (h : Slabs S C U D)
include h

omit [NormedSpace ℝ E] in
theorem amplitude_bounds (hv : ContinuousOn v U) (ε : ℝ) :
    0 ≤ amplitude D v ε ∧ ∀ x ∈ D ε, ‖v x‖ ≤ amplitude D v ε := by
  obtain ⟨L, hL⟩ := h.compact.exists_bound_of_continuousOn (hv.mono h.inside)
  have hb : BddAbove (insert 0 ((fun y => ‖v y‖) '' D ε)) := by
    refine ⟨max L 0, ?_⟩
    rintro _ (rfl | ⟨y, hy, rfl⟩)
    · exact le_max_right _ _
    · exact (hL y (h.subset ε hy)).trans (le_max_left _ _)
  exact ⟨le_csSup hb (mem_insert _ _), fun x hx => le_csSup hb
    (mem_insert_of_mem _ (mem_image_of_mem _ hx))⟩

theorem rapid_amplitude (hv : ContDiffOn ℝ ∞ v U)
    (hz : ∀ z ∈ S, ∀ i : ℕ, iteratedFDeriv ℝ i v z = 0) :
    Rapid (amplitude D v) := by
  refine ⟨fun ε => (h.amplitude_bounds hv.continuousOn ε).1, fun n => ?_⟩
  obtain ⟨M, hM, hm⟩ := h.reach
  obtain ⟨L, hL, hb⟩ := flat_segment_bound h.isOpen h.compact h.inside (n+1) hv hz
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L * M^(n+1) * ε < 1 := by
    have h0 : Tendsto (fun ε => L * M^(n+1) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := L * M^(n+1))).mul
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact h0.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hm, he] with ε (hε : 0 < ε) hseg he'
  refine amplitude_le (by positivity) fun x hx => ?_
  obtain ⟨z, hz', hd, hs⟩ := hseg x hx
  calc ‖v x‖ ≤ L * ‖x-z‖ ^ (n+1) := hb z hz' x hs
    _ ≤ L * (M*ε)^(n+1) := by gcongr
    _ = (L * M^(n+1) * ε) * ε^n := by rw [mul_pow, pow_succ ε]; ring
    _ ≤ ε^n := mul_le_of_le_one_left (by positivity) he'.le

end Slabs

theorem Rapid.toInterpolation {F : ℝ → ℝ} (h : Rapid F) : JoinInterpolation.Rapid F :=
  ⟨Eventually.of_forall h.nonneg, h.small⟩

end QS.Meridian
