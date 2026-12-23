module

public import QS.Proofs.IsoFixedPeriod
public import QS.Proofs.ZeroJoinFixedNormalize
import Mathlib.Topology.Order.LeftRightNhds

/-! A violating slab gives a strictly positive normalization, by the
maximum of the six-component norm. As in ZeroJoinFixedNormalize, take
an ultrafilter through these slabs. Every component has zero limit at
the maximizing points, contradicting their normalized norm one. -/

public section

namespace QS.Meridian.Fixed.Family

open Set Filter Topology

variable (b : Family .nonzero)

theorem state_bound (loss : ℝ) (hl : 0 < loss) (hu : loss ≤ 1 / 2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ b.D ε, ‖b.state 1 x‖ ≤ b.F ε ^ (3 / 2 - loss) := by
  simpa only [one_mul] using
    b.state_bound_of_zero loss hl hu (fun _ p => p.state_zero_nonzero) 1 one_pos

/-- Five modes suffice for the estimate in `IsodynamicJoinFixedModes`. The adjustable loss absorbs
the constants. -/
theorem five (τ : ℝ) (hτ : 0 < τ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ x ∈ b.D ε,
      ‖b.f.mode (b.f.y b.v) x b.n‖ + ‖b.f.mode (b.f.d b.v) x b.n‖ +
      ‖b.f.mode (b.f.u b.v) x b.n‖ + ‖b.f.mode (along b.f.P (b.f.d b.v)) x b.n‖ +
      ‖b.f.mode b.H x b.n‖ ≤
        if b.F ε = 0 then 0 else 5 * b.F ε ^ ((3:ℝ) / 2 - τ) := by
  let δ := min τ (1/2)
  have hδ : 0 < δ := lt_min hτ (by norm_num)
  have hu : δ ≤ 1 / 2 := min_le_right _ _
  have small := b.state_bound δ hδ hu
  obtain ⟨ε₀,hε₀,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (small.and (b.data.estimates.rapid.small 0))
  refine ⟨ε₀,hε₀,fun ε hε x hx => ?_⟩
  let w := b.F ε ^ (3/2 - δ)
  have hs : ‖b.state 1 x‖ ≤ w := (hh hε).1 x hx
  calc _ ≤ w + w + w + w + w :=
          add_le_add (add_le_add (add_le_add (add_le_add (b.coord hs 0) (b.coord hs 1))
            (b.coord hs 2)) (b.coord hs 3)) (b.coord hs 4)
    _ = 5 * w := by ring
    _ ≤ _ := by
      split_ifs with h
      · simp only [w,h,Real.zero_rpow (show 3/2 - δ ≠ 0 by linarith),mul_zero,le_refl]
      have hp := lt_of_le_of_ne (show 0 ≤ b.F ε from b.data.estimates.rapid.nonneg _) (Ne.symm h)
      have hle : b.F ε ≤ 1 := by simpa only [F, pow_zero] using (hh hε).2
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hle
        (sub_le_sub_left (min_le_left _ _) _)) (by norm_num)

end QS.Meridian.Fixed.Family
