module

public import QS.Proofs.IndependentClockDimensionThird
public import QS.Lib.IndependentClockDimensionExclusion
public import QS.Lib.IndependentClockDimensionRealSlope
import Mathlib.Tactic.LinearCombination

/-! Apply the two pole comparisons to the actual real Taylor germ. No assumption on the norm
beyond nonvanishing is needed here. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar ActiveClock.LogOrder IntermediateField
  LaurentSeries
open PressurePlace (realField adjoin_C)

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

private theorem exceptional {a : ℂ⸨X⸩} (ha : laurentConj a = a) :
    117*a^2+145 ≠ 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  obtain ⟨c,hc,hs⟩ := slope_scale
  intro he
  apply no_real_isotropic (a := c*a) (by rw [map_mul,hc,ha])
  linear_combination he/145+a^2*hs/145

theorem base_extension (d : PressureData) (s : ℝ) :
    realField (base d s) ≤ Extension (realField (d.pairClockField s)) (taylorAt d.k s) := by
  rw [base,adjoin_C]
  apply adjoin_le_iff.mpr
  rintro z (rfl | rfl | hz)
  · exact base_le (show PressurePlace.ii ∈ realField (d.pairClockField s)
      from (d.pairClockField s).algebraMap_mem _)
  · exact variable_mem
  rw [Set.mem_singleton_iff.mp hz]
  exact base_le (pairClock_mem d s : d.pairClockAt s ∈ realField (d.pairClockField s))

theorem clock_closed (d : PressureData) (s : ℝ) :
    ∀ z ∈ d.pairClockField s, derivative ℂ z ∈ tilt d s := by
  apply laurentD.adjoin_mem ((clock_le_base d s).trans (base_le_tilt d s)) (D_C_mem _)
  intro z hz
  rw [Set.mem_singleton_iff.mp hz,pairClock_D]
  exact mul_mem (C_mem _ _) (base_le_tilt d s (clock_mem_base d s))

variable {o : ℂ⸨X⸩ → ℚ} {a b : ℂ⸨X⸩}

theorem BoundedLine.point_le (l : BoundedLine d s o a b) :
    realField (pointField d s) ≤ Extension (realField (tilt d s)) (taylorAt d.pD s) := by
  have ht := base_le_tilt d s
  rw [pointField,adjoin_C]
  apply adjoin_le_iff.mpr
  rintro z (rfl | rfl | rfl | rfl | rfl | hz)
  · exact base_le (show PressurePlace.ii ∈ realField (tilt d s) from (tilt d s).algebraMap_mem _)
  · exact base_le (show d.pairClockAt s ∈ realField (tilt d s) from ht (clock_mem_base d s))
  · exact base_le (show taylorAt d.k s ∈ realField (tilt d s) from ht (k_mem_base d s))
  · exact base_le (show taylorAt d.x s ∈ realField (tilt d s) from x_mem_tilt d s)
  · exact variable_mem
  rw [Set.mem_singleton_iff.mp hz]
  change polarPoint d s 12 ∈ _
  rw [l.line.eqn]
  exact add_mem (mul_mem (base_le (show a ∈ realField (tilt d s) from l.line.slope))
    variable_mem) (base_le (show b ∈ realField (tilt d s) from l.line.intercept))

theorem BoundedLine.input (l : BoundedLine d s o a b) (h : Chart d J s) :
    Pole.Input (realField (tilt d s)) (polarPoint d s) laurentD.intDeriv o a b := by
  refine ⟨⟨l.line.toNormal,l.line.coeff,l.line.deriv,l.line.slope,l.line.intercept,l.line.eqn,
    l.line.unit⟩,?_,h.fixed,?_,?_,exceptional l.realSlope⟩
  · intro c
    rw [PressurePlace.mapR]
    exact D_const _
  · exact algebraic_mono l.point_le (h.rates h.norm_ne).1
  · exact algebraic_mono l.point_le (h.rates h.norm_ne).2

theorem no_free_p (h : Chart d J s) (hx : IsAlgebraic (base d s) (taylorAt d.x s)) :
    IsAlgebraic (tilt d s) (taylorAt d.pD s) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  by_contra hp
  obtain ⟨o,a,b,l⟩ := bounded_line h hx hp
  exact (l.input h).exclude (E := realField (d.pairClockField s)) (B := realField (base d s))
    (clock_le_base d s) (base_le_tilt d s) (k_mem_base d s) (base_extension d s)
    h.independent (clock_closed d s) (tilt_algebraic hx)

theorem third_bound (h : Chart d J s) : ThirdBound d s :=
  fun _ hx hp => hp (no_free_p h hx)

end QS.IndependentClock
