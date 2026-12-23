module

public import QS.Proofs.ClockQuadraticExampleGeometry
public import QS.Defs.IndependentClock
import QS.Proofs.IndependentClockDimensionClock
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! No trigonometric series calculation is necessary. Recover k² from
the transported b₂₂ at every center. At speed 1/2 the arclength clock is
the square of the pair clock, with the phase at that center included. -/

public section

namespace QS.ClockQuadraticExample.Parameters

open ActiveClock IndependentClock Pressure IntermediateField

variable {t : ℝ} (p : Parameters t)
include p

theorem square_mem (s : ℝ) :
    taylorAt (exampleData t).k s ^ 2 ∈ (exampleData t).clockField s := by
  let d := exampleData t
  have hr : d.RegularOn Set.univ := QuarticExample.activate_regular p.forced_regular
  have hk := (contDiffOn_univ.mp hr.curvature).contDiffAt (x := s)
  have hm := (modes_mem (d := d) hr p.compatible (Set.mem_univ s)
    (j := 2) (m := 2) (by decide) (by unfold TransportPairs.slot; decide)).2
  have hb : (fun l => d.k l ^ 2) = fun l => A t + (V t)⁻¹ * d.modes.b 2 2 l := by
    funext l
    change d.k l ^ 2 = A t + (V t)⁻¹ * (V t * (d.k l ^ 2 - A t))
    rw [inv_mul_cancel_left₀ p.amplitude.ne', add_sub_cancel]
  have hs := (contDiffOn_univ.mp
    (hr.modes 2 2 (by decide) (by unfold TransportPairs.slot; decide)).2.1).contDiffAt (x := s)
  rw [← taylor_pow hk, hb, taylor_add contDiffAt_const (contDiffAt_const.mul hs),
    taylor_const, taylor_const_mul]
  exact add_mem (C_mem _ _) (mul_mem (C_mem _ _) hm)

theorem clocks (s : ℝ) :
    IsAlgebraic ((exampleData t).pairClockField s) (taylorAt (exampleData t).k s) ∧
    IsAlgebraic ((exampleData t).clockField s) (taylorAt (exampleData t).k s) := by
  have he := common_power p.compatible.1 p.reduced s
  rw [show (1 : ℤ).natAbs = 1 by rfl, pow_one] at he
  have hle : (exampleData t).clockField s ≤ (exampleData t).pairClockField s := by
    apply adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff, ← he]
    exact pow_mem (pairClock_mem _ _) _
  have hu := IsAlgebraic.of_pow (by decide : 0 < 2) (algebraic_of_mem (p.square_mem s))
  exact ⟨algebraic_mono hle hu, hu⟩

end QS.ClockQuadraticExample.Parameters
