module

public import QS.Lib.ParticularPlaceCurve
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! A real scalar used to exclude the exceptional angular singularity. -/

public section

namespace QS.IndependentClock

open LaurentSeries TaylorField

theorem slope_scale :
    ∃ c : ℂ⸨X⸩, laurentConj c = c ∧ 145*c^2 = 117 := by
  let u := Real.sqrt (117/145)
  have hu : 145*u^2 = 117 := by
    rw [show u^2 = 117/145 from Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨HahnSeries.C (u:ℂ),?_,?_⟩
  · ext j
    simp only [coeff_laurentMap,HahnSeries.C_apply,HahnSeries.coeff_single]
    split_ifs <;> simp
  have hc : (145:ℂ)*(u:ℂ)^2 = 117 := by exact_mod_cast hu
  simpa only [map_mul,map_pow,map_ofNat] using congrArg (HahnSeries.C (Γ := ℤ)) hc

end QS.IndependentClock
