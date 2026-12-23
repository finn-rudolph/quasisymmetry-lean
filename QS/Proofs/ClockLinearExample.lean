module

public import QS.Defs.IndependentClock
import QS.Proofs.ClockLinearExampleInputs
import QS.Proofs.ClockLinearExampleChecks

/-! The two specializations of the first-pair family. -/

public section

namespace QS.ClockLinearExample

open Pressure

/-- The first existential of `IndependentClockDimension`, at A² = 112/85. -/
theorem dimension :
    ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
      d.AnalyticOn Set.univ ∧ P4 d Set.univ ∧
      0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 ∧
      d.profiles.pp = 0 ∧ d.profiles.pp2 = 0 ∧ d.profiles.pp4 = 0 ∧
      IsAlgebraic (d.pairClockField 0) (taylorAt d.k 0) ∧
      d.modes.a 1 1 0 = 0 ∧ d.modes.AbsentOn Set.univ 2 2 ∧
      ∀ l : ℝ, 0 < d.Gc l ∧ d.modes.ActiveAt l 1 1 := by
  have hp : (slope (radiusSq false) : ℝ) = 0 := by
    exact_mod_cast (show slope (radiusSq false) = 0 by decide +kernel)
  exact ⟨exampleData false, regular false, compatible false, analytic false,
    p4 false (Bool.and_eq_true_iff.mp lower_rows).1, pos false, speed false, hp, rfl, rfl,
    (clocks false 0).1, turn false, fun _ _ => ⟨rfl, rfl⟩,
    fun l => ⟨gc_pos false l, active false 1 (V_pos false).ne' l⟩⟩

/-- The first existential of `IndependentClockExclusion`, at A² = 5308912/2419885.
The same arclength point witnesses both failures beyond C₄₃. -/
theorem exclusion :
    ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
      d.AnalyticOn Set.univ ∧ d.MovesOn Set.univ ∧ P4 d Set.univ ∧
      (∀ l : ℝ, C d 4 3 l = 0) ∧ (∃ l : ℝ, C d 4 2 l ≠ 0) ∧ (∃ l : ℝ, Q d 4 l ≠ 0) ∧
      IsAlgebraic (d.pairClockField 0) (taylorAt d.k 0) ∧
      IsAlgebraic (d.clockField 0) (taylorAt d.k 0) ∧
      0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 ∧ 0 < d.profiles.pp ∧
      d.modes.AbsentOn Set.univ 2 2 ∧ d.modes.AbsentOn Set.univ 3 3 ∧
      ∀ l : ℝ, d.modes.ActiveAt l 1 1 ∧ d.modes.ActiveAt l 3 1 := by
  have hp : 0 < (slope (radiusSq true) : ℝ) := by
    exact_mod_cast (show 0 < slope (radiusSq true) by decide +kernel)
  obtain ⟨l,hl⟩ := sample_exists
  obtain ⟨h43,h42,h4⟩ := lifted_rows upper_rows l hl
  exact ⟨exampleData true, regular true, compatible true, analytic true, moving true,
    p4 true (Bool.and_eq_true_iff.mp lower_rows).2, h43, ⟨l,h42⟩, ⟨l,h4⟩,
    (clocks true 0).1, (clocks true 0).2, pos true, speed true, hp,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun s => ⟨active true 1 (V_pos true).ne' s, active true 3 W_ne s⟩⟩

end QS.ClockLinearExample
