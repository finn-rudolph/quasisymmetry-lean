module

public import QS.Defs.PressureArc
import QS.Proofs.QuarticRigidityLower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Replace just the two degree-four pairs with unit oscillators. All P5
rows agree after suppressing degree four, even with arbitrary earlier pairs. -/

@[expose] public section

namespace QS.QuarticExample

noncomputable section

def activate (d : PressureData) : PressureData :=
  { d with modes := {
    a := fun j m => if j = 4 ∧ (m = 2 ∨ m = 4) then
      fun l => Real.cos (m * d.profiles.n * l) else d.modes.a j m
    b := fun j m => if j = 4 ∧ (m = 2 ∨ m = 4) then
      fun l => Real.sin (m * d.profiles.n * l) else d.modes.b j m } }

variable {d : PressureData} {J : Set ℝ}

theorem activate_regular (h : d.RegularOn J) : (activate d).RegularOn J := by
  refine ⟨h.isOpen, h.transverse, h.positive, h.curvature, h.torsion, h.tilt, ?_⟩
  intro j m hj hm
  by_cases hi : j = 4 ∧ (m = 2 ∨ m = 4)
  · simp only [TransportPairs.OscillatesOn, activate, hi, true_and, ite_true]
    refine ⟨by fun_prop, by fun_prop, fun l _ => ?_⟩
    have hu := (hasDerivAt_id' l).const_mul ((m : ℝ) * d.profiles.n)
    rw [hu.cos.deriv, hu.sin.deriv]
    constructor <;> ring
  · simpa only [TransportPairs.OscillatesOn, activate, hi, ite_false] using h.modes j m hj hm

theorem activate_particular (h : d.ParticularThrough J 3) : (activate d).ParticularThrough J 3 := by
  intro j m hj hm
  simpa only [TransportPairs.AbsentOn, activate, show j ≠ 4 by omega, false_and, ite_false]
    using h j m hj hm

theorem activate_P5 (h : Pressure.P5 d J) : Pressure.P5 (activate d) J := by
  have e : (activate d).without 4 = d.without 4 := by
    unfold PressureData.without TransportPairs.without activate
    congr 2 <;> funext j m <;> by_cases hj : j = 4 <;> simp [hj]
  rw [Quartic.lower_P5, e]
  exact (Quartic.lower_P5 d J).mp h

theorem activate_unit (d : PressureData) (l : ℝ) :
    (activate d).modes.a 4 2 l ^ 2 + (activate d).modes.b 4 2 l ^ 2 = 1 ∧
    (activate d).modes.a 4 4 l ^ 2 + (activate d).modes.b 4 4 l ^ 2 = 1 := by
  simp [activate, Real.cos_sq_add_sin_sq]

end
end QS.QuarticExample
