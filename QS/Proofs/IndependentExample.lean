module

public import QS.Statements.IndependentClockDimension_witness
import QS.Lib.IndependentExample
import QS.Lib.ActiveClockFieldTaylor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The independent example of `IndependentClockDimension`

Use exponential curvature, unit tilt slope and the negative speed of
the six oscillators in the second witness of `PressureRows`. Riccati determines the
torsion. No reconstructed row is required here.
-/

namespace QS.IndependentExample

open Pressure ActiveClock LaurentSeries

private noncomputable def exampleData : PressureData where
  profiles := {
    b := fun _ _ => 0
    g := 1
    n := -1
    I₂ := 0
    I₄ := 0
    I₆ := 0
    j₂ := 0
    j₄ := 0
    pp := 0
    pp2 := 0
    pp4 := 0 }
  k := Real.exp
  τ := fun l => ((Real.exp l ^ 2)⁻¹ + Real.exp l ^ 2 * l ^ 2) / 2
  σ := id
  modes := {
    a := fun _ m l => Real.cos (m * l)
    b := fun _ m l => -Real.sin (m * l) }

private theorem analytic : exampleData.AnalyticOn Set.univ := by
  refine ⟨analyticOnNhd_rexp, ?_, fun _ _ => analyticAt_id⟩
  intro l _
  have h := (analyticAt_rexp (x := l)).pow 2
  exact ((h.inv (pow_ne_zero _ (Real.exp_pos l).ne')).add
    (h.mul (analyticAt_id.pow 2))).div_const

private theorem riccati : exampleData.RiccatiOn Set.univ := by
  intro l _
  simp only [exampleData, PressureData.kSq, deriv_id, id_eq]
  ring

/-- The angular phases advance at signed frequency −m for every tested slot. -/
private theorem oscillates (j m : ℕ) :
    exampleData.modes.OscillatesOn exampleData.profiles.n Set.univ j m := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [exampleData]; fun_prop
  · simp only [exampleData]; fun_prop
  intro l _
  have hm := (hasDerivAt_id' l).const_mul (m : ℝ)
  simp only [exampleData, hm.cos.deriv, hm.sin.fun_neg.deriv]
  constructor <;> ring

private theorem regular : exampleData.RegularOn Set.univ where
  isOpen := isOpen_univ
  transverse := by norm_num [exampleData]
  positive := fun l _ => Real.exp_pos l
  curvature := analytic.1.contDiffOn_of_completeSpace
  torsion := analytic.2.1.contDiffOn_of_completeSpace
  tilt := analytic.2.2.contDiffOn_of_completeSpace
  modes := fun j m _ _ => oscillates j m

private theorem compatible : exampleData.CompatibleOn Set.univ := by
  refine ⟨zero_lt_one, rfl, Or.inr ⟨rfl, rfl, -1, 1, ?_, ?_⟩⟩
  · norm_num [IsReducedSpeed, exampleData]
  · exact fun _ m _ _ h => (h (one_dvd m)).elim

/-- Both clocks have positive frequency one, even though n = −1. -/
private theorem clocks (s : ℝ) : exampleData.pairClockAt s = exampleData.clockAt s := by
  have hf : |exampleData.profiles.n| = exampleData.profiles.g⁻¹ := by norm_num [exampleData]
  unfold PressureData.pairClockAt PressureData.clockAt
  rw [hf]

private theorem independent (s : ℝ) :
    Transcendental (exampleData.pairClockField s) (taylorAt exampleData.k s) ∧
    Transcendental (IntermediateField.adjoin ℂ {taylorAt exampleData.k s, exampleData.pairClockAt s})
      (taylorAt exampleData.x s) := by
  unfold PressureData.pairClockField
  rw [clocks]
  apply transcendental
  · have hx : exampleData.x = id := by
      funext l
      simp [PressureData.x, exampleData]
    rw [hx, ← taylor_deriv, deriv_id', taylor_const, Complex.ofReal_one, map_one]
  · change derivative ℂ (taylorAt Real.exp s) = taylorAt Real.exp s
    rw [← taylor_deriv, Real.deriv_exp]
  · exact taylor_ne_zero (Real.exp_pos s).ne'
  · rw [clock_D, show exampleData.profiles.g = 1 from rfl, inv_one, Complex.ofReal_one, mul_one]
  · exact clock_ne_zero _ _

/-- The second existential of `IndependentClockDimension_witness`. -/
public theorem witness :
    ∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
      d.AnalyticOn Set.univ ∧ d.RiccatiOn Set.univ ∧
      d.profiles.g = 1 ∧ d.profiles.n = -1 ∧
      d.profiles.pp = 0 ∧ d.profiles.pp2 = 0 ∧ d.profiles.pp4 = 0 ∧
      Transcendental (d.pairClockField 0) (taylorAt d.k 0) ∧
      Transcendental (IntermediateField.adjoin ℂ {taylorAt d.k 0, d.pairClockAt 0})
        (taylorAt d.x 0) ∧
      ∀ j m : ℕ, j ≤ 4 → TransportPairs.slot j m →
        ∀ l : ℝ, d.modes.a j m l ^ 2 + d.modes.b j m l ^ 2 = 1 := by
  refine ⟨exampleData, regular, compatible, analytic, riccati, rfl, rfl, rfl, rfl, rfl,
    (independent 0).1, (independent 0).2, ?_⟩
  intro j m _ _ l
  simp only [exampleData, neg_sq, Real.cos_sq_add_sin_sq]

end QS.IndependentExample
