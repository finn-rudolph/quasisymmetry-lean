module

public import QS.Statements.PressureRows_witness
import QS.Proofs.RadialTransportWitnessDisk
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Witnesses of `PressureRows`. The gauged equilibrium comes from `DefiniteBoozerDisk` and
`RadialTransport`. The six oscillators test only the inputs of the increment identities, with
no claim that P6 holds. -/

namespace QS.RadialTransportWitness

/-- The data of `statements/PressureRows.md`. Only admissible slots through degree four are read. -/
private noncomputable def clockData : PressureData where
  profiles := {
    b := fun _ _ => 0
    g := 1
    n := -1
    I₂ := -1
    I₄ := 0
    I₆ := 0
    j₂ := 0
    j₄ := 0
    pp := 0
    pp2 := 0
    pp4 := 0 }
  k := fun _ => 1
  τ := fun _ => 0
  σ := fun _ => 0
  modes := {
    a := fun _ m l => Real.cos (m * l)
    b := fun _ m l => -Real.sin (m * l) }

private theorem clock_regular : clockData.RegularOn Set.univ where
  isOpen := isOpen_univ
  transverse := by norm_num [clockData]
  positive := fun _ _ => zero_lt_one
  curvature := contDiffOn_const
  torsion := contDiffOn_const
  tilt := contDiffOn_const
  modes := by
    intro j m _ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [clockData]; fun_prop
    · simp only [clockData]; fun_prop
    intro l _
    have hm := (hasDerivAt_id' l).const_mul (m : ℝ)
    simp only [clockData, hm.cos.deriv, hm.sin.fun_neg.deriv]
    constructor <;> ring

/-- All frequencies are allowed by the common reduced speed -1/1. -/
private theorem clock_compatible : clockData.CompatibleOn Set.univ := by
  refine ⟨zero_lt_one, rfl, Or.inr ⟨rfl, rfl, -1, 1, ?_, ?_⟩⟩
  · norm_num [IsReducedSpeed, clockData]
  · exact fun _ m _ _ h => (h (one_dvd m)).elim

private theorem clock_riccati : clockData.RiccatiOn Set.univ := by
  intro l _
  norm_num [clockData, PressureData.kSq]

end QS.RadialTransportWitness

open QS.RadialTransportWitness

public theorem QS.PressureRows_witness.proof : QS.PressureRows_witness := by
  obtain ⟨U, B, p, d, hd, hn, hp, hg⟩ := gauged_disk
  refine ⟨⟨U, B, p, d, hd, hg, hn, hp⟩, clockData, clock_regular, clock_compatible,
    clock_riccati, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j m _ _ l
  simp only [clockData, neg_sq, Real.cos_sq_add_sin_sq]
