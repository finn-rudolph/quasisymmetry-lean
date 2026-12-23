module

public import QS.Defs.PressureFifthSlots

@[expose] public section

namespace QS

/-- The helix satisfies P5 and Π. Without Π a conic satisfying P5 can have
nonconstant curvature.
See `statements/PressureP5Rigidity.md`. -/
def PressureP5Rigidity_witness : Prop :=
  (∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    Pressure.P6 d Set.univ ∧ (Pressure.P5 d Set.univ ∧ Pressure.Pi d Set.univ) ∧
    d.ParticularThrough Set.univ 4 ∧ d.profiles.g = 1 ∧ d.profiles.n = 1 ∧
    d.profiles.I₂ = 2 ∧ d.profiles.pp = 1 ∧ d.profiles.j₂ * d.profiles.j₄ ≠ 0 ∧
    ∀ l, d.k l = 1 ∧ d.τ l = 1 ∧ d.σ l = 0) ∧
  (∃ d : PressureData, d.RegularOn Set.univ ∧ d.CompatibleOn Set.univ ∧
    Pressure.P5 d Set.univ ∧ ¬ Pressure.Pi d Set.univ ∧
    d.MovesOn Set.univ ∧ ¬ d.ConstantOn Set.univ ∧
    0 < d.profiles.n ∧ d.profiles.g * d.profiles.n = 1 / 2 ∧
    d.profiles.pp = 0 ∧ d.profiles.pp2 ≠ 0 ∧
    (∀ l, 0 < d.modes.a 2 2 l ^ 2 + d.modes.b 2 2 l ^ 2 ∧
      d.modes.a 4 2 l ^ 2 + d.modes.b 4 2 l ^ 2 = 1 ∧
      d.modes.a 4 4 l ^ 2 + d.modes.b 4 4 l ^ 2 = 1) ∧
    ∃ A ω l₀ U V : ℝ, d.HasConicOn Set.univ 1 A ω l₀ ∧
      d.HasLowerWaveOn Set.univ 1 A ω U V ∧ Nonempty (Pressure.FifthSlots d Set.univ ω))

end QS
