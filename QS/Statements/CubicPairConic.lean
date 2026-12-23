module

public import QS.Defs.PressureConic
public import QS.Defs.PressureGerms

@[expose] public section

namespace QS

/-- On an analytic subarc as in `ParticularAlgebraicity`, a first cubic at P5
requires a type 2 or 4/3 conic with its corresponding nonzero wave.
See `statements/CubicPairConic.md`. -/
def CubicPairConic : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), J.Nonempty → IsPreconnected J → d.RegularOn J →
    d.CompatibleOn J → d.AnalyticOn J → (∀ l ∈ J, deriv d.k l ≠ 0) →
    ((∀ l ∈ J, 0 < d.Gc l) ∨ (∀ l ∈ J, d.Gc l = 0)) → (∀ s ∈ J, d.LowerAlgebraicAt s) →
    d.ParticularThrough J 2 → Pressure.P5 d J → ¬d.ParticularThrough J 3 →
      ∃ a A ω l₀ U V : ℝ, (a = 2 ∨ a = 4 / 3) ∧ d.HasConicTypeOn J a A ω l₀ ∧
        d.HasLowerWaveOn J a A ω U V ∧ 0 < U ^ 2 + V ^ 2

end QS
