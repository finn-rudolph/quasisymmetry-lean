module

public import QS.Defs.CurvaturePlaces

@[expose] public section

namespace QS

open scoped WithZero
open PressurePlace

/-- Every complex place of a moving algebraic particular P5 germ with real
data obeys the finite bounds and pole table. Only bounded poles survive.
See `statements/ParticularPlaces.md`. -/
def ParticularPlaces : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), IsPreconnected J → d.RegularOn J →
    d.MovesOn J → d.ParticularThrough J 3 → Pressure.P5 d J → d.AnalyticOn J →
    ∀ s ∈ J, d.LowerAlgebraicAt s →
    ∀ v : Valuation (d.germField s) ℤᵐ⁰, IsPlace v →
      let n := (d.profiles.n : ℂ)
      let k := d.coord s 0
      let K := k ^ 2
      let x := d.germX s
      let p := d.coord s 2
      let Y := d.coord s 3
      let L := p - x
      (v k = 1 → v x ≤ 1 ∧ v p ≤ 1 ∧ v Y ≤ 1) ∧
      (v k < 1 → ZeroBounds v n K x p Y) ∧
      (1 < v k →
        (∃ γ : ℂ, HasLimit v ((p ^ 2 + Y ^ 2) / K) γ ∧ InfinityTypes v n k x L Y γ) ∧
        BoundedInfinity v d.profiles x L Y)

end QS
