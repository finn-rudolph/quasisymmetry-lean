module

public import QS.Defs.RankOneExamples

@[expose] public section

namespace QS

open FillingExample

/-- Both physical gauges occur. A separate example with an unrestricted cubic
illustrates the recentered column before imposing any strict minimum.
See `statements/RankOneDisk.md`. -/
def RankOneDisk_witness : Prop :=
  (∀ p₀ : ℝ, (∃ d, VerticalControl p₀ d) ∧ (∃ d, RadialControl p₀ d)) ∧
  (∃ d : RankOne.Data, d.RegularOn Set.univ ∧ d.RiccatiOn Set.univ ∧
    d.c.b = 0 ∧ d.c.h = 1 ∧ d.c.I = 1 / 2 ∧ d.c.d₃ = 0 ∧ d.c.e = 0 ∧ d.c.j = 1 ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 4 → d.f m = 0) ∧
    ∀ l : ℝ, d.k l = 1 ∧ d.τ l = 0 ∧ d.s l = 1 ∧ d.row 2 1 l = 2)

end QS
