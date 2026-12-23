module

public import QS.Defs.RankOneExamples

@[expose] public section

namespace QS

/-- A periodic physical example in gauge V with positive G and a separate
example of the lower rows with varying curvature and G = 0.
See `statements/TransverseKernelRigidity.md`. -/
def TransverseKernelRigidity_witness : Prop :=
  (∀ p₀ : ℝ, ∃ d, FillingExample.VerticalControl p₀ d ∧
    d.data.TransverseRowsOn Set.univ ∧ ∀ l : ℝ, d.data.G l = 1 / 4) ∧
  (∃ d : RankOne.Data, d.c.InV ∧ d.RegularOn Set.univ ∧ d.RiccatiOn Set.univ ∧
    d.c.I = 0 ∧ d.c.P = 0 ∧ d.c.P₁ = 0 ∧ d.c.A₁ = 0 ∧ d.c.e = 2 ∧ d.c.j = 0 ∧
    (∀ i j : ℕ, 4 ≤ i + j → i + j ≤ 5 →
      d.c.higher i j = if i = 2 ∧ j = 2 then 1 / 2 else 0) ∧
    ∀ l : ℝ, d.k l = Real.sqrt (1 + l ^ 2) ∧ d.s l = l / (1 + l ^ 2) ∧
      d.τ l = -1 / (1 + l ^ 2) ∧ d.G l = 0 ∧ (0 < l → 0 < deriv d.k l) ∧
      d.row 2 0 l = 0 ∧ d.row 3 2 l = 0 ∧ d.row 3 0 l = 2 / d.K l)

end QS
