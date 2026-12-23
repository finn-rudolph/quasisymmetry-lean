module

public import QS.Defs.RankOneRows
public import QS.Proofs.RankTransverseLaw

/-! The local steps of `TransverseKernelRigidity` (`statements/TransverseKernelRigidity.md`) on an
open interval of positive state norm `G = p² + T² > 0`, with the six post-solve rows
of `TransverseRowsOn` and the tilt law there. None uses the period.

* `MovingLaw`, `ConstantState`: the weakest forms the assembly needs
  (`RankTransverse.rigidity_of`).
* `MovingInvariants`, `ConstantInvariants`: the stronger conclusions proved in
  `RankTransverseOpen`. `RankTransverseInvariant` derives the first pair from the second. -/

@[expose] public section

namespace QS.RankTransverse

open Set RankOne

/-- On a moving arc with positive state norm, the algebraic orbit gives a law for `(DK)²` on a
nonempty open subinterval. It is affine in `K` or polynomial of degree at most three with a
repeated root. A germ argument at one point suffices. -/
def MovingLaw : Prop :=
  ∀ (d : Data) (a b : ℝ), a < b → d.c.InV → d.RegularOn univ → d.RiccatiOn (Ioo a b) →
    d.TransverseRowsOn (Ioo a b) → (∀ l ∈ Ioo a b, 0 < d.G l) →
    (∀ l ∈ Ioo a b, deriv d.K l ≠ 0) →
    ∃ c e : ℝ, c < e ∧ Ioo c e ⊆ Ioo a b ∧
      ∃ F : ℝ → ℝ, CubicLaw F ∧ ∀ l ∈ Ioo c e, deriv d.K l ^ 2 = F (d.K l)

/-- On an arc of constant curvature and positive state norm, the proof needs only one point where the
derivative of the torsion `τ = I + T − 1/K` vanishes. -/
def ConstantState : Prop :=
  ∀ (d : Data) (a b : ℝ), a < b → d.c.InV → d.RegularOn univ → d.RiccatiOn (Ioo a b) →
    d.TransverseRowsOn (Ioo a b) → (∀ l ∈ Ioo a b, 0 < d.G l) →
    (∀ l ∈ Ioo a b, deriv d.k l = 0) → ∃ l ∈ Ioo a b, deriv d.τ l = 0

/-- On some subarc of a moving arc of positive state norm, either `r₀ = KX² + 1/K` and
`Z₀ = KXp + T` are constant, or `(DK)²` is a polynomial in `K` of degree at most three with a
repeated root. -/
def MovingInvariants : Prop :=
  ∀ (d : Data) (a b : ℝ), a < b → d.c.InV → d.RegularOn univ → d.RiccatiOn (Ioo a b) →
    d.TransverseRowsOn (Ioo a b) → (∀ l ∈ Ioo a b, 0 < d.G l) →
    (∀ l ∈ Ioo a b, deriv d.K l ≠ 0) →
    ∃ c e : ℝ, c < e ∧ Ioo c e ⊆ Ioo a b ∧
      ((∃ r₀ Z₀ : ℝ, ∀ l ∈ Ioo c e,
          d.K l * d.X l ^ 2 + 1 / d.K l = r₀ ∧ d.K l * d.X l * d.pD l + d.T l = Z₀) ∨
        ∃ r α β : ℝ, ∀ l ∈ Ioo c e, deriv d.K l ^ 2 = (d.K l - r) ^ 2 * (α * d.K l + β))

/-- On some subarc of an arc of constant curvature and positive state norm, `T = τ − I + 1/K` is
constant. -/
def ConstantInvariants : Prop :=
  ∀ (d : Data) (a b : ℝ), a < b → d.c.InV → d.RegularOn univ → d.RiccatiOn (Ioo a b) →
    d.TransverseRowsOn (Ioo a b) → (∀ l ∈ Ioo a b, 0 < d.G l) →
    (∀ l ∈ Ioo a b, deriv d.k l = 0) →
    ∃ c e : ℝ, c < e ∧ Ioo c e ⊆ Ioo a b ∧ ∃ T₀ : ℝ, ∀ l ∈ Ioo c e, d.T l = T₀

end QS.RankTransverse
