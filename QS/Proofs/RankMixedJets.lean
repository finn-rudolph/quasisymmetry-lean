module

public import QS.Defs.RankOneRows
public import QS.Data.RankMixedRowData

/-! The state variables and the undivided equations of `BinormalMixedRigidity`
(`statements/BinormalMixedRigidity.md`).

For data `d` in L: `w = k²`, `x = Dk/k`, `y = τ - I`, `m = -s`, `G = x² + y²`, `E = G + w/4`,
`S = x Dy - y Dx + (E + G) y`, `a = DS + (3e/2)(w m y - x)`, the right side `φ` of the
equation for `Da`, and `Q = 4 DE + 2 e w m`, which is `R₂₁` in L with `e ≠ 0`
(`RankMixed.row21_eq_free`). All are functions of arclength; `D` is `deriv`, meaningful on the
open set of the hypotheses.

The propositions below have their proofs in `RankMixedRows`.
* `Row32Identity` (exact computation): the identity expressing the actual row `R₃₂` of
  `QS.RankOne.Data.row` through `Da - φ`, `Q` and `DQ`, after `R₂₀ = 0`;
* `ReducedRows` (exact computation): `Df₂`, `R₃₁`, `R₄₂`, `R₄₃` after `R₂₀ = R₃₀ = 0` are the
  generated polynomials of `QS.Data.RankMixedRowData` in the state jets; it follows from
  `Row20Identity` (degree two), `Row31Reduced` (degree three) and `Row4Reduced` (degree four);
* `MovingArcAlgebra`: no open arc with `Dk ≠ 0` carries the undivided equations and the
  reduced rows. It mentions no row of `RankOneRows`. It follows from its formal version at one
  center, `FormalMovingArc` (`RankMixedFormal`). `NoMovingArc`, the form used in the proof of
  `BinormalMixedRigidity`, follows from these and `RankOneDisk` (`RankMixedMoving`). Both
  exact computations are checked on free jets by `gen/rank_mixed_rows.py --check`, an
  independent transcription of `RankOneRows` and `RankOneSources`. -/

@[expose] public section

namespace QS.RankMixed

open QS.RankOne

noncomputable section

variable (d : RankOne.Data)

/-- `w = k²`. -/
def w (l : ℝ) : ℝ := d.K l

/-- `x = Dk/k`. -/
def x (l : ℝ) : ℝ := d.L₀ l

/-- `y = τ - I`. -/
def y (l : ℝ) : ℝ := d.τ l - d.c.I

/-- `m = -s`. -/
def m (l : ℝ) : ℝ := -d.s l

/-- The squared state norm `G = x² + y²`. -/
def G (l : ℝ) : ℝ := x d l ^ 2 + y d l ^ 2

/-- `E = G + w/4`, the energy of `RankOneDisk`. -/
def E (l : ℝ) : ℝ := G d l + w d l / 4

def S (l : ℝ) : ℝ := x d l * deriv (y d) l - y d l * deriv (x d) l + (E d l + G d l) * y d l

def a (l : ℝ) : ℝ := deriv (S d) l + 3 * d.c.e / 2 * (w d l * m d l * y d l - x d l)

/-- The right side of the undivided equation for `Da`, with `H₂₂, H₁₃, v = H₀₄` the ordinary quartic
coefficients of `x_d² y_d²`, `x_d y_d³`, `y_d⁴`. -/
def φ (l : ℝ) : ℝ :=
  w d l * (d.c.higher 2 2 / 2 + 3 * d.c.higher 1 3 * m d l / 2 + 3 * d.c.higher 0 4 * m d l ^ 2) +
    3 * d.c.higher 0 4 / w d l +
    d.c.e * (2 * w d l * y d l + w d l * (2 * d.c.I + d.c.P / 2 - 1 / 2) - d.c.I ^ 2 + G d l) / 4

/-- `Q = 4 DE + 2 e w m`, equal to `R₂₁` in L with `e ≠ 0`. -/
def Q (l : ℝ) : ℝ := 4 * deriv (E d) l + 2 * d.c.e * w d l * m d l

theorem E_eq_energy : E d = d.energy := rfl

/-- On free jets in L with `d₃ = 0`, after the prescription of `Df₂` by `R₂₀`,
`R₃₂ + 4(Da - φ) + 2 I DQ + (2y DQ - (2xy - Dy) Q)/3 = 0`. Here it is stated for the actual
rows of `QS.RankOne.Data.row` on an open set of smooth data with the tilt law. The hypothesis
`R₂₀ = 0` is needed: `R₃₂` contains `Df₂, D²f₂, D³f₂`, and on free jets the left side equals
`(w/6) D² R₂₀` exactly (`gen/rank_mixed_rows.py`, `multipliers`). -/
def Row32Identity : Prop :=
  ∀ (d : RankOne.Data) (J : Set ℝ), d.c.InL → d.c.e ≠ 0 → d.RegularOn J → d.RiccatiOn J →
    (∀ l ∈ J, d.row 2 0 l = 0) →
    ∀ l ∈ J, d.row 3 2 l + 4 * (deriv (a d) l - φ d l) + 2 * d.c.I * deriv (Q d) l +
      (2 * y d l * deriv (Q d) l - (2 * x d l * y d l - deriv (y d) l) * Q d l) / 3 = 0

/-- The `i`-th derivative of `x` at `l`. -/
def xj (l : ℝ) (i : ℕ) : ℝ := deriv^[i] (x d) l

/-- The `i`-th derivative of `y` at `l`. -/
def yj (l : ℝ) (i : ℕ) : ℝ := deriv^[i] (y d) l

/-- The rows used on a moving arc, after the prescriptions `R₂₀ = R₃₀ = 0` of `Df₂, Df₃`, are the
generated polynomials in the state jets (`gen/rank_mixed_rows.py`). In particular `R₃₁` is
affine in `f₂` with pivot `-6 w e`, and `R₄₂, R₄₃` are affine in `f₂` and free of `f₃, f₄`. -/
def ReducedRows : Prop :=
  ∀ (d : RankOne.Data) (J : Set ℝ), d.c.InL → d.c.e ≠ 0 → d.RegularOn J → d.RiccatiOn J →
    (∀ l ∈ J, d.row 2 0 l = 0) → (∀ l ∈ J, d.row 3 0 l = 0) → ∀ l ∈ J,
      deriv (d.f 2) l = Data.fd2 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) ∧
      d.row 3 1 l = Data.r31 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) ∧
      d.row 4 2 l = Data.r42 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) ∧
      d.row 4 3 l = Data.r43 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l)

/-- `R₂₀ = 2w (Df₂ - fd₂)` on smooth data with the tilt law (degree two): the prescription of `Df₂` with
pivot `2k²`. -/
def Row20Identity : Prop :=
  ∀ (d : RankOne.Data) (J : Set ℝ), d.c.InL → d.c.e ≠ 0 → d.RegularOn J → d.RiccatiOn J → ∀ l ∈ J,
    d.row 2 0 l =
      2 * w d l * (deriv (d.f 2) l - Data.fd2 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l))

/-- `R₃₁` after `R₂₀ = 0` (degree three). -/
def Row31Reduced : Prop :=
  ∀ (d : RankOne.Data) (J : Set ℝ), d.c.InL → d.c.e ≠ 0 → d.RegularOn J → d.RiccatiOn J →
    (∀ l ∈ J, d.row 2 0 l = 0) → ∀ l ∈ J,
      d.row 3 1 l = Data.r31 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l)

/-- `R₄₂`, `R₄₃` after `R₂₀ = R₃₀ = 0` (degree four). -/
def Row4Reduced : Prop :=
  ∀ (d : RankOne.Data) (J : Set ℝ), d.c.InL → d.c.e ≠ 0 → d.RegularOn J → d.RiccatiOn J →
    (∀ l ∈ J, d.row 2 0 l = 0) → (∀ l ∈ J, d.row 3 0 l = 0) → ∀ l ∈ J,
      d.row 4 2 l = Data.r42 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) ∧
      d.row 4 3 l = Data.r43 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l)

/-- The algebraic part of the moving arc: on an open interval with `Dk ≠ 0` everywhere, the
undivided equations `Q = 0` (`R₂₁`), `Da = φ` (`R₃₂`), the prescription `Df₂ = fd₂` (`R₂₀`)
and the reduced rows `r₃₁ = r₄₂ = r₄₃ = 0` have no solution. Here `r₃₁ = 0` determines `f₂`
(pivot `-6we`). The rows `(B, C₀, D₀, b₀)` are `Df₂ - fd₂`, `r₄₃`, `r₄₂` and `D(Df₂ - fd₂)`
after that solve. -/
def MovingArcAlgebra : Prop :=
  ∀ (d : RankOne.Data) (a b : ℝ), a < b → d.c.InL → d.c.e ≠ 0 →
    d.RegularOn (Set.Ioo a b) → d.RiccatiOn (Set.Ioo a b) →
    (∀ l ∈ Set.Ioo a b, deriv d.k l ≠ 0) →
    (∀ l ∈ Set.Ioo a b, Q d l = 0) →
    (∀ l ∈ Set.Ioo a b, deriv (RankMixed.a d) l = φ d l) →
    (∀ l ∈ Set.Ioo a b,
      deriv (d.f 2) l = Data.fd2 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l)) →
    (∀ l ∈ Set.Ioo a b,
      Data.r31 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) = 0 ∧
      Data.r42 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) = 0 ∧
      Data.r43 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l) = 0) →
    False

/-- By projection and the exclusion of surfaces and curves with a pole of `w`, there is no open arc
on which `Dk ≠ 0` everywhere and the rows of `BinormalMixedRigidity` vanish. -/
def NoMovingArc : Prop :=
  ∀ (d : RankOne.Data) (a b : ℝ), a < b → d.c.InL → d.c.e ≠ 0 →
    d.RegularOn (Set.Ioo a b) → d.RiccatiOn (Set.Ioo a b) → d.MixedRowsOn (Set.Ioo a b) →
    (∀ l ∈ Set.Ioo a b, deriv d.k l ≠ 0) → False

end

end QS.RankMixed
