module

public import QS.Proofs.MomentFieldDimension
public import QS.Lib.MomentFieldPlace
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import QS.Proofs.MomentFieldDependenceState

/-!
# Shear and curvature are dependent on a mixed arc

`IsMixedArcState.not_algebraicIndependent_mw`: with a nonconstant forcing polynomial, `m` and `w`
are algebraically dependent. Its inputs are exactly the two conclusions of
`MomentFieldDimension` (the state is algebraic over `ℝ(i, w, m)` if `m, w` are independent).
It is proved from

* `exists_order_pole` (`MomentFieldPlace`, general): if `m` is
  transcendental over `ℝ(w)` there is a place over `m = ∞` trivial on `ℝ(w)`;
* `IsMixedArcState.false_of_place_mw`: no such place exists (proved in
  `MomentFieldDependenceState` from `exists_puiseux_coef`, Puiseux
  coefficients with the coefficient derivation, `MomentFieldDependenceSeries`).
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- There is no place over `m = ∞` trivial on `ℝ(w)` (an order `ord` of `K` with `ord m = -1`,
trivial on `ℝ(w)`, hence on `ℝ(i, w)`).

In `IsMixedArcState.false_of_place_mw_chart` the state field is algebraic over
`ℂ(r, m)` (inputs `hdim`, `halg`), so `ord` has Puiseux coefficients over the algebraic
closure of `ℂ(r)` (`exists_puiseux_coef`); `Y = 2wy` has a pole (by `eq4`), the
chart equations hold for the dot derivative, and the leading coefficients leave
the affine case (`IsChart.affine_false`) and the square-root case (`IsChart.root_false`), both
excluded. -/
theorem IsMixedArcState.false_of_place_mw [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0))
    (hdim : ¬AlgebraicIndependent ℝ ![w, x + I * y, m])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, w, x + I * y, m}) h)
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({w} : Set K), c ≠ 0 → ord c = 0)
    (hm : ord m = -1) : False :=
  hs.false_of_place_mw_chart hC hx hy hr hp hdim halg ho hk hm

/-- `m` and `w` are algebraically dependent over `ℝ`: otherwise `m` is transcendental over `ℝ(w)`,
has a pole at a place trivial on `ℝ(w)` (`exists_order_pole`), and `false_of_place_mw`
applies. -/
theorem IsMixedArcState.not_algebraicIndependent_mw [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0))
    (hdim : ¬AlgebraicIndependent ℝ ![w, x + I * y, m])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, w, x + I * y, m}) h) :
    ¬AlgebraicIndependent ℝ ![m, w] := by
  intro hind
  have h1 := hind.transcendental_adjoin (s := ({1} : Set (Fin 2))) (i := 0) (by simp)
  rw [Set.image_singleton] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  obtain ⟨ord, ho, hk, hm⟩ :=
    exists_order_pole (IntermediateField.transcendental_adjoin_iff.mpr h1)
  exact hs.false_of_place_mw hC hE hx hy hr hp hdim halg ho hk hm

end QS.PeriodicMoment
