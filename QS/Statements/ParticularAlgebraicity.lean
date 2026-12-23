module

public import QS.Defs.PressureGerms

@[expose] public section

namespace QS

/-- On a moving analytic arc with particular data through degree two, P4 and a
finite Fourier residual for particular C₄₃ give algebraic lower germs.
Smooth data give such an analytic subarc.
See `statements/ParticularAlgebraicity.md`. -/
def ParticularAlgebraicity : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), IsPreconnected J → d.RegularOn J →
    d.MovesOn J → d.ParticularThrough J 2 → Pressure.P4 d J →
    Pressure.IsTrigOn (Pressure.C (d.without 3) 4 3) J →
      (d.AnalyticOn J → ∀ s ∈ J, d.LowerAlgebraicAt s) ∧
      ∃ U ⊆ J, U.Nonempty ∧ IsOpen U ∧ IsPreconnected U ∧
        (∀ l ∈ U, deriv d.k l ≠ 0) ∧
        ((∀ l ∈ U, 0 < d.Gc l) ∨ (∀ l ∈ U, d.Gc l = 0)) ∧
        d.AnalyticOn U ∧ ∀ s ∈ U, d.LowerAlgebraicAt s

end QS
