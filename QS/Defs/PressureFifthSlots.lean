module

public import QS.Defs.PressureConic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Representations on a conic and the three local fifth-order tests.
See `statements/ConicFifthSlots.md` and `statements/PressureP5Rigidity.md`. -/

@[expose] public section

namespace QS.Pressure

noncomputable section

/-- Represent K¹⁰ F by p(K) + η q(K) with η = -k Dk / ω. -/
structure ConicExpansion (d : PressureData) (J : Set ℝ) (ω : ℝ) (F : ℝ → ℝ) where
  p : Polynomial ℝ
  q : Polynomial ℝ
  holds : ∀ l ∈ J, d.kSq l ^ 10 * F l =
    p.eval (d.kSq l) + (-(d.k l * deriv d.k l) / ω) * q.eval (d.kSq l)

/-- Expansions of Q₅, C₅₂ and C₅₃ on the same interval. -/
structure FifthSlots (d : PressureData) (J : Set ℝ) (ω : ℝ) where
  q₅ : ConicExpansion d J ω (Q d 5)
  c₅₂ : ConicExpansion d J ω (C d 5 2)
  c₅₃ : ConicExpansion d J ω (C d 5 3)

namespace FifthSlots

variable {d : PressureData} {J : Set ℝ} {ω : ℝ}

/-- The K⁻² coefficient of Q₅ in the even part. -/
def H (t : FifthSlots d J ω) : ℝ :=
  t.q₅.p.coeff 8

/-- Full-speed combination. The odd C₅₃ coefficient has positive sign in η = -b. -/
def L (t : FifthSlots d J ω) (A : ℝ) : ℝ :=
  t.q₅.p.coeff 10 - 2 * ω * t.c₅₂.p.coeff 10 + 4 / 3 * A * ω * t.c₅₂.p.coeff 11 +
    4 * A * ω * t.c₅₃.q.coeff 10 + 8 / 3 * (3 * A ^ 2 + 1) * ω * t.c₅₂.p.coeff 12

/-- Half-speed combination of the K² and K⁴ coefficients of C₅₂. -/
def B (t : FifthSlots d J ω) (A : ℝ) : ℝ :=
  t.c₅₂.p.coeff 12 - (5 * A ^ 2 + 1) * t.c₅₂.p.coeff 14

end FifthSlots

/-- The condition Π tests every representation on every regular conic subinterval
of type 1 or 2 with its allowed lower wave, including the zero wave. -/
def Pi (d : PressureData) (J : Set ℝ) : Prop :=
  ∀ S ⊆ J, S.Nonempty → IsPreconnected S → d.RegularOn S →
    ∀ a A ω l₀ U V : ℝ, d.HasConicOn S a A ω l₀ → d.HasLowerWaveOn S a A ω U V →
      ∀ t : FifthSlots d S ω, (a = 1 → t.H = 0 ∧ t.L A = 0) ∧ (a = 2 → t.B A = 0)

end

end QS.Pressure
