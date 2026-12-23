module

public import QS.Lib.IndependentClockDimensionAngular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The angular solve, retaining mixed derivatives in a single coefficient. This does not require
commutation of the partials. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed

noncomputable section

variable {K : Type*} [Field K] {x : ℕ → K} {D : Derivation ℤ K K}

def slope (x : ℕ → K) (u : K) := 4*u+2*k x
def offset (x : ℕ → K) := 4*n x*g x
def den (x : ℕ → K) (u : K) := slope x u*x 12 + offset x
def gamma (x : ℕ → K) (u v : K) := 4*v-2*u+d x*k x
def lin (x : ℕ → K) (u v : K) :=
  -8*v+6*u-4*g x+4*x 35^2-6*k x-(2*u+k x)*(u/g x)
def cross (x : ℕ → K) (j r : K) := 6*k x*x 2*x 26 - 4*r - 2*j
def drift (x : ℕ → K) := -x 1^4*x 2^2 + 2*x 1^2*x 2*x 12+x 2^2
def rem (x : ℕ → K) (u v j r t : K) :=
  4*v*x 5^2+4*r*x 5+4*t-4*u*drift x+
    (2*u+k x)*((u*x 5+j)/g x)*x 5-8*x 5*(u*x 5+j)+val x tailQ
def forcing (x : ℕ → K) := 2*(x 5*x 19+x 2*x 20)

variable (h : Orbit x D)
include h

theorem dg : D (g x) = 2 * g x * x 40 := by
  unfold g
  rw [map_add, pow_two, pow_two, Derivation.leibniz, Derivation.leibniz, h.dp, h.dy]
  simp only [smul_eq_mul]
  ring

theorem ddg : D (D (g x)) = 2 * g x * x 44 := by
  rw [dg h, Derivation.leibniz, Derivation.leibniz, dg h, h.da]
  have h₂ : D 2 = 0 := by simpa using D.map_natCast 2
  simp only [h₂, smul_eq_mul]
  ring

theorem dx : D (x 4) = drift x + x 4^2 := h.model.d_x

theorem second {u v j r t : K} (h₀ : D (g x) = u*(x 5-x 4)+j)
    (h₁ : D u*(x 5-x 4) + D j = v*(x 5-x 4)^2+r*(x 5-x 4)+t) :
    2 * g x * x 44 = v*(x 5-x 4)^2+r*(x 5-x 4)+t+
      u*(x 40*x 5-x 41*x 12-(drift x + x 4^2)) := by
  rw [← ddg h, h₀, map_add, Derivation.leibniz, map_sub, h.dp, dx h]
  simp only [smul_eq_mul]
  linear_combination h₁

theorem solve {u v j r t : K} (hg : g x ≠ 0) (h₀ : D (g x) = u*(x 5-x 4)+j)
    (h₁ : D u*(x 5-x 4) + D j = v*(x 5-x 4)^2+r*(x 5-x 4)+t) :
    den x u * x 41 =
      gamma x u v*x 4^2 + (lin x u v*x 5+12*x 26*x 12+cross x j r)*x 4 +
        (forcing x + rem x u v j r t) := by
  have h₂ := second h h₀ h₁
  have hq := row h
  rw [dg h] at h₀
  unfold rhs at hq
  unfold den slope offset gamma lin cross rem forcing
  apply mul_left_cancel₀ hg
  field_simp
  linear_combination -g x*hq + 4*g x*h₂ +
    ((2*u+k x)*x 5-2*g x*x 4-8*g x*x 5)*h₀

end

end QS.IndependentClock.Conic
