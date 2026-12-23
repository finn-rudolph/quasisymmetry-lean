module

public import QS.Lib.ActiveClockFieldEuler
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Elimination of the two oscillatory columns in the residue relation.
This replaces independence of logarithmic derivatives over a rational
function field by an identity valid in a ring with nilpotents. -/

@[expose] public section

namespace QS.ActiveClock.Euler

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R}
    {P Q T p q t B C c d j y N : R}

def nextCol (D : Derivation ℤ R R) (c a : R) := D a + c*a

theorem next_relation (hb : D B = c * B) (hc : D C = d * C)
    (he : B * P + C * Q + T = 0) :
    B * nextCol D c P + C * nextCol D d Q + D T = 0 := by
  have h := congrArg D he
  rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hb, hc, map_zero] at h
  unfold nextCol
  linear_combination h

theorem Top.next {n : ℕ} {a : R} (h : Top D n P p) (hc : Top D 1 c a) :
    Top D (n+1) (nextCol D c P) (p*a) := by
  rw [nextCol, add_comm (D P), mul_comm c]
  exact (h.mul hc).add_lower h.below.deriv

def wr (P Q T P₁ Q₁ T₁ P₂ Q₂ T₂ : R) :=
  T*(P₁*Q₂-P₂*Q₁) + (T₁*(P₂*Q-P*Q₂) + T₂*(P*Q₁-P₁*Q))

theorem wr_zero {P₁ Q₁ T₁ P₂ Q₂ T₂ : R}
    (h : B * P + C * Q + T = 0)
    (h₁ : B * P₁ + C * Q₁ + T₁ = 0)
    (h₂ : B * P₂ + C * Q₂ + T₂ = 0) :
    wr P Q T P₁ Q₁ T₁ P₂ Q₂ T₂ = 0 := by
  unfold wr
  linear_combination (P₁*Q₂-P₂*Q₁) * h + (P₂*Q-P*Q₂) * h₁ + (P*Q₁-P₁*Q) * h₂

theorem wr_top {P₁ Q₁ T₁ P₂ Q₂ T₂ p₁ q₁ p₂ q₂ : R}
    (h : Top D 4 P p) (h₁ : Top D 5 P₁ p₁) (h₂ : Top D 6 P₂ p₂)
    (k : Top D 4 Q q) (k₁ : Top D 5 Q₁ q₁) (k₂ : Top D 6 Q₂ q₂)
    (l : Top D 3 T t) (l₁ : Below D 4 T₁) (l₂ : Below D 4 T₂) :
    Top D 14 (wr P Q T P₁ Q₁ T₁ P₂ Q₂ T₂) (t*(p₁*q₂-p₂*q₁)) := by
  have he := l.mul ((h₁.mul k₂).sub (h₂.mul k₁))
  have he₁ := l₁.mul ((h₂.mul k).sub (h.mul k₂)).below
  have he₂ := l₂.mul ((h.mul k₁).sub (h₁.mul k)).below
  exact he.add_lower (he₁.add he₂.step)

theorem wr_exclude (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
    (hb : D B = (2 + j*y) * B) (hc : D C = -(j*y) * C)
    (hy : Eigen D 1 y) (hj : D j = 0)
    (h : Top D 4 P (y^4)) (k : Top D 4 Q (y^4)) (l : Top D 3 T (-32*N*y^3))
    (he : B * P + C * Q + T = 0) :
    -64 * N * j^3 * y^14 = 0 := by
  have h₁ := next_relation hb hc he
  have h₂ := next_relation hb hc h₁
  have h₃ : Top D 1 (2+j*y) (j*y) := by
    rw [add_comm]
    exact (Top.exact_term ((Eigen.const hj).mul hy)).add_lower
      (Top.exact_term (Eigen.const (show D 2 = 0 from D.map_natCast 2))).below
  have h₄ : Top D 1 (-(j*y)) (-(j*y)) := by
    apply Top.exact_term
    have hh : Eigen D 1 (j*y) := (Eigen.const hj).mul hy
    simpa only [zero_sub] using (Eigen.zero D 1).sub hh
  have hw := wr_top h (h.next h₃) ((h.next h₃).next h₃) k (k.next h₄)
    ((k.next h₄).next h₄) l l.below.deriv l.below.deriv.deriv
  have hh := hw.vanish hu (wr_zero he h₁ h₂)
  linear_combination hh

end QS.ActiveClock.Euler
