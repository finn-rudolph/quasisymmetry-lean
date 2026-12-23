module

public import QS.Lib.ActiveClockFieldWronskian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Direction equation at a radial pole in the normalization Z = 1/(24G). -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Euler

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {p Y k Z N x j y : R}

def colP (k Z j y : R) :=
  y ^ 4 + (-12*j*y^3 + 4*y^2 + (-128*j - 24*k^2*(Z*y))*y)

def colQ (j y : R) := y ^ 4 + (4*j*y^3 + 20*y^2)

def colT (N x j y : R) := -32*N*y^3 + (-48*x+56*j*N)*y^2

def direction (p Y k Z N x j y : R) :=
  (p+j*Y) * colP k Z j y + (p-j*Y) * colQ j y + colT N x j y

theorem eig_power (h : Eigen D 1 y) (n : ℕ) : Eigen D n (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Eigen.const (Derivation.map_one_eq_zero _)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem eig_term {a : R} (h : Eigen D 1 y) (ha : D a = 0) (n : ℕ) :
    Top D n (a * y ^ n) (a * y ^ n) := by
  apply Top.exact_term
  simpa only [zero_add] using (Eigen.const ha).mul (eig_power h n)

theorem direction_nil (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
    (hr : direction p Y k Z N x j y = 0)
    (hj : j ^ 2 = -1) (hd : D j = 0) (hk : D k = 0) (hn : D N = 0) (hx : D x = 0)
    (hz : D Z = -2 * Z) (hy : D y = 2 * y)
    (hp : D p = p - (y-j)*Y) (hY : D Y = Y + (y-j)*p) :
    -64 * N * j^3 * y^14 = 0 := by
  have hh : Eigen D 1 y := by simpa [Eigen] using hy
  have hb : D (p+j*Y) = (2+j*y)*(p+j*Y) := by
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd, hp, hY]
    linear_combination -(p + y*Y) * hj
  have hc : D (p-j*Y) = -(j*y)*(p-j*Y) := by
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd, hp, hY]
    linear_combination (p - y*Y) * hj
  have hz' : D (Z*y) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz, hy]; ring
  have h₀ : Top D 4 (y^4) (y^4) := Top.exact_term (eig_power hh 4)
  have h₁ : D (-12*j) = 0 := by simp [hd, show D 12 = 0 from D.map_natCast 12]
  have h₂ : D (-128*j - 24*k^2*(Z*y)) = 0 := by
    simp [hd, hk, hz', Derivation.leibniz_pow, show D 128 = 0 from D.map_natCast 128,
      show D 24 = 0 from D.map_natCast 24]
  have h₃ : D (4*j) = 0 := by simp [hd, show D 4 = 0 from D.map_natCast 4]
  have h₄ : D (-32*N) = 0 := by simp [hn, show D 32 = 0 from D.map_natCast 32]
  have h₅ : D (-48*x+56*j*N) = 0 := by
    simp [hd, hn, hx, show D 48 = 0 from D.map_natCast 48, show D 56 = 0 from D.map_natCast 56]
  have ht : Top D 4 (colP k Z j y) (y^4) := by
    have h₆ := (eig_term hh h₂ 1).below.step.step
    rw [pow_one] at h₆
    exact h₀.add_lower (((eig_term hh h₁ 3).below.add
      (eig_term hh (show D 4 = 0 from D.map_natCast 4) 2).below.step).add h₆)
  have hq : Top D 4 (colQ j y) (y^4) := h₀.add_lower ((eig_term hh h₃ 3).below.add
    (eig_term hh (show D 20 = 0 from D.map_natCast 20) 2).below.step)
  have hl : Top D 3 (colT N x j y) (-32*N*y^3) :=
    (eig_term hh h₄ 3).add_lower (eig_term hh h₅ 2).below
  exact wr_exclude hu hb hc hh hd ht hq hl hr

end QS.ActiveClock.Polar
