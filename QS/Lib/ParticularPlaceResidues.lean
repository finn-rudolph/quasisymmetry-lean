module

public import QS.Lib.ParticularPlaceFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

/-- At a zero of k the residues of k²x, k²p and k²Y are n times X, P and b, respectively. -/
structure ZeroData (v : Valuation F ℤᵐ⁰) (n : ℂ) (k x p Y : F) (X P b : ℂ) : Prop where
  tilt : HasLimit v (k ^ 2 * x) (X * n)
  rate : HasLimit v (k ^ 2 * p) (P * n)
  spin : HasLimit v (k ^ 2 * Y) (b * n)
  eqn : (2 * P - X) * X - 1 + 2 * b = 0

theorem Curve.residue_mul (h : Curve F k) (hv : IsPlace v) (hn : n ≠ 0) (hx : v x ≤ 1) :
    ∃ a : ℂ, HasLimit v x (a * n) := by
  obtain ⟨a, ha⟩ := h.residue hv hx
  exact ⟨a / n, by rwa [div_mul_cancel₀ _ hn]⟩

theorem Motion.zero_data (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hp : v (k ^ 2 * p) ≤ 1) (hy : v (k ^ 2 * Y) ≤ 1) :
    ∃ X P b : ℂ, ZeroData v n k x p Y X P b := by
  obtain ⟨X, hx⟩ := h.residue_mul hv m.nn (m.zero_bound hv hk hp hy)
  obtain ⟨P, hp'⟩ := h.residue_mul hv m.nn hp
  obtain ⟨b, hy'⟩ := h.residue_mul hv m.nn hy
  refine ⟨X, P, b, hx, hp', hy', ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 m.nn)
  linear_combination m.zero_leading hv hk hx hp' hy'

end QS.PressurePlace
