module

public import QS.Proofs.PlaceAffineParams
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! L1 → L2. For the Lean coefficient e the numerator in L1 is ye·z.
Use the signed scale ℓ = n/e. Then ℓ² = c and U = ey/c. This makes
the calculation valid over ℂ without a choice of positive square root. -/

@[expose] public section

namespace QS.PressurePlace.Affine.Linear

open Cert Rows Face Formula

noncomputable section

def nValue := mul (mul (x 2) ell3) (x 6)
def tValue := add (c 5) (add (mul (c (-4)) (x 2)) (mul (c (-1)) (x 3)))
def sValue := add (c 5) (add (mul (c (-2)) (x 1)) (mul (c (-4)) (x 2)))
def left4 := mul (c 339889) (mul (x 2) (x 2))
def right4 := mul (c 25) (x 3)

structure Normal (u : ℕ → ℂ) : Prop where
  un : u 2 ≠ 0
  sn : u 3 ≠ 0
  ln : u 4 ≠ 0
  n : u 7 = nValue.val u
  y : 583 * u 5 = 5
  yi : 5 * u 6 = 583
  fourth : left4.val u * u 4 ^ 4 = right4.val u
  t : 2 * u 1 = tValue.val u
  s : u 3 = sValue.val u

variable {w : ℕ → ℂ} {y t₀ b c₀ e : ℂ}

theorem normalize (hwn : w 2 ≠ 0) (hi : w 2 * w 3 = 1)
    (hd : 2 - 4 * w 25 + 2 * w 27 - w 37 = 8 + 80 * y)
    (hy : y = 5 / 583) (hn : e ^ 2 * c₀ = w 2 ^ 2)
    (ha : c₀ + (b - 4) * e * y = w 2 ^ 2)
    (hs : 2 * w 2 * t₀ = 4 * e * c₀ - b * e ^ 2 * y) :
    ∃ ℓ U S, ScaleFit true w t₀ y ℓ U c₀ e (b * e) (b * w 2) ∧
      Normal (params w t₀ y ℓ U S) := by
  have hn2 := pow_ne_zero 2 hwn
  have hec : e ^ 2 * c₀ ≠ 0 := hn.symm ▸ hn2
  have he : e ≠ 0 := by rintro rfl; simp at hec
  have hc := right_ne_zero_of_mul hec
  have ny : y ≠ 0 := by rw [hy]; norm_num
  let ℓ := w 2 / e
  let U := e * y / c₀
  let S := e ^ 2
  have hl : ℓ ≠ 0 := div_ne_zero hwn he
  have hu : U ≠ 0 := div_ne_zero (mul_ne_zero he ny) hc
  have hL : ℓ * ℓ = c₀ := by
    unfold ℓ
    field_simp
    linear_combination -hn
  have hn' : e * ℓ = w 2 := mul_div_cancel₀ _ he
  have he' : U * (ℓ * ℓ) * y⁻¹ = e := by
    rw [hL]; unfold U; field_simp
  have ht : 4 - 2 * (t₀ / ℓ) = b * U := by
    unfold U ℓ
    field_simp
    apply mul_left_cancel₀ he
    linear_combination -2 * t₀ * hn - w 2 * hs
  have hS : S = 5 - 2 * (t₀ / ℓ) - 4 * U := by
    rw [show 5 - 2 * (t₀ / ℓ) = 1 + b * U by linear_combination ht]
    unfold S U
    field_simp
    linear_combination hn - ha
  have h4 : 339889 * (U * U) * ℓ ^ 4 = 25 * S := by
    rw [show ℓ ^ 4 = c₀ ^ 2 by rw [← hL]; ring]
    unfold U S
    rw [hy]
    field_simp; ring
  refine ⟨ℓ, U, S, ⟨hl, hi, hd, hL, he', ?_, ?_⟩,
    ⟨hu, pow_ne_zero _ he, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [shapeValue, ↓reduceIte, ht]
    linear_combination b * he'
  · simp only [shapeValue, ↓reduceIte, ht]
    linear_combination b * ℓ * he' + b * hn'
  · simp only [nValue, ell3, ell2, val, params]
    linear_combination -ℓ * he' - hn'
  · change 583 * y = 5; rw [hy]; norm_num
  · change 5 * y⁻¹ = 583; rw [hy]; norm_num
  · norm_num [left4, right4, params, val]
    exact h4
  · norm_num [tValue, params, val]
    linear_combination hS
  norm_num [sValue, params, val]
  linear_combination hS

end

end QS.PressurePlace.Affine.Linear
