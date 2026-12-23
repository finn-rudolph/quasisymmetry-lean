module

public import QS.Lib.ParticularPlaceProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the common real coefficients and both bounded alternatives
from the speed dichotomy. -/

public section

namespace QS.PressurePlace

open Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {J : ℂ}
  {h : Curve F k} {v : Valuation F ℤᵐ⁰} {r : PressureProfiles}

theorem real_sign {a b c : ℝ} (hj : J ^ 2 = -1)
    (he : (a : ℂ) = (c : ℂ) + J * (b : ℂ)) : b = 0 ∧ a = c := by
  have h1 : ((a - c) : ℂ) = J * b := sub_eq_of_eq_add' he
  have h2 : (a - c) ^ 2 = -(b ^ 2) := by
    apply Complex.ofReal_injective
    push_cast
    rw [h1, mul_pow, hj, neg_one_mul]
  have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg (a - c)) (sq_nonneg b)).mp
    (by linarith only [h2])
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp h3.2, sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3.1)⟩

theorem Rows.QIdentity.bounded_of_speed (hq : QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hj : J ^ 2 = -1) (hx : HasLimit v x (J * r.n)) (hy : v Y ≤ 1)
    (hl : HasLimit v (p - x) (-J * r.n) ∨ HasLimit v (p - x) (-J * r.n / 2)) :
    BoundedInfinity v r x (p - x) Y := by
  rcases hl with hl | hl
  · have he := hq.slope m hv hk hx hj (a := -1) (by rwa [mul_neg_one, ← neg_mul]) hy
    have hh := real_sign (a := delta r) (b := r.b 1 1) (c := -1 / 2) hj (by
      rw [he]; push_cast; ring)
    exact ⟨hx.reg hv, hl.reg hv, hy, hh.1, J, hj, hx, Or.inl
      ⟨hh.2, hl, (m.infinity_full hv hk hj hx hl hy).2⟩⟩
  · have he := hq.slope m hv hk hx hj (a := -1 / 2)
      (by rw [show J * (r.n : ℂ) * (-1 / 2) = -J * r.n / 2 by ring]; exact hl) hy
    have hh := real_sign (a := delta r) (b := r.b 1 1) (c := 0) hj (by
      rw [he]; push_cast; ring)
    exact ⟨hx.reg hv, hl.reg hv, hy, hh.1, J, hj, hx, Or.inr ⟨hh.2, hl⟩⟩

theorem Rows.QIdentity.bounded_of_equation (hq : QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hx : v x ≤ 1) (hl : v (p - x) ≤ 1) (hy : v Y ≤ 1)
    (he : ∀ j a : ℂ, j ^ 2 = -1 → HasLimit v x (j * r.n) →
      HasLimit v (p - x) (j * r.n * a) → (a + 1) ^ 2 * (2 * a + 1) = 0) :
    BoundedInfinity v r x (p - x) Y := by
  obtain ⟨j, hj, hjx⟩ := m.infinity_sign hv hk hx hl hy
  obtain ⟨b, hb⟩ := h.residue hv hl
  let a := b / (j * (r.n : ℂ))
  have hba : j * r.n * a = b := mul_div_cancel₀ _ (mul_ne_zero (sign_ne hj) m.nn)
  have hbl : HasLimit v (p - x) (j * r.n * a) := hba.symm ▸ hb
  apply hq.bounded_of_speed m hv hk hj hjx hy
  rcases mul_eq_zero.mp (he j a hj hjx hbl) with ha | ha
  · rw [eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff two_ne_zero).mp ha), mul_neg_one, ← neg_mul]
      at hbl
    exact .inl hbl
  · right
    rw [show -j * (r.n : ℂ) / 2 = j * r.n * a by linear_combination (-j * r.n / 2) * ha]
    exact hbl

end QS.PressurePlace
