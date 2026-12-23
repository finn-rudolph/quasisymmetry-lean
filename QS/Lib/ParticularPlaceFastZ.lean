module

public import QS.Lib.ParticularPlaceFastJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t L N A z W K b : F}

def coord {E : Type*} [Field E] (K N x : E) :=
  (K * (2 * x ^ 2 + N) + 2 * N / K - 2 * N ^ 2) / (2 * N)

theorem coord_eq (hn : N ≠ 0) (K x : F) :
    2 * N * coord K N x = K * (2 * x ^ 2 + N) + 2 * N / K - 2 * N ^ 2 :=
  mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn)

theorem coord_shape (hn : N ≠ 0) (hk : K ≠ 0) (x : F) :
    2 * (K * x) ^ 2 = 2 * N * K * (coord K N x + N) - N * K ^ 2 - 2 * N := by
  unfold coord
  field_simp
  ring

theorem Frame.slope (l : Frame h v t L N A x) (hk : K = -4 * t ^ 2) :
    v (t * (coord K N x - 4 * A * t)) ≤ 1 := by
  have hv := l.place
  have ht := l.pole
  have hn := pole_ne ht
  have hN : N ≠ 0 := v.ne_zero_iff.mp (l.unit.symm ▸ (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0))
  have h4 : v (4 : F) = 1 := by
    simpa only [map_ofNat] using hv.const_eq (show (4 : ℂ) ≠ 0 by norm_num)
  have hK : v (t * (N / K)) ≤ 1 := by
    rw [← mul_div_assoc, map_div₀, map_mul, hk, map_mul, v.map_neg, h4, one_mul, l.unit,
      mul_one, div_le_one₀ (zero_lt_one.trans (sq_pole ht)), sq, map_mul]
    exact le_mul_of_one_le_right zero_le ht.le
  have ha := v.map_add_le (v.map_sub_le (reg_mul (reg_mul (show v (-4 : F) ≤ 1 by rw [v.map_neg]; exact h4.le) l.bounded) l.third)
    (reg_mul l.second (v.map_sub_le (reg_mul (hv.num 2) l.first) l.unit.le))) hK
  rw [← one_mul (v (t * _)), ← l.unit, ← map_mul]
  rw [show N * (t * (coord K N x - 4 * A * t)) =
      -4 * A * (t ^ 3 * (2 * (x - A) + N * t⁻¹ - A * N * (t⁻¹) ^ 2)) -
      (t ^ 2 * (2 * (x - A) + N * t⁻¹)) * (2 * (t * (x - A)) - N) +
      t * (N / K) by
        rw [hk]
        unfold coord
        field_simp
        linear_combination -16 * t ^ 2 * (t ^ 2 + N) * l.root, l.unit]
  exact ha

end QS.PressurePlace.Fast
