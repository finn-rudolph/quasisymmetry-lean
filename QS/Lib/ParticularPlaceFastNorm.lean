module

public import QS.Lib.ParticularPlaceFastSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The norm equation supplies one more coefficient. This also handles
b=0 with the same compactness argument. -/

public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k z K U W : F} {h : Curve F k}
  {N c b R e : ℂ}

theorem norm_eq {E : Type*} [Field E] [CharZero E] {x Y n N z b t K W M R : E}
    (hk : K ≠ 0) (hn : N = n ^ 2) (hy : K * (Y - t) = b * n)
    (hu : 2 * (K * x) ^ 2 = 2 * N * K * (z + N) - N * K ^ 2 - 2 * N)
    (hw : 4 * W ^ 2 + K - 2 * (1 - b) * z = 4 * R)
    (he : K * x - (2 * b * N - z) * W = 0)
    (hg : 4 * ((W + b * x) ^ 2 + Y ^ 2) + K - 2 * z = 4 * M) :
    (2 * (M - R - t ^ 2) + 3 * b ^ 2 * N) * K - 2 * b * (2 * b * N - z) *
      ((1 - b) * z + 2 * R) - 2 * b ^ 2 * N * (z + N) - 4 * b * n * t = 0 := by
  apply mul_left_cancel₀ hk
  linear_combination -K ^ 2 * hg / 2 + (K ^ 2 / 2 + b * (2 * b * N - z) * K) * hw +
    b ^ 2 * hu + 4 * b * K * W * he + 2 * (K * (Y + t) + b * n) * hy - 2 * b ^ 2 * hn

theorem norm_coeff {t M n : ℂ} (hz : h.diff z ≠ 0)
    (hk : z ^ 2 = 2 * algebraMap ℂ F N * K + algebraMap ℂ F c)
    (he : (2 * (algebraMap ℂ F M - algebraMap ℂ F R - algebraMap ℂ F t ^ 2) +
        3 * algebraMap ℂ F b ^ 2 * algebraMap ℂ F N) * K -
      2 * algebraMap ℂ F b * (2 * algebraMap ℂ F b * algebraMap ℂ F N - z) *
        ((1 - algebraMap ℂ F b) * z + 2 * algebraMap ℂ F R) -
      2 * algebraMap ℂ F b ^ 2 * algebraMap ℂ F N * (z + algebraMap ℂ F N) -
      4 * algebraMap ℂ F b * algebraMap ℂ F n * algebraMap ℂ F t = 0) :
    4 * N * b * (2 * R - 3 * b * N + 2 * b ^ 2 * N) = 0 := by
  let P := 2 * (M - R - t ^ 2) + 3 * b ^ 2 * N
  have hi := Curve.coeff2 (c := P + 4 * N * b * (1 - b))
    (d := 4 * N * b * (2 * R - 3 * b * N + 2 * b ^ 2 * N))
    (e := -c * P - 16 * b ^ 2 * N ^ 2 * R - 4 * b ^ 2 * N ^ 3 - 8 * N * b * n * t) hz (by
      unfold P
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one]
      linear_combination 2 * algebraMap ℂ F N * he + (2 * (algebraMap ℂ F M -
        algebraMap ℂ F R - algebraMap ℂ F t ^ 2) + 3 * algebraMap ℂ F b ^ 2 *
        algebraMap ℂ F N) * hk)
  exact hi.2.1

theorem impossible (hn : N ≠ 0)
    (h₂ : coef2 N c b R = 0) (h₁ : coef1 N c b R = 0) (h₀ : coef0 N c b R = 0)
    (he : 4 * N * b * (2 * R - 3 * b * N + 2 * b ^ 2 * N) = 0) : False := by
  unfold coef2 at h₂
  unfold coef1 at h₁
  unfold coef0 at h₀
  by_cases hb : b = 0
  · subst b
    have hc : c = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination -h₁ / 4
    subst c
    exact pow_ne_zero 2 hn (by linear_combination -h₀ / 8)
  have hr := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hn) hb)
  apply pow_ne_zero 3 hn
  linear_combination (h₁ - 4 * N * (b - 1) * h₂ - 16 * N ^ 2 * (2 * b - 1) * hr) / 16

end QS.PressurePlace.Fast
