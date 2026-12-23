module

public import QS.Lib.ParticularPlaceFastShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k z K U W : F} {h : Curve F k}
  {N c b R e : ℂ}

theorem square_impossible {A B C l : ℂ} (hn : N ≠ 0)
    (h₄ : 8 * N * A ^ 2 + l ^ 2 = 0)
    (h₃ : 16 * N * A * B - 4 * N * l ^ 2 = 0)
    (h₂ : 8 * N * (2 * A * C + B ^ 2) - (4 * N ^ 2 + 2 * c) * l ^ 2 = 0)
    (h₁ : 16 * N * B * C + 4 * N * c * l ^ 2 = 0) : l = 0 := by
  by_cases ha : A = 0
  · simpa [ha] using h₄
  have hb : B = -2 * N * A := by
    apply mul_left_cancel₀ (mul_ne_zero hn ha)
    linear_combination (h₃ + 4 * N * h₄) / 16
  subst B
  have hc : C = -c * A := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn) ha)
    linear_combination (4 * N * c * h₄ - h₁) / 32
  subst C
  exfalso
  apply mul_ne_zero (pow_ne_zero 3 hn) (pow_ne_zero 2 ha)
  linear_combination (h₂ + (4 * N ^ 2 + 2 * c) * h₄) / 64

theorem nonsquare {A B C l : ℂ} (hn : N ≠ 0) (hz : h.diff z ≠ 0)
    (hu : 8 * algebraMap ℂ F N * U ^ 2 = quartic (algebraMap ℂ F N) (algebraMap ℂ F c) z)
    (he : algebraMap ℂ F A * z ^ 2 + algebraMap ℂ F B * z + algebraMap ℂ F C =
      algebraMap ℂ F l * U) : l = 0 := by
  have he' := congrArg (fun f : F => f ^ 2) he
  have hp := Curve.coeff4 (a := 8 * N * A ^ 2 + l ^ 2)
    (b := 16 * N * A * B - 4 * N * l ^ 2)
    (c := 8 * N * (2 * A * C + B ^ 2) - (4 * N ^ 2 + 2 * c) * l ^ 2)
    (d := 16 * N * B * C + 4 * N * c * l ^ 2)
    (e := 8 * N * C ^ 2 + (4 * N ^ 2 * c + 8 * N ^ 2 + c ^ 2) * l ^ 2) hz (by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      unfold quartic at hu
      linear_combination 8 * algebraMap ℂ F N * he' + (algebraMap ℂ F l) ^ 2 * hu)
  exact square_impossible hn hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1

theorem shapes (hn : N ≠ 0) (hz : h.diff z ≠ 0)
    (hk : z ^ 2 = 2 * algebraMap ℂ F N * K + algebraMap ℂ F c)
    (hu : 2 * U ^ 2 = 2 * algebraMap ℂ F N * K * (z + algebraMap ℂ F N) -
      algebraMap ℂ F N * K ^ 2 - 2 * algebraMap ℂ F N)
    (hw : 4 * W ^ 2 + K - 2 * (1 - algebraMap ℂ F b) * z = 4 * algebraMap ℂ F R)
    (he : U - (2 * algebraMap ℂ F b * algebraMap ℂ F N - z) * W = algebraMap ℂ F e) :
    e = 0 ∧ coef2 N c b R = 0 ∧ coef1 N c b R = 0 ∧ coef0 N c b R = 0 := by
  obtain ⟨hq, hi⟩ := shape hk hu hw he
  have hl := nonsquare (A := coef2 N c b R) (B := coef1 N c b R)
    (C := coef0 N c b R + 8 * N * e ^ 2) (l := 16 * N * e) hn hz hq (by
      unfold coef2 coef1 coef0 at hi ⊢
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
      linear_combination hi)
  have h0 := (mul_eq_zero.mp hl).resolve_left (mul_ne_zero (by norm_num) hn)
  refine ⟨h0, Curve.coeff2 hz ?_⟩
  unfold coef2 coef1 coef0 at hi ⊢
  simp only [h0, map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg] at hi ⊢
  linear_combination hi

end QS.PressurePlace.Fast
