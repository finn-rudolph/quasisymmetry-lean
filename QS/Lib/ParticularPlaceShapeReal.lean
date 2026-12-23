module

public import QS.Lib.ParticularPlaceShape
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reality of affine coefficients in the field of the real germs.
This only concerns constants and the center, never residues at complex places. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {b t e : ℂ} {z : F}

open TaylorField

namespace Tilt

theorem conj_const (t : ℂ) :
    laurentConj (algebraMap ℂ ℂ⸨X⸩ t) = algebraMap ℂ ℂ⸨X⸩ (starRingEnd ℂ t) := by
  rw [mapC, mapC]
  ext i
  simp only [laurentConj, coeff_laurentMap, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem of_conj {t : ℂ} (he : starRingEnd ℂ t = t) : (t.re : ℂ) = t := by
  have h1 : -t.im = t.im := congrArg Complex.im he
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linear_combination h1 / 2

theorem coe_const (F : IntermediateField ℂ ℂ⸨X⸩) (t : ℂ) :
    ((algebraMap ℂ F t : F) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ t := rfl

theorem real_affine (h : Curve F k)
    (hk : laurentConj k = k) (hy : laurentConj Y = Y)
    (hn : n ≠ 0) (hn' : starRingEnd ℂ n = n)
    (ht : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F n) :
    (b.re : ℂ) = b ∧ (t.re : ℂ) = t := by
  have hu : k ^ 2 * (Y - algebraMap ℂ F (starRingEnd ℂ t)) =
      algebraMap ℂ F (starRingEnd ℂ b) * algebraMap ℂ F n := by
    apply Subtype.ext
    have h1 := congrArg (fun q : F => laurentConj (q : ℂ⸨X⸩)) ht
    push_cast at h1 ⊢
    simpa only [coe_const, map_mul, map_sub, map_pow, conj_const, hk, hy, hn'] using h1
  obtain ⟨a, _, c⟩ := Curve.coeff2 (z := k) (c := starRingEnd ℂ t - t) (d := 0)
    (e := (starRingEnd ℂ b - b) * n) h.diff_k_ne (by
      simp only [map_mul, map_sub, map_zero]
      linear_combination ht - hu)
  exact ⟨of_conj (sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_right hn)), of_conj (sub_eq_zero.mp a)⟩

theorem real_ratio (hk : laurentConj k = k) (hx : laurentConj x = x)
    (hz : laurentConj z = z) (nz : z ≠ 0)
    (he : k ^ 2 * (x - z) = algebraMap ℂ F e * z) : (e.re : ℂ) = e := by
  have h1 : k ^ 2 * (x - z) = algebraMap ℂ F (starRingEnd ℂ e) * z := by
    apply Subtype.ext
    have h2 := congrArg (fun q : F => laurentConj (q : ℂ⸨X⸩)) he
    push_cast at h2 ⊢
    simpa only [coe_const, map_mul, map_sub, map_pow, conj_const, hk, hx, hz] using h2
  exact of_conj ((algebraMap ℂ F).injective (mul_right_cancel₀ nz (h1.symm.trans he)))

end Tilt

end QS.PressurePlace
