module

public import QS.Lib.ParticularPlaceCubicRoot
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elimination at the one-sided edges. Only the monic cubic argument needs
the rationality of the pole order. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero



theorem det_zero {w y a b c d e f g h i : ℂ}
    (q : a*w + b*y + c = 0) (s : d*w + e*y + f = 0) (t : g*w + h*y + i = 0) :
    c*(d*h-g*e) + f*(g*b-a*h) + i*(a*e-d*b) = 0 := by
  linear_combination (d*h-g*e)*q + (g*b-a*h)*s + (a*e-d*b)*t

theorem inside_false {d α : ℚ} (hd : 0 < d) (ha : α ≠ 0)
    (q : (d : ℂ)^2 - d - 2 - α = 0)
    (s : -6*(α : ℂ)^2 - 7*α*(d : ℂ)^2 + 68*α*d - 160*α + (d : ℂ)^4 -
      9*(d : ℂ)^3 - 8*(d : ℂ)^2 + 192*d - 296 = 0) : False := by
  have he : (α : ℂ) = (d : ℂ)^2 - d - 2 := by linear_combination -q
  rw [he] at s
  have h : (d : ℂ) * (d - 2) * (2*(d : ℂ)^2 - 9*d + 16) = 0 := by
    linear_combination -s / 6
  have h' : d * (d - 2) * (2*d^2 - 9*d + 16) = 0 := by exact_mod_cast h
  have hz : 2*d^2 - 9*d + 16 ≠ 0 := by nlinarith [sq_nonneg (4*d - 9)]
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h').resolve_right hz)).resolve_left hd.ne')
  rw [h2] at he
  norm_num at he
  exact ha he

theorem two_zero {a : ℚ} (ha : 0 < a) (ha' : a < 2) (k z : ℂ)
    (q : k + (2*(a : ℂ)^2 - 6*a - 4)*z = 0)
    (s : ((a : ℂ)^2 - 2*a - 8)*k + (2*(a : ℂ)^4 + 2*(a : ℂ)^3 -
      104*(a : ℂ)^2 - 328*a - 256)*z = 0) : k = 0 := by
  have hn : (a + 2) * (a^2 - 10*a - 12) ≠ 0 :=
    mul_ne_zero (by linarith) (by nlinarith)
  have hn' : ((a : ℂ) + 2) * ((a : ℂ)^2 - 10*a - 12) ≠ 0 := by exact_mod_cast hn
  have hz : z = 0 := by
    apply (mul_eq_zero.mp (show ((a : ℂ)+2)*((a : ℂ)^2-10*a-12)*z = 0 from ?_)).resolve_left hn'
    linear_combination (s - ((a : ℂ)^2 - 2*a - 8)*q) / 12
  simpa [hz] using q

theorem plus_impossible {a : ℚ} (ha : 0 < a) (hu : a < 2) (w y : ℂ)
    (q : (4*(a : ℂ)^2 - 24*a + 40)*w + (-2)*y + (-a - 3 : ℂ) = 0)
    (s : (-4*(a : ℂ)^4 + 56*(a : ℂ)^2 - 192*a - 96)*w +
      (2*(a : ℂ)^2 + 24*a + 24)*y + ((a : ℂ)^3 + 9*(a : ℂ)^2 + 48*a + 60) = 0)
    (t : (-4*(a : ℂ)^5 + 72*(a : ℂ)^3 - 144*(a : ℂ)^2 - 896*a - 384)*w +
      (2*(a : ℂ)^3 + 36*(a : ℂ)^2 + 160*a + 96)*y +
      ((a : ℂ)^4 + 9*(a : ℂ)^3 + 86*(a : ℂ)^2 + 384*a + 240) = 0) : False := by
  have hd := det_zero q s t
  have he : (a : ℂ) * (a - 2 : ℂ)^2 * ((a : ℂ)^2 + 6*a + 4) = 0 := by
    linear_combination hd / 1152
  have he' : a * (a - 2)^2 * (a^2 + 6*a + 4) = 0 := by exact_mod_cast he
  exact (mul_ne_zero (mul_ne_zero ha.ne' (pow_ne_zero 2 (sub_ne_zero.mpr hu.ne)))
    (show a^2 + 6*a + 4 ≠ 0 by nlinarith)) he'

private theorem small_cubic {a : ℚ} (ha : 0 < a) (hu : a < 2) :
    a^3 + 15*a^2 + 21*a - 18 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := cubic_integer (z := a) (-15) (-21) 18 (by norm_num; linarith)
  have h1 : 0 < k := by exact_mod_cast (show (0 : ℚ) < k by linarith)
  have h2 : k < 2 := by exact_mod_cast (show (k : ℚ) < 2 by linarith)
  rw [hk, show k = 1 by omega] at h
  norm_num at h

theorem minus_exception {a : ℚ} (ha : 0 < a) (hu : a < 2) (w y T : ℂ)
    (ht : (a : ℂ)*T = 4)
    (q : (4*(a : ℂ)^2 - 28*a + 24)*w + (T - 2)*y + (2*T + a - 9) = 0)
    (s : (-4*(a : ℂ)^4 + 28*(a : ℂ)^3 + 192*(a : ℂ)^2 + 288)*w +
      (2*(a : ℂ)^2 - 16*a - 24)*y + (-(a : ℂ)^3 + 9*(a : ℂ)^2 - 2*a) = 0)
    (t : (-4*(a : ℂ)^5 + 28*(a : ℂ)^4 + 424*(a : ℂ)^3 + 1328*(a : ℂ)^2 + 1248*a)*w +
      (2*(a : ℂ)^3 - 4*(a : ℂ)^2 - 80*a - 128)*y +
      (-(a : ℂ)^4 + 9*(a : ℂ)^3 + 80*(a : ℂ)^2 + 60*a - 112) = 0) :
    a = 1 ∧ y = 0 ∧ w = -1/84 := by
  have hq : ((a : ℂ)*(4*(a : ℂ)^2 - 28*a + 24))*w + (4 - 2*a : ℂ)*y +
      ((8 : ℂ) + (a : ℂ)^2 - 9*a) = 0 := by
    linear_combination (a : ℂ)*q - (y + 2)*ht
  have he : ((a : ℂ)-4)*(a-1 : ℂ)*(a+2 : ℂ)*((a : ℂ)^3+15*(a : ℂ)^2+21*a-18) = 0 := by
    linear_combination (det_zero hq s t) / 1152
  have he' : (a-4)*(a-1)*(a+2)*(a^3+15*a^2+21*a-18) = 0 := by exact_mod_cast he
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp he').resolve_right (small_cubic ha hu))).resolve_right
    (by linarith))).resolve_left (by linarith))
  subst a
  norm_num at hq s
  refine ⟨rfl, ?_, ?_⟩
  · exact hq
  · linear_combination (s + 38*hq) / 504

end QS.PressurePlace.SignedZero
