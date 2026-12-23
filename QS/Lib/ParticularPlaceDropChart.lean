module

public import QS.Lib.ParticularPlaceTripleChart
public import QS.Lib.ParticularPlaceDropShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w g : F} {b : ℚ} {S Z c : ℂ} {y : ℤ} {u : ℕ → ℂ}

open Face Rows

theorem small_wt (y : ℤ) : smallW y = wt (-1) 0 2 2 y := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | _ + 19 => first | rfl | simp [smallW, weight, wt]

theorem fall_wt : fallW = wt 0 0 1 1 (-1) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | _ + 19 => rfl

theorem norm_wt : normW = wt 0 0 0 0 (-1) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | _ + 19 => rfl

theorem Face.Chart.swap_shift {A B C : ℕ → ℤ} {f : ℕ → F} {a : ℕ → ℂ}
    (l : Chart v k t A B (shift g C f) a) (hg : g ≠ 0) (hg' : v g < 1) :
    Chart v k g A C (shift t B f) a := by
  refine ⟨l.place, l.nt, hg, l.st, hg', fun i => ?_⟩
  unfold shift
  rw [mul_left_comm (g ^ _)]
  exact l.limits i

theorem Face.Chart.shift_sign {A B C : ℕ → ℤ} {f : ℕ → F} {a : ℕ → ℂ}
    (l : Chart v k t A B (shift g C f) a) (j : ℂ) :
    Chart v k t A B (shift g C (putSign (algebraMap ℂ F j) f)) (putSign j a) := by
  have he : shift g C (putSign (algebraMap ℂ F j) f) =
      putSign (algebraMap ℂ F j) (shift g C f) := by
    funext i
    by_cases hi : i = 19
    · subst i; simp [shift, putSign, cap]
    simp [shift, putSign, hi]
  rw [he]
  exact l.sign j

theorem Face.shift_one (C : ℕ → ℤ) (f : ℕ → F) : shift 1 C f = f := by
  funext i; simp [shift]

theorem Speed.drop_chart (l : Speed h v x p t b) (m : Motion h (u 2) x p Y)
    (hk : v k < 1) (hg : g ≠ 0)
    (hx : HasLimit v (x - algebraMap ℂ F (J * u 2) / k ^ 2) S)
    (hw : k ^ y * (t / k ^ 2)⁻¹ * g⁻¹ = w)
    (hd : HasLimit v (t * (h.diff w / w)) (-c))
    (hy : HasLimit v (w * (p - algebraMap ℂ F J * Y)) Z) :
    Chart v k (t / k ^ 2) (smallW y) fallW (Face.shift g normW (corrected h x p Y u J))
      (putSign J (amplitudes u 1 S 1 Z b c)) := by
  have h2 := pow_ne_zero 2 m.nk
  have hs : v (t / k ^ 2) < 1 := by rw [div_eq_mul_inv, ← inv_pow]; exact limit_zero.mp l.height
  rw [small_wt, fall_wt, norm_wt]
  apply Chart.shift_sign
  have he : k ^ (2 : ℤ) * (t / k ^ 2) ^ (1 : ℤ) * g ^ (0 : ℤ) = t := by
    simp [mul_div_cancel₀ _ h2]
  refine chart3 u m.nk (div_ne_zero l.scale.ne h2) hg hk hs he he ?_ l.scale l.log l.log hd
    ?_ one_ne_zero ?_ l.rate hy
  · simpa using hw
  · simpa using limit_inv_mul v m.nk
  · simpa using hx

end QS.PressurePlace
