module

public import QS.Lib.ParticularPlaceLargeNorm
public import QS.Lib.ParticularPlaceWeak
public import QS.Lib.ParticularPlaceCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {a d : ℚ} {t w : F} {Z : ℂ}

open Face Rows Cert

structure HighSign (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y t : F) (a : ℚ) (J : ℂ) : Prop
    extends High h v x p t a where
  hj : J ^ 2 = -1
  unit : (a : ℂ) + 1 ≠ 0
  spin : HasLimit v (t * Y) (-J * ((a : ℂ) + 1))

namespace HighSign

variable (l : HighSign h v x p Y t a J)

include l

theorem plus :
    HasLimit v (t * (p + algebraMap ℂ F J * Y)) (2 * ((a : ℂ) + 1)) := by
  have he := l.rate.add ((limit_const v J).mul l.spin l.scale.place)
  rw [mul_left_comm (algebraMap ℂ F J), ← mul_add, ← mul_assoc J, mul_neg, ← sq, l.hj,
    neg_neg, one_mul, ← two_mul] at he
  exact he

theorem signed_value (hg : HasLimit v (w * (p ^ 2 + Y ^ 2)) Z) :
    HasLimit v (w * t⁻¹ * (p - algebraMap ℂ F J * Y)) (Z / (2 * ((a : ℂ) + 1))) := by
  have hn := mul_ne_zero two_ne_zero l.unit
  have hu := l.plus.unit l.scale.place hn
  have hn' := v.ne_zero_iff.mp (hu.symm ▸ (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0))
  have he := hg.div l.plus l.scale.place hn
  rwa [signed_norm l.scale.ne l.hj, mul_left_comm, mul_div_cancel_left₀ _ hn', ← mul_assoc] at he

theorem signed_log (hw : w ≠ 0) (hd : HasLimit v (t * (h.diff w / w)) (-(d : ℂ))) :
    HasLimit v (t * (h.diff (w * t⁻¹) / (w * t⁻¹))) (-((d : ℂ) - a)) := by
  have he := Scale.log_mul hw (inv_ne_zero l.scale.ne) hd (h.log_inv l.scale.ne l.log)
  rwa [show -(d : ℂ) + - -(a : ℂ) = -((d : ℂ) - a) by ring] at he

theorem zero_chart (u : ℕ → ℂ) (hk : v k < 1) (nk : k ≠ 0)
    {B : ℂ} {g : F} (ng : g ≠ 0) {y : ℤ} (hw : k ^ y * (t / k ^ 2)⁻¹ * g⁻¹ = w)
    (hd : HasLimit v (t * (h.diff w / w)) (-B))
    (hy : HasLimit v (w * (p - algebraMap ℂ F J * Y)) Z) :
    Chart v k (t / k ^ 2) (wt (-1) 2 2 2 y) (wt 0 1 1 1 (-1))
      (Face.shift g normW (putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u)))
      (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a B)) := by
  have h2 := pow_ne_zero 2 nk
  have hs : v (t / k ^ 2) < 1 := by rw [div_eq_mul_inv, ← inv_pow]; exact limit_zero.mp l.height
  rw [norm_wt]
  apply Chart.shift_sign
  have he : k ^ (2 : ℤ) * (t / k ^ 2) ^ (1 : ℤ) * g ^ (0 : ℤ) = t := by
    simp [mul_div_cancel₀ _ h2]
  refine chart3 u nk (div_ne_zero l.scale.ne h2) ng hk hs he he ?_ l.scale l.log l.log hd
    ?_ one_ne_zero ?_ l.rate hy
  · simpa using hw
  · simpa using limit_inv_mul v nk
  · rw [he]; exact l.tilt

end HighSign

end QS.PressurePlace
