module

public import QS.Lib.ParticularPlaceLargeValue
public import QS.Lib.ParticularPlaceLarge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {t w : F} {A V Z : ℂ} {a : ℚ}

open Face Rows Cert

theorem large_compare (hq : eval (jet h x p Y u) rowQ = 0)
    (hc : CIdentity h u x p Y) (hk : k ≠ 0) (hx : HasLimit v (t * x) 1)
    (l : Scale h v t) (hk' : v k < 1 ∨ 1 < v k)
    (hh : v (t * k⁻¹ ^ 2) < 1) (hw : w = t ^ 2 * k⁻¹ ^ 2)
    (ht : HasLimit v (t * (h.diff t / t)) (-A))
    (hd : HasLimit v (t * (h.diff w / w)) (-(2 * (A + V))))
    (hp : HasLimit v (t * p) (1 + V)) (hy : HasLimit v (w * Y) Z)
    (ha : a < -2 ∨ 0 < a) (hA : A = a * V) (hr : 2 * u 2 * Z = A - 1) : A = 1 := by
  have H (f g : F) (κ D y : ℤ) (nf : f ≠ 0) (ng : g ≠ 0) (hf : v f < 1) (hg : v g < 1)
      (ef : f ^ κ * k = 1) (eg : f ^ D * g = t) (ew : f ^ y * g ^ (2 : ℤ) = w) :
      Chart v f g (weight κ D y) largeW (jet h x p Y u)
        (amplitudes u 1 1 (1 + V) Z A (2 * (A + V))) := by
    apply chart u nf ng hf hg <;> try simp only [zpow_zero, zpow_one, mul_one, eg]
    · exact l
    · exact ht
    · rw [ew]
      exact hd
    · rw [ef]; exact limit_one v
    · exact one_ne_zero
    · exact hx
    · exact hp
    · rw [ew]
      exact hy
  rcases hk' with h0 | h0
  · have h1 := H k (t * k⁻¹ ^ 2) (-1) 2 2 hk
      (mul_ne_zero l.ne (pow_ne_zero 2 (inv_ne_zero hk))) h0 hh
      (by simp [hk]) (by simp; field_simp) (by rw [hw]; simp; field_simp)
    exact large_value ha hA hr (h1.vanish left_q hq) (h1.vanish left_c hc)
  have h2 := H k⁻¹ t 1 0 2 (inv_ne_zero hk) l.ne
    (limit_zero.mp (limit_inv_pole h0)) l.small (by simp [hk]) (by simp)
    (by rw [hw]; simp; ring)
  apply large_value ha hA hr
  · rw [left_right_q]; exact h2.vanish right_q hq
  · rw [left_right_c]; exact h2.vanish right_c hc

theorem large_log (l : Scale h v t) (hk : k ≠ 0)
    (hl : HasLimit v (t * (h.diff k / k)) V)
    (ht : HasLimit v (t * (h.diff t / t)) (-A)) :
    HasLimit v (t * (h.diff (t ^ 2 * k⁻¹ ^ 2) / (t ^ 2 * k⁻¹ ^ 2))) (-(2 * (A + V))) := by
  have he := h.log_inv hk hl
  have hd := Scale.log_mul l.ne l.ne ht ht
  have hh := Scale.log_mul (inv_ne_zero hk) (inv_ne_zero hk) he he
  rw [← sq] at hd hh
  have hw := Scale.log_mul (pow_ne_zero 2 l.ne) (pow_ne_zero 2 (inv_ne_zero hk)) hd hh
  rwa [show -A + -A + (-V + -V) = -(2 * (A + V)) by ring] at hw

end QS.PressurePlace
