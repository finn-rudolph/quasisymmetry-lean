module

public import QS.Lib.ParticularPlaceLargeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w : F} {r : PressureProfiles} {a : ℚ} {c : ℂ}

open Rows

theorem High.spin (l : High h v x p t a) (m : Motion h n x p Y) :
    HasLimit v (t ^ 2 * k⁻¹ ^ 2 * Y) 0 := by
  simpa [sq] using l.scale.riccati m l.log l.tilt l.height

theorem High.spinning (l : High h v x p t a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0) (hw : w ≠ 0)
    (h₀ : HasLimit v w 0) (hc : HasLimit v (t * (h.diff w / w)) (-c))
    (hp : HasLimit v (w * p) 0) (hy : HasLimit v (w * Y) 1) (hk : HasLimit v (w * k) 0) :
    (a + 4 * c) * (c - a - 1) = 0 := by
  have hv := l.scale.place
  have hh := (hp.pow hv 2).add (hy.pow hv 2)
  rw [mul_pow, mul_pow, ← mul_add, zero_pow two_ne_zero, zero_add, one_pow] at hh
  have hb := Scale.log_mul hw hw hc hc
  rw [← sq] at hb
  have ha := (l.scale.zero.mul h₀ hv).mul hy hv
  rw [show t * w * (w * Y) = t * w ^ 2 * Y by ring, zero_mul, zero_mul] at ha
  have hk' := hk.pow hv 2
  rw [mul_pow, mul_comm, zero_pow two_ne_zero] at hk'
  obtain ⟨_, hu⟩ := l.scale.det_limit hg (hh.reg hv)
  have he := hq.balance l.scale (pow_ne_zero _ hw) l.log hb (h₀.pow hv 2) l.tilt l.rate
    l.height (l.spin m) ha hk' hh hu
  unfold weighted at he
  linear_combination he / 4

theorem High.spin_test (l : High h v x p t a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0) (hk : ord v k ≠ 0)
    (hx : v x < v Y) (hy : v k < v Y) :
    1 < v k ∧ ord v Y = ord v x + ord v k := by
  have hv := l.scale.place
  have hp : v p ≤ v x := by
    have he := v.map_add_le l.same.le (le_refl (v x))
    rwa [sub_add_cancel] at he
  have hY := l.pole.trans hx
  have ny := pole_ne hY
  have h1 : HasLimit v (Y⁻¹ * p) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hY)]; exact hp.trans_lt hx)
  have h2 : HasLimit v (Y⁻¹ * k) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hY)]; exact hy)
  have hd := l.scale.log m.nk hk l.vel ny
  rw [one_mul] at hd
  have he := l.spinning m hq hg (inv_ne_zero ny) (limit_inv_pole hY) (h.log_inv ny hd)
    h1 (limit_inv_mul v ny) h2
  have he' : (a + 4 * (ord v Y / ord v k)) * (ord v Y / ord v k - a - 1) = 0 := by
    exact_mod_cast he
  rw [l.rel] at he'
  have h3 := (ord_neg (pole_ne l.pole)).mpr l.pole
  have h4 := (ord_lt ny (pole_ne l.pole)).mpr hx
  rcases mul_eq_zero.mp he' with h5 | h5
  · field_simp at h5
    linarith only [h3, h4, h5]
  field_simp at h5
  rw [← ord_neg m.nk]
  constructor <;> linarith only [h4, h5]

end QS.PressurePlace
