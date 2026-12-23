module

public import QS.Lib.ParticularPlaceDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The chart at a large logarithmic speed L. The leading spin
can grow faster than L only if it is at most of order k. -/

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t w : F} {r : PressureProfiles} {b c Z K : ℂ}

open Rows

structure Speed (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p t : F) (b : ℂ) : Prop where
  scale : Scale h v t
  tilt : HasLimit v (t * x) 0
  rate : HasLimit v (t * p) 1
  height : HasLimit v (t * k⁻¹ ^ 2) 0
  log : HasLimit v (t * (h.diff t / t)) (-b)
  vel : HasLimit v (t * (h.diff k / k)) 1

theorem Motion.speed_chart (m : Motion h n x p Y) (hv : IsPlace v)
    (hk : ord v k ≠ 0) (hl : 1 < v (p - x)) (hx : v x < v (p - x))
    (hh : v (k⁻¹ ^ 2) < v (p - x)) :
    Speed h v x p (p - x)⁻¹ ((ord v (p - x) / ord v k : ℚ) : ℂ) := by
  have hn := pole_ne hl
  have hs := limit_inv_mul v hn
  have ht : HasLimit v ((p - x)⁻¹ * x) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hl)]; exact hx)
  have h1 : HasLimit v ((p - x)⁻¹ * p) 1 := by
    simpa only [← mul_add, sub_add_cancel, add_zero] using hs.add ht
  have hw : HasLimit v ((p - x)⁻¹ * k⁻¹ ^ 2) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hl)]; exact hh)
  have hs' : HasLimit v ((p - x)⁻¹ * (h.diff k / k)) 1 := by rw [m.log_k]; exact limit_inv_mul v hn
  have l := h.scale hv (inv_ne_zero hn) (limit_zero.mp (limit_inv_pole hl)) m.nk hk (hs'.reg hv)
  refine ⟨l, ht, h1, hw, ?_, hs'⟩
  have he := l.log m.nk hk hs' hn
  rw [one_mul] at he
  rw [Rat.cast_div]
  exact h.log_inv hn he

theorem Speed.spin (l : Speed h v x p t b) (m : Motion h n x p Y) :
    HasLimit v (t ^ 2 * k⁻¹ ^ 2 * Y) 0 := by
  simpa using l.scale.riccati m l.log l.tilt l.height

theorem Speed.leading (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0) (hw : w ≠ 0)
    (h₀ : HasLimit v w 0) (hc : HasLimit v (t * (h.diff w / w)) (-c))
    (hp : HasLimit v (w * p) 0) (hy : HasLimit v (w * Y) Z) (hk : HasLimit v (w * k) K) :
    8 * c * (2 * c + b - 2) * Z ^ 2 + 2 * b * K ^ 2 = 0 := by
  have hv := l.scale.place
  have hh := (hp.pow hv 2).add (hy.pow hv 2)
  rw [mul_pow, mul_pow, ← mul_add, zero_pow two_ne_zero, zero_add] at hh
  have hb := Scale.log_mul hw hw hc hc
  rw [← sq] at hb
  have ha := (l.scale.zero.mul h₀ hv).mul hy hv
  rw [show t * w * (w * Y) = t * w ^ 2 * Y by ring, zero_mul, zero_mul] at ha
  have hk' := hk.pow hv 2
  rw [mul_pow, mul_comm] at hk'
  obtain ⟨_, hu⟩ := l.scale.det_limit hg (hh.reg hv)
  have he := hq.balance l.scale (pow_ne_zero _ hw) l.log hb (h₀.pow hv 2) l.tilt l.rate
    l.height (l.spin m) ha hk' hh hu
  unfold weighted at he
  linear_combination he

theorem Speed.spin_size (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    {d : ℚ} (hb : b = d) (hk : ord v k ≠ 0)
    (hp : v p < v Y) (hy : 1 < v Y) (hy' : v k < v Y) :
    2 * (ord v Y / ord v k) + d - 2 = 0 := by
  have hY := pole_ne hy
  have h1 : HasLimit v (Y⁻¹ * p) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hy)]; exact hp)
  have h2 : HasLimit v (Y⁻¹ * k) 0 := limit_zero.mpr (by
    rw [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hy)]; exact hy')
  have hd := l.scale.log m.nk hk l.vel hY
  rw [one_mul] at hd
  have he := l.leading m hq hg (inv_ne_zero hY) (limit_inv_pole hy) (h.log_inv hY hd)
    h1 (limit_inv_mul v hY) h2
  rw [hb, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, add_zero] at he
  have hn : (ord v Y : ℂ) / (ord v k : ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast ord_ne_of_pole hy) (by exact_mod_cast hk)
  exact_mod_cast (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hn)

end QS.PressurePlace
