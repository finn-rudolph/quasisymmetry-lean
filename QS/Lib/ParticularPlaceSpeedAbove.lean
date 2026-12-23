module

public import QS.Lib.ParticularPlaceSpeedSigned
public import QS.Lib.ParticularPlaceSpeedSuper
public import QS.Lib.ParticularPlaceRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {b : ℚ} {t : F} {u : ℕ → ℂ}

open Rows Face Cert

theorem Speed.sign (l : Speed h v x p t b)
    (hk : v (k * t) < 1) (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) :
    ∃ j : ℂ, j ^ 2 = -1 ∧ HasLimit v (t * Y) (-j) := by
  have hv := l.scale.place
  have hh : v ((t * p) ^ 2 + (t * Y) ^ 2) < 1 := by
    rw [mul_pow, mul_pow, ← mul_add, mul_comm, map_mul]
    have he := sq_zero hk
    rw [mul_pow, map_mul] at he
    exact lt_of_le_of_lt (mul_le_mul_left hg _) he
  have hy := v.map_sub_le hh.le (reg_pow (l.rate.reg hv) 2)
  rw [add_sub_cancel_left] at hy
  obtain ⟨y, hy⟩ := h.residue hv (reg_of_sq hy)
  have he := ((l.rate.pow hv 2).add (hy.pow hv 2)).unique (limit_zero.mpr hh) hv
  rw [one_pow] at he
  exact ⟨-y, by rw [neg_sq]; exact eq_neg_of_add_eq_zero_right he, by rwa [neg_neg]⟩

theorem Speed.no_high (l : Speed h v x p t b) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hk : 1 < v k) (hb : 1 < b) (ht : v (k * t) < 1) : False := by
  have hv := l.scale.place
  have ht' := l.scale.ne
  have hk' := m.nk
  obtain ⟨j, hj, hy⟩ := l.sign ht (l.norm_size m hq hk (zero_lt_one.trans hb))
  have hg' := l.norm_limit m hq hg hk (zero_lt_one.trans hb) (hy.reg hv)
  have hu := signed_unit hv hj l.rate hy
  have hn := hu.unit hv (by norm_num)
  have hn' := v.ne_zero_iff.mp (hn.symm ▸ (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0))
  have hz := hg'.div hu hv (by norm_num)
  rw [signed_norm ht' hj, mul_left_comm, mul_div_cancel_left₀ _ hn',
    show (-1 : ℂ) / 4 / 2 = -1 / 8 by norm_num] at hz
  have hk0 := h.log_inv hk' l.vel
  have hd := Scale.log_mul (inv_ne_zero hk') (inv_ne_zero hk') hk0 hk0
  rw [← sq] at hd
  have he := Scale.log_mul (pow_ne_zero 2 (inv_ne_zero hk')) (inv_ne_zero ht') hd
    (h.log_inv ht' l.log)
  rw [show (-1 : ℂ) + -1 + - -(b : ℂ) = -(2 - b) by ring] at he
  have hh : Chart v k⁻¹ (k * t) jumpW superW
      (jet h x p (p - algebraMap ℂ F j * Y) u) (amplitudes u 1 0 1 (-1 / 8) b (2 - b)) := by
    have e : k⁻¹ * (k * t)⁻¹ = k⁻¹ ^ 2 * t⁻¹ := by rw [mul_inv, sq, mul_assoc]
    apply chart u (inv_ne_zero hk') (mul_ne_zero hk' ht') (limit_zero.mp (limit_inv_pole hk)) ht <;>
      try simp only [zpow_zero, zpow_one, zpow_neg_one, mul_one, inv_mul_cancel_left₀ hk', e]
    · exact l.scale
    · exact l.log
    · exact he
    · exact limit_inv_mul v hk'
    · exact one_ne_zero
    · exact l.tilt
    · exact l.rate
    · rwa [mul_assoc]
  exact super_false hj hb ((hh.sign j).vanish super_c_bound (signed_zero sign_C hj hc))

theorem fast_at_infinity (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hq' : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y) (hi : u 2 * u 3 = 1)
    (hv : IsPlace v) (hk : 1 < v k) (hx : v x ≤ 1) (hl : 1 < v (p - x)) :
    v Y ≤ 1 ∧ ∃ s : ℂ, HasLimit v ((p - x) / k) s ∧ s ^ 2 = -1 / 4 := by
  apply bounded_speed_class m hq hg hq' hc hi hv hk hx hl
  by_contra! hL
  have hh := sq_zero (limit_zero.mp (limit_inv_pole hk))
  have hd := (ord_neg m.nk).mpr hk
  apply (m.speed_chart hv hd.ne hl (hx.trans_lt hl) (hh.trans hl)).no_high m hq hc hg hk
  · rw [lt_div_iff_of_neg hd, one_mul, ord_lt (pole_ne hl) m.nk]
    exact hL
  · rwa [← div_eq_mul_inv, map_div₀, div_lt_one₀ (zero_lt_one.trans hl)]

end QS.PressurePlace
