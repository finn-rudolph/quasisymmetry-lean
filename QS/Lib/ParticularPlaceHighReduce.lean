module

public import QS.Lib.ParticularPlaceHighFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {a : ℚ} {t : F} {u : ℕ → ℂ}

open Face Rows Cert

namespace HighSign

variable (l : HighSign h v x p Y t a J) (nk : k ≠ 0) (hk : v k < 1) (ha : a < -2)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)

include l nk hk ha hq hc

theorem kill (hn : u 2 * u 3 = 1) (hg : v (p ^ 2 + Y ^ 2) ≤ 1) :
    v (p ^ 2 + Y ^ 2) < 1 ∧ u 35 ^ 2 - 3 * J * u 26 = 0 := by
  obtain ⟨g, hG⟩ := h.residue l.scale.place hg
  have hz := l.signed_value (w := 1) (Z := g) (by rwa [one_mul])
  rw [one_mul] at hz
  have he := l.zero_chart u hk nk (g := 1) one_ne_zero (y := -2) (w := t⁻¹) (B := -a)
    (by rw [zpow_neg]; simp; field_simp)
    (h.log_inv l.scale.ne l.log) hz
  rw [shift_one] at he
  obtain ⟨h0, hi⟩ := high_profile ha l.hj hn (he.vanish high_q0_good (signed_zero sign_Q l.hj hq))
    (he.vanish high_c0_good (signed_zero sign_C l.hj hc))
  have hg0 := (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero two_ne_zero l.unit)
  rw [hg0] at hG
  exact ⟨limit_zero.mp hG, hi⟩

theorem reduced (hb : u 26 = 0) (hi : u 35 = 0)
    (h₀ : v (p ^ 2 + Y ^ 2) < 1) : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2) := by
  by_contra! hg
  let G := p ^ 2 + Y ^ 2
  have hn : G ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt hg))
  let d := ord v G / ord v k
  have hp := (ord_pos nk).mpr hk
  have h1 : 0 < d := div_pos ((ord_pos hn).mpr h₀) hp
  have hz := l.signed_value (limit_inv_mul v hn)
  have hd := l.scale.log nk hp.ne' l.vel hn
  rw [one_mul, ← Rat.cast_div] at hd
  have hw := l.signed_log (d := d) (inv_ne_zero hn) (h.log_inv hn hd)
  have he := l.zero_chart u hk nk hn (y := -2)
    (by rw [zpow_neg]; simp; field_simp) hw hz
  have hs : v (k ^ (2 : ℤ) / G) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt hg)]
    simpa using hg
  have he' := he.swap_shift hn h₀
  let z := putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u)
  have hb' : z 26 = 0 := by simp [z, putSign, jet, hb]
  have hi' : z 35 = 0 := by simp [z, putSign, jet, hi]
  have nn := div_ne_zero l.scale.ne (pow_ne_zero 2 nk)
  apply high_mid ha h1 l.hj (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero l.unit))
  · apply he'.three hs nn he.ss high_q_mid high_q_midl
    rw [eval_cut hb' hi']; exact signed_zero sign_Q l.hj hq
  · apply he'.three hs nn he.ss high_c_mid high_c_midl
    rw [eval_cut hb' hi']; exact signed_zero sign_C l.hj hc

end HighSign

end QS.PressurePlace
