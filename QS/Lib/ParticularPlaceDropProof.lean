module

public import QS.Lib.ParticularPlaceDropChart
public import QS.Lib.ParticularPlaceDropValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {t : F} {b : ℚ} {u : ℕ → ℂ} {S : ℂ}

open Face Rows Cert

namespace Speed

variable (l : Speed h v x p t b) (m : Motion h (u 2) x p Y)
    (hk : v k < 1) (hb : b < -2)
    (hj : J ^ 2 = -1) (hy : HasLimit v (t * Y) (-J))
    (hx : HasLimit v (x - algebraMap ℂ F (J * u 2) / k ^ 2) S)

include l m hk hb hj hy hx

theorem at_reg (hc : CIdentity h u x p Y) (hg : v (p ^ 2 + Y ^ 2) ≤ 1) :
    v (p ^ 2 + Y ^ 2) < 1 := by
  obtain ⟨g, hG⟩ := h.residue l.scale.place hg
  have hz := l.scale.signed_value hj l.rate hy (w := 1) (g := g) (by rwa [one_mul])
  rw [one_mul] at hz
  have he := l.drop_chart m hk (g := 1) one_ne_zero hx (y := -2) (w := t⁻¹) (c := -b)
    (by rw [zpow_neg]; simp; field_simp [m.nk])
    (h.log_inv l.scale.ne l.log) hz
  rw [shift_one] at he
  have h0 := drop_zero hj hb (he.vanish drop_c (move_zero sign_C mv_c hj hc))
  have hg0 : g = 0 := by linear_combination 2 * h0
  rw [hg0] at hG
  exact limit_zero.mp hG

theorem at_mid (hq : eval (jet h x p Y u) rowQ = 0)
    (h₀ : v (p ^ 2 + Y ^ 2) < 1) (hg : v (k ^ 2) < v (p ^ 2 + Y ^ 2)) : False := by
  let G := p ^ 2 + Y ^ 2
  have hn : G ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt hg))
  let d := ord v G / ord v k
  have hp := (ord_pos m.nk).mpr hk
  have h1 : 0 < d := div_pos ((ord_pos hn).mpr h₀) hp
  have h2 : d < 2 := by
    unfold d
    rw [div_lt_iff₀ hp, two_mul, ← (ord_isOrder v).mul k k m.nk m.nk, ← sq,
      ord_lt hn (pow_ne_zero 2 m.nk)]
    exact hg
  have hz := l.scale.signed_value hj l.rate hy (limit_inv_mul v hn)
  have hd := l.scale.log m.nk hp.ne' l.vel hn
  rw [one_mul] at hd
  have hw := Scale.log_mul (inv_ne_zero hn) (inv_ne_zero l.scale.ne) (h.log_inv hn hd)
    (h.log_inv l.scale.ne l.log)
  rw [show -((ord v G : ℂ) / ord v k) + - -(b : ℂ) = -((d : ℂ) - b) by
    unfold d; rw [Rat.cast_div]; ring] at hw
  have he := l.drop_chart m hk hn hx (y := -2)
    (by rw [zpow_neg]; simp; field_simp [m.nk]) hw hz
  have hs : v (k ^ (2 : ℤ) / G) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt hg)]
    simpa using hg
  exact drop_middle hb h1 h2 ((he.swap_shift hn h₀).three hs (div_ne_zero l.scale.ne
    (pow_ne_zero 2 m.nk)) he.ss drop_edge drop_q (move_zero sign_Q mv_q hj hq))

theorem at_end (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) : False := by
  have hw : v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr
      (v.ne_zero_iff.mpr (pow_ne_zero 2 m.nk)))]
    exact hg
  obtain ⟨g, hG⟩ := h.residue l.scale.place hw
  have hz := l.scale.signed_value hj l.rate hy hG
  have hd := h.log_inv m.nk l.vel
  have hd2 := Scale.log_mul (inv_ne_zero m.nk) (inv_ne_zero m.nk) hd hd
  rw [← sq] at hd2
  have hd3 := Scale.log_mul (pow_ne_zero 2 (inv_ne_zero m.nk)) (inv_ne_zero l.scale.ne) hd2
    (h.log_inv l.scale.ne l.log)
  rw [show (-1 : ℂ) + -1 + - -(b : ℂ) = -(2 - b) by ring] at hd3
  have he := l.drop_chart m hk (g := 1) one_ne_zero hx (y := -4)
    (by rw [zpow_neg]; simp; field_simp [m.nk]) hd3 hz
  rw [shift_one] at he
  exact drop_end hj hb (he.vanish drop_q_end (move_zero sign_Q mv_q hj hq))
    (he.vanish drop_c_end (move_zero sign_C mv_c hj hc))

end Speed

end QS.PressurePlace
