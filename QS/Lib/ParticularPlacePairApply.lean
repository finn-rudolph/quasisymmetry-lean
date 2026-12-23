module

public import QS.Lib.ParticularPlacePairValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {R q : F} {u : ℕ → ℂ}

open Rows Face Cert

theorem pair_exclusion (m : Motion h (u 2) x p Y) (hn : u 2 * u 3 = 1)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1)
    (hx : HasLimit v (k ^ 2 * x) (J * u 2)) (hp : v (k ^ 2 * p) < 1)
    (h1 : R + q = p) (h2 : q + q = p - algebraMap ℂ F J * Y)
    (hR : v (k ^ 2 * R) < 1) (hQ : v (k ^ 2 * q) < 1)
    (hR' : v (k ^ 2) < v R) (hQ' : v (k ^ 2) < v q) : v (R * q) ≤ v (k ^ 2) := by
  by_contra! hg
  have nr := v.ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt hR'))
  have nq := v.ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt hQ'))
  have nk := pow_ne_zero 2 m.nk
  have hk' := (ord_pos m.nk).mpr hk
  let a := ord v R / ord v k
  let b := ord v q / ord v k
  have ha : -2 < a := by
    have he := (ord_pos (mul_ne_zero nk nr)).mpr hR
    rw [(ord_isOrder v).mul _ _ nk nr, sq, (ord_isOrder v).mul k k m.nk m.nk] at he
    unfold a
    rw [lt_div_iff₀ hk']
    linarith only [he]
  have hd : a + b < 2 := by
    unfold a b
    rw [← add_div, div_lt_iff₀ hk', two_mul, ← (ord_isOrder v).mul k k m.nk m.nk,
      ← sq, ← (ord_isOrder v).mul R q nr nq, ord_lt (mul_ne_zero nr nq) nk]
    exact hg
  have hl := (limit_zero.mpr hp).sub hx
  rw [← mul_sub, ← m.log_k, zero_sub] at hl
  have l := h.scale hv nk (sq_zero hk) m.nk hk'.ne' (hl.reg hv)
  have ht := Scale.log_mul m.nk m.nk hl hl
  rw [← sq, show -(J * u 2) + -(J * u 2) = -(2 * (J * u 2)) by ring] at ht
  have hr := l.log m.nk hk'.ne' hl nr
  have hs := l.log m.nk hk'.ne' hl nq
  rw [← Rat.cast_div, neg_mul] at hr hs
  have L := (pair_chart u l m.nk hx ht nr nq hR hQ hr hs).shift_sign J
  have hr' : v ((k ^ 2 * R)⁻¹ * k ^ 4) < 1 := by
    rw [show (k ^ 2 * R)⁻¹ * k ^ 4 = k ^ 2 / R by field_simp [m.nk], map_div₀,
      div_lt_one₀ (zero_le.trans_lt hR')]
    exact hR'
  have hs' : v ((k ^ 2 * q)⁻¹ * k ^ 4) < 1 := by
    rw [show (k ^ 2 * q)⁻¹ * k ^ 4 = k ^ 2 / q by field_simp [m.nk], map_div₀,
      div_lt_one₀ (zero_le.trans_lt hQ')]
    exact hQ'
  have hg' : v ((k ^ 2 * R)⁻¹ * ((k ^ 2 * q)⁻¹ * k ^ 6)) < 1 := by
    rw [show (k ^ 2 * R)⁻¹ * ((k ^ 2 * q)⁻¹ * k ^ 6) = k ^ 2 / (R * q) by field_simp [m.nk], map_div₀,
      div_lt_one₀ (zero_le.trans_lt hg)]
    exact hg
  exact both_impossible hj hn ha hd
    (L.pair m.nk hk hr' hs' hg' both_q_bound (both_zero sign_Q both_q hj h1 h2 hq))
    (L.pair m.nk hk hr' hs' hg' both_c_bound (both_zero sign_C both_c hj h1 h2 hc))

end QS.PressurePlace
