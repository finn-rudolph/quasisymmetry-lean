module

public import QS.Lib.ParticularPlaceHighDet
public import QS.Lib.ParticularPlaceHighReduce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {a : ℚ} {u : ℕ → ℂ} {t : F}

open Face Rows Cert

namespace HighSign

variable (l : HighSign h v x p Y t a J) (nk : k ≠ 0)

include l nk

theorem last (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) :
    HasLimit v (t * (h.diff (k⁻¹ ^ 2 * t⁻¹) / (k⁻¹ ^ 2 * t⁻¹))) (-(2 - (a : ℂ))) ∧
    ∃ Z, HasLimit v (k⁻¹ ^ 2 * t⁻¹ * (p - algebraMap ℂ F J * Y)) Z := by
  have hw : v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr
      (v.ne_zero_iff.mpr (pow_ne_zero 2 nk)))]
    exact hg
  obtain ⟨g, hG⟩ := h.residue l.scale.place hw
  refine ⟨?_, _, l.signed_value hG⟩
  have hd := h.log_inv nk l.vel
  have hd2 := Scale.log_mul (inv_ne_zero nk) (inv_ne_zero nk) hd hd
  rw [← sq] at hd2
  have hd3 := Scale.log_mul (pow_ne_zero 2 (inv_ne_zero nk)) (inv_ne_zero l.scale.ne) hd2
    (h.log_inv l.scale.ne l.log)
  rwa [show (-1 : ℂ) + -1 + - -(a : ℂ) = -(2 - a) by ring] at hd3

variable (hn : u 2 * u 3 = 1) (hq : eval (jet h x p Y u) rowQ = 0)
  (hc : CIdentity h u x p Y) (hm : eval (jet h x p Y u) rowM = 0)

include hn hq hc hm

theorem no_left (hk : v k < 1) (ha : a < -2) (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2))
    (hb : u 26 = 0) (hi : u 35 = 0) : False := by
  obtain ⟨hd, Z, hz⟩ := l.last nk hg
  have he := l.zero_chart u hk nk (g := 1) one_ne_zero (y := -4)
    (by rw [zpow_neg]; simp; field_simp) hd hz
  rw [shift_one] at he
  let z := putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u)
  have hb' : z 26 = 0 := by simp [z, putSign, jet, hb]
  have hi' : z 35 = 0 := by simp [z, putSign, jet, hi]
  apply high_impossible (Z := Z) (.inl ha) l.hj hn
  · rw [← high_eqQ]
    apply he.vanish high_ql
    rw [eval_cut hb' hi']; exact signed_zero sign_Q l.hj hq
  · rw [← high_eqC]
    apply he.vanish high_cl
    rw [eval_cut hb' hi']; exact signed_zero sign_C l.hj hc
  · rw [← high_eqM]
    apply he.vanish high_ml
    rw [eval_cut hb' hi']; exact signed_zero sign_M l.hj hm

theorem no_right (hk : 1 < v k) (ha : 2 < a) (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2))
    (ht : v (k ^ 2 * t) < 1) : False := by
  obtain ⟨hd, Z, hz⟩ := l.last nk hg
  have he : Chart v k⁻¹ (k ^ 2 * t) highR highD
      (jet h x p (p - algebraMap ℂ F J * Y) u)
      (amplitudes u 1 a ((a : ℂ) + 1) Z a (2 - (a : ℂ))) := by
    rw [← shift_one (wt 0 0 0 0 0) (jet h x p (p - algebraMap ℂ F J * Y) u)]
    have h2 : k⁻¹ ^ (2 : ℤ) * (k ^ 2 * t) ^ (1 : ℤ) * (1 : F) ^ (0 : ℤ) = t := by
      simp; field_simp
    refine chart3 u (inv_ne_zero nk) (mul_ne_zero (pow_ne_zero 2 nk) l.scale.ne)
      one_ne_zero (limit_zero.mp (limit_inv_pole hk)) ht h2 h2 ?_ l.scale l.log l.log hd
      ?_ one_ne_zero ?_ l.rate hz
    · simp [inv_pow, mul_comm]
    · simpa using limit_inv_mul v nk
    · rw [h2]; exact l.tilt
  exact high_impossible (.inr (lt_trans (by norm_num) ha)) l.hj hn ((he.sign J).vanish high_qr (signed_zero sign_Q l.hj hq))
    ((he.sign J).vanish high_cr (signed_zero sign_C l.hj hc))
    ((he.sign J).vanish high_mr (signed_zero sign_M l.hj hm))

end HighSign

end QS.PressurePlace
