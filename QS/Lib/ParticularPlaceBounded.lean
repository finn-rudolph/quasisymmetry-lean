module

public import QS.Lib.ParticularPlaceMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The bounded infinity branch. The full-speed conclusion on Y follows
directly from Riccati at a pole, without lifting through fractional
exponents. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {n J : ℂ} {h : Curve F k}
  {v : Valuation F ℤᵐ⁰}

theorem sign_ne (hJ : J ^ 2 = -1) : J ≠ 0 := by
  rintro rfl
  norm_num at hJ

theorem sign_of_sq {a : ℂ} (hn : n ≠ 0) (ha : a ^ 2 + n ^ 2 = 0) :
    ∃ J : ℂ, J ^ 2 = -1 ∧ a = J * n := by
  refine ⟨a / n, ?_, (div_mul_cancel₀ a hn).symm⟩
  rw [div_pow, eq_neg_of_add_eq_zero_left ha, neg_div, div_self (pow_ne_zero 2 hn)]

theorem IsPlace.two (hv : IsPlace v) : v 2 = 1 := by
  simpa only [map_ofNat] using hv.const_eq (a := 2) (by norm_num)

theorem IsPlace.two_n (hv : IsPlace v) (hn : n ≠ 0) :
    v (2 * algebraMap ℂ F n) = 1 := by rw [map_mul, hv.two, hv.const_eq hn, one_mul]

theorem pole_ne {u : F} (hu : 1 < v u) : u ≠ 0 := by rintro rfl; simp at hu

theorem ord_ne_of_pole {u : F} (hu : 1 < v u) : ord v u ≠ 0 :=
  ((ord_neg (pole_ne hu)).mpr hu).ne

namespace Motion

variable (m : Motion h n x p Y) (hv : IsPlace v) (hk : 1 < v k)

include m hv hk

theorem infinity_sign (hx : v x ≤ 1) (hl : v (p - x) ≤ 1) (hy : v Y ≤ 1) :
    ∃ J : ℂ, J ^ 2 = -1 ∧ HasLimit v x (J * n) := by
  have h1 := m.small_deriv hv hk hl hx
  have h2 := small_of_reg_div_pole (reg_pow (hv.const_le n) 2) (sq_pole (sq_pole hk))
  have h3 := small_of_reg_div_pole (reg_mul (hv.two_n m.nn).le hy) (sq_pole hk)
  have hz := v.map_sub_lt (v.map_add_lt h1 h2) h3
  rw [m.tilt, show ∀ a b c d : F, a + b * (1 - c⁻¹) + d + b / c - d = a + b from
    fun _ _ _ _ => by rw [div_eq_mul_inv]; ring] at hz
  obtain ⟨a, ha⟩ := h.residue hv hx
  have hsq := ((ha.pow hv 2).add ((limit_const v n).pow hv 2)).unique (limit_zero.mpr hz) hv
  obtain ⟨j, hj, rfl⟩ := sign_of_sq m.nn hsq
  exact ⟨j, hj, ha⟩

omit hv hk in
theorem correction_rate (hj : J ^ 2 = -1) :
    h.diff (k ^ 2 * (x - algebraMap ℂ F (J * n))) =
      (2 * (p - x) + (x + algebraMap ℂ F (J * n))) * (k ^ 2 * (x - algebraMap ℂ F (J * n))) +
      (2 * algebraMap ℂ F n * Y - (algebraMap ℂ F n) ^ 2 / k ^ 2) := by
  have hJ : (algebraMap ℂ F (J * n)) ^ 2 = -(algebraMap ℂ F n) ^ 2 := by
    rw [← map_pow, mul_pow, hj, neg_one_mul, map_neg, map_pow]
  have hn := m.nk
  rw [h.diff_mul, m.speed_sq, h.diff_sub, h.diff_const, sub_zero, m.tilt]
  field_simp
  linear_combination k ^ 4 * hJ

/-- At full speed the homogeneous coefficient of the equation for
w = K (x − J n) vanishes. A pole of w would survive differentiation
because L is a unit. The regular forcing cannot cancel it. -/
theorem infinity_full (hj : J ^ 2 = -1) (hx : HasLimit v x (J * n))
    (hl : HasLimit v (p - x) (-J * n)) (hy : v Y ≤ 1) :
    v (k ^ 2 * (x - algebraMap ℂ F (J * n))) ≤ 1 ∧ HasLimit v Y 0 := by
  let w := k ^ 2 * (x - algebraMap ℂ F (J * n))
  let b := 2 * (p - x) + (x + algebraMap ℂ F (J * n))
  have hb : v b < 1 := by
    have hf := ((limit_const v 2).mul hl hv).add (hx.add (limit_const v (J * n)))
    rw [map_ofNat, show 2 * (-J * n) + (J * n + J * n) = 0 by ring] at hf
    exact limit_zero.mp hf
  have htail := small_of_reg_div_pole (reg_pow (hv.const_le n) 2) (sq_pole hk)
  have hs := v.map_sub_le (reg_mul (hv.two_n m.nn).le hy) htail.le
  have hw : v w ≤ 1 := by
    by_contra! hw
    have he := h.log_eq hv m.nk (ord_ne_of_pole hk) (pole_ne hw) (ord_ne_of_pole hw)
    rw [m.log_k, hl.unit hv (mul_ne_zero (neg_ne_zero.mpr (sign_ne hj)) m.nn), one_mul] at he
    have hw' : v (b * w) < v w := by
      rw [map_mul]
      exact mul_lt_of_lt_one_left (zero_lt_one.trans hw) hb
    have hlt : v (h.diff w) < v w := by
      rw [show h.diff w = _ from m.correction_rate hj]
      exact v.map_add_lt hw' (hs.trans_lt hw)
    exact hlt.ne he
  refine ⟨hw, limit_zero.mpr ?_⟩
  have hder := m.small_deriv hv hk (hl.reg hv) hw
  have hbw : v (b * w) < 1 := by rw [mul_comm]; exact mul_small hw hb
  have ht := v.map_add_lt (v.map_sub_lt hder hbw) htail
  rw [show h.diff w = _ from m.correction_rate hj, show
    2 * (p - x) + (x + algebraMap ℂ F (J * n)) = b from rfl,
    show k ^ 2 * (x - algebraMap ℂ F (J * n)) = w from rfl, add_sub_cancel_left,
    sub_add_cancel, map_mul, hv.two_n m.nn, one_mul] at ht
  exact ht

end Motion

theorem infinity_types_of_bounded {r : PressureProfiles} (hk : 1 < v k)
    (hb : BoundedInfinity v r x (p - x) Y) :
    ∃ γ : ℂ, HasLimit v ((p ^ 2 + Y ^ 2) / k ^ 2) γ ∧
      InfinityTypes v (r.n : ℂ) k x (p - x) Y γ := by
  have hp := v.map_add_le hb.2.1 hb.1
  rw [sub_add_cancel] at hp
  exact ⟨0, limit_zero.mpr (small_of_reg_div_pole
    (v.map_add_le (reg_pow hp 2) (reg_pow hb.2.2.1 2)) (sq_pole hk)),
    .inl ⟨hb.1, hb.2.1, hb.2.2.1, rfl⟩⟩

end QS.PressurePlace
