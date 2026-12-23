module

public import QS.Lib.ParticularPlaceShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Assembly at zeros from the two initial factors and the three specialized tests. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

theorem norm_factor (hj : J ^ 2 = -1) (p Y : F) :
    p ^ 2 + Y ^ 2 = (p + algebraMap ℂ F J * Y) * (p - algebraMap ℂ F J * Y) := by
  rw [← sq_sub_sq, mul_pow, ← map_pow, hj, map_neg, map_one, neg_one_mul, sub_neg_eq_add]

theorem signed_small {b : ℂ} (hv : IsPlace v) (hj : J ^ 2 = -1) (hb : b ≠ 0)
    (hp : HasLimit v (k ^ 2 * p) (J * b)) (hy : HasLimit v (k ^ 2 * Y) b)
    (hg : v (p ^ 2 + Y ^ 2) ≤ 1) :
    v (p - algebraMap ℂ F J * Y) ≤ v (k ^ 2) := by
  have h0 : J * b + J * b ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (sign_ne hj) hb)
  have he := (hp.add ((limit_const v J).mul hy hv)).unit hv h0
  rw [mul_left_comm (algebraMap ℂ F J), ← mul_add] at he
  have h1 : v (k ^ 2 * (p ^ 2 + Y ^ 2)) ≤ v (k ^ 2) := by
    rw [map_mul]; exact mul_le_of_le_one_right zero_le hg
  rwa [norm_factor hj, ← mul_assoc, map_mul, he, one_mul] at h1

theorem Motion.zero_small (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hp : v p ≤ 1) (hy : v Y ≤ 1) (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) :
    ZeroBounds v n (k ^ 2) x p Y := by
  have h0 := sq_zero hk
  have hp' : HasLimit v (k ^ 2 * p) 0 := limit_zero.mpr (by rw [mul_comm]; exact mul_small hp h0)
  have hy' : HasLimit v (k ^ 2 * Y) 0 := limit_zero.mpr (by rw [mul_comm]; exact mul_small hy h0)
  obtain ⟨a, hx⟩ := h.residue hv (m.zero_bound hv hk (hp'.reg hv) (hy'.reg hv))
  obtain ⟨j, hj, rfl⟩ := sign_of_sq m.nn (a := a) (by
    linear_combination -m.zero_leading hv hk hx hp' hy')
  have hl := (hp'.sub hx).unit hv (sub_ne_zero.mpr
    (Ne.symm (mul_ne_zero (sign_ne hj) m.nn)))
  rw [← mul_sub] at hl
  obtain ⟨hs, hq⟩ := m.shift_reg hv hk hj hx hl
    (v.map_sub_le hp (reg_mul (hv.const_le _) hy))
  exact ⟨j, 0, hj, hx, hs, hq, hg.trans h0.le, by rwa [zero_mul], fun _ => ⟨hp, hy, hg⟩,
    fun hn => (hn rfl).elim⟩

theorem Motion.zero_large {b : ℂ} (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hj : J ^ 2 = -1) (hb : b ≠ 0)
    (hx : HasLimit v (k ^ 2 * x) (J * n)) (hp : HasLimit v (k ^ 2 * p) (J * (b * n)))
    (hy : HasLimit v (k ^ 2 * Y) (b * n)) (hg : v (p ^ 2 + Y ^ 2) ≤ 1)
    (hslow : b = 1 → v (x - algebraMap ℂ F (J * n) / k ^ 2) ≤ 1) :
    ZeroBounds v n (k ^ 2) x p Y := by
  have hq := signed_small hv hj (mul_ne_zero hb m.nn) hp hy hg
  have hq' := hq.trans_lt (sq_zero hk)
  refine ⟨J, b, hj, hx, ?_, hq', hg, hy, fun hz => (hb hz).elim, fun _ => hq⟩
  by_cases h1 : b = 1
  · exact hslow h1
  have hne : J * (b * n) - J * n ≠ 0 := by
    rw [← mul_sub, ← sub_one_mul]
    exact mul_ne_zero (sign_ne hj) (mul_ne_zero (sub_ne_zero.mpr h1) m.nn)
  have hl := (hp.sub hx).unit hv hne
  rw [← mul_sub] at hl
  exact (m.shift_reg hv hk hj hx hl hq'.le).1

end QS.PressurePlace
