module

public import QS.Lib.ParticularPlaceLargeNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {a : ℚ}

open Rows

/-- No splitting into linear and superlinear exponents is necessary for the reciprocal scale 1/K. -/
theorem High.relation (l : High h v x p (p - x)⁻¹ a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hk : 1 < v k) (ha : 0 < a) :
    ∃ g : ℂ, HasLimit v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) g ∧
      (a : ℂ) * dCoef r = 4 * (a + 4 : ℂ) * g + 4 * (a + 1 : ℂ) := by
  have hv := l.scale.place
  have hh : v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans (sq_pole hk))]
    exact l.pole_norm m hq hc hg hk
  obtain ⟨g, hG⟩ := h.residue hv hh
  obtain ⟨_, hu⟩ := l.scale.det_limit hg hh
  have hw := sq_zero (limit_zero.mp (limit_inv_pole hk))
  have hd := h.log_inv m.nk l.vel
  have he := Scale.log_mul (inv_ne_zero m.nk) (inv_ne_zero m.nk) hd hd
  rw [← sq] at he
  have hy := l.spin_bound m hq hc hg (ord_ne_of_pole hk)
  have h0 : v ((p - x)⁻¹ * k⁻¹ ^ 2 * Y) < 1 := by
    rcases le_max_iff.mp hy with h1 | h1
    · have hY : v (k⁻¹ * Y) ≤ 1 := by
        rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans hk)]; exact h1
      rw [sq, ← mul_assoc, mul_assoc, mul_comm]
      apply mul_small hY
      rw [mul_comm]
      exact mul_small ((limit_inv_pole hk).reg hv) l.scale.small
    rw [mul_right_comm]
    apply mul_small _ hw
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans (l.pole.trans_eq l.same.symm)),
      l.same]; exact h1
  have hr : HasLimit v (k ^ 2 * k⁻¹ ^ 2) 1 := by rw [inv_pow]; exact limit_mul_inv v (pow_ne_zero 2 m.nk)
  have hf := hq.balance l.scale (pow_ne_zero 2 (inv_ne_zero m.nk)) l.log he (limit_zero.mpr hw)
    l.tilt l.rate l.height (l.spin m) (limit_zero.mpr h0) hr hG hu
  unfold weighted at hf
  refine ⟨g, hG, ?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0)
  linear_combination hf

theorem High.linear {g : ℂ} (l : High h v x p (p - x)⁻¹ a)
    (hk : 1 < v k) (hY : v Y ≤ 1) (ha : a = 1)
    (hg : HasLimit v (k⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) g) :
    ∃ A : ℂ, A ^ 2 = g / 4 ∧ HasLimit v (x / k) A ∧ HasLimit v ((p - x) / k) A := by
  have hv := l.scale.place
  have hh := l.rel.symm.trans ha
  have hr := (div_eq_one_iff_eq (ord_ne_of_pole hk)).mp hh
  have hl : v ((p - x) / k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_one.trans hk), l.same]
    exact (ord_le (pole_ne hk) (pole_ne l.pole)).mp hr.ge
  obtain ⟨A, hA⟩ := h.residue hv hl
  have hn := pole_ne (l.pole.trans_eq l.same.symm)
  have h1 := l.tilt.mul hA hv
  rw [ha, Rat.cast_one, one_mul, show (p - x)⁻¹ * x * ((p - x) / k) = x / k by field_simp] at h1
  have hp := hA.add h1
  rw [← add_div, sub_add_cancel, div_eq_inv_mul] at hp
  have hy := limit_zero.mpr (small_of_reg_div_pole hY hk)
  rw [div_eq_inv_mul] at hy
  have he := (hp.pow hv 2).add (hy.pow hv 2)
  rw [mul_pow, mul_pow, ← mul_add] at he
  exact ⟨A, by linear_combination (he.unique hg hv) / 4, h1, hA⟩

end QS.PressurePlace
