module

public import QS.Lib.ParticularPlaceQuadraticLimit
public import QS.Lib.ParticularPlaceSuperApply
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

open Face Rows Cert

theorem HighSign.no_quad (l : HighSign h v x p Y (p - x)⁻¹ 2 J) (nk : k ≠ 0)
    (hn : u 2 * u 3 = 1) (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : NIdentity h u x p Y) (hk : 1 < v k) (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) : False := by
  have hv := l.scale.place
  have hd := (ord_neg nk).mpr hk
  have h1 := l.rel.symm
  rw [div_eq_iff hd.ne, two_mul, ← (ord_isOrder v).mul k k nk nk, ← sq] at h1
  have hx0 := pole_ne l.pole
  have nk' := pow_ne_zero 2 nk
  have hs : v (p - x) = v (k ^ 2) :=
    l.same.trans (le_antisymm ((ord_le nk' hx0).mp h1.ge) ((ord_le hx0 nk').mp h1.le))
  have hl : v (k⁻¹ ^ 2 * (p - x)) = 1 := by
    rw [inv_pow, map_mul, map_inv₀, hs, inv_mul_cancel₀ (v.ne_zero_iff.mpr nk')]
  obtain ⟨V, hV, nv⟩ := residue_unit h hv hl
  have ns := pole_ne (l.pole.trans_eq l.same.symm)
  have ht : v (k * (p - x)⁻¹) < 1 := by
    rw [← div_eq_mul_inv, map_div₀, hs, div_lt_one₀ (zero_lt_one.trans (sq_pole hk)),
      sq, map_mul]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans hk) hk
  obtain ⟨Z, c⟩ := l.chart_super nk hk ht hg u
  have hq' := c.vanish super_q (signed_zero sign_Q l.hj hq)
  have hc' := c.vanish super_c_bound (signed_zero sign_C l.hj hc)
  rw [super_q_face] at hq'
  rw [super_c_face] at hc'
  norm_num only [show ((2 : ℚ) : ℂ) = 2 by norm_num, show (2 : ℂ) + 1 = 3 by norm_num, sub_self] at hq' hc'
  apply Face.no_quad l.hj hn nv hq' hc'
  have hv' : HasLimit v (k⁻¹ ^ 2 * (h.diff k / k)) V := by
    have he := l.vel.mul hV hv
    rw [one_mul, show (p - x)⁻¹ * (h.diff k / k) * (k⁻¹ ^ 2 * (p - x)) =
      k⁻¹ ^ 2 * (h.diff k / k) by field_simp] at he
    exact he
  have l' := h.scale hv (pow_ne_zero 2 (inv_ne_zero nk))
    (sq_zero (limit_zero.mp (limit_inv_pole hk))) nk hd.ne (hv'.reg hv)
  have hi := h.log_inv nk hv'
  have ht' := Scale.log_mul (inv_ne_zero nk) (inv_ne_zero nk) hi hi
  rw [← sq, show -V + -V = -(2 * V) by ring] at ht'
  have hx := l.tilt.mul hV hv
  have hp := l.rate.mul hV hv
  have hy := l.spin.mul hV hv
  have he (f : F) : (p - x)⁻¹ * f * (k⁻¹ ^ 2 * (p - x)) = k⁻¹ ^ 2 * f := by field_simp
  rw [he, show ((2 : ℚ) : ℂ) = 2 by norm_num] at hx
  rw [he, show ((2 : ℚ) : ℂ) = 2 by norm_num, show (2 : ℂ) + 1 = 3 by norm_num] at hp
  rw [he] at hy
  apply hm.quad l' hk ht' hx hp hy l.hj
  have hy' := c.limits 12
  change HasLimit v (k⁻¹ ^ (1 : ℤ) * ((k * (p - x)⁻¹) ^ (-1 : ℤ) *
    (p - algebraMap ℂ F J * Y))) Z at hy'
  rw [zpow_one, zpow_neg_one, mul_inv, inv_inv, ← mul_assoc, ← mul_assoc, ← sq] at hy'
  have hz := hy'.div hV hv nv
  rwa [mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero nk)) ns)] at hz

theorem High.linear_bound (l : High h v x p (p - x)⁻¹ a)
    (m : Motion h (r.n : ℂ) x p Y) (hq : QIdentity h r x p Y)
    (hq' : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : u 2 * u 3 = 1)
    (hN : NIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0) (hk : 1 < v k) : a ≤ 1 := by
  rcases l.allowed m hq hq' hc hm hn hg hk with hh | rfl
  · exact hh
  have hd := (ord_neg m.nk).mpr hk
  have hh : 1 < ord v x / ord v k := by rw [← l.rel]; norm_num
  rw [lt_div_iff_of_neg hd, one_mul, ord_lt (pole_ne l.pole) m.nk] at hh
  obtain ⟨j, hj, hy⟩ := l.cancel m hq hc hg hd.ne hh (by norm_num)
  have L : HighSign h v x p Y (p - x)⁻¹ 2 j := ⟨l, hj, by norm_num, hy⟩
  exact (L.no_quad m.nk hn hq' hc hN hk (l.pole_norm m hq hc hg hk)).elim

end QS.PressurePlace
