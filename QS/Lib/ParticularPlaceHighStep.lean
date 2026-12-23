module

public import QS.Lib.ParticularPlaceHighFinal
public import QS.Lib.ParticularPlaceHighPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {a : ℚ} {r : PressureProfiles} {u : ℕ → ℂ}

open Face Rows Cert

theorem High.quadratic (l : High h v x p (p - x)⁻¹ a)
    (m : Motion h (r.n : ℂ) x p Y) (hq : QIdentity h r x p Y)
    (hq' : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : u 2 * u 3 = 1)
    (hg : p ^ 2 + Y ^ 2 ≠ 0) (hk : 1 < v k) : a ≤ 2 := by
  by_contra! ha
  have hd := (ord_neg m.nk).mpr hk
  have h1 := ha
  rw [l.rel, lt_div_iff_of_neg hd, two_mul, ← (ord_isOrder v).mul k k m.nk m.nk, ← sq,
    ord_lt (pole_ne l.pole) (pow_ne_zero 2 m.nk)] at h1
  have h2 : v k < v x := lt_trans (by
    rw [sq, map_mul]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans hk) hk) h1
  have h3 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  obtain ⟨j, hj, hy⟩ := l.cancel m hq hc hg hd.ne h2 h3
  have L : HighSign h v x p Y (p - x)⁻¹ a j := ⟨l, hj, h3, hy⟩
  apply L.no_right m.nk hn hq' hc hm hk ha (l.pole_norm m hq hc hg hk)
  rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ (zero_lt_one.trans (l.pole.trans_eq l.same.symm)),
    l.same]
  exact h1

end QS.PressurePlace
