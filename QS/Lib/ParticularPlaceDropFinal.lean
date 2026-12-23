module

public import QS.Lib.ParticularPlaceDropProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ}

open Rows Face Cert

theorem no_drop (m : Motion h (r.n : ℂ) x p Y) (hi : u 2 = r.n)
    (hq : QIdentity h r x p Y) (hq' : eval (jet h x p Y u) rowQ = 0)
    (hc : CIdentity h u x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hx : v x < v (p - x)) (hl : v (k⁻¹ ^ 2) < v (p - x)) : False := by
  have hn := m.nk
  have h₀ : 1 < v (k⁻¹ ^ 2) := by
    rw [inv_pow, map_inv₀]
    exact (one_lt_inv₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero 2 hn)))).mpr (sq_zero hk)
  have hl' := h₀.trans hl
  have hp := (ord_pos hn).mpr hk
  have l := m.speed_chart hv hp.ne' hl' hx hl
  have hb : ord v (p - x) / ord v k < -2 := by
    rw [div_lt_iff₀ hp, neg_mul, two_mul, ← (ord_isOrder v).mul k k hn hn, ← sq]
    have h1 := (ord_lt (pole_ne hl') (pow_ne_zero 2 (inv_ne_zero hn))).mpr hl
    rw [inv_pow, (ord_isOrder v).inv (pow_ne_zero 2 hn)] at h1
    exact h1
  have hg := l.regular_norm m hq hk hb
  obtain ⟨j, hj, hy⟩ := h.signed_residue hv l.scale.small l.rate hg
  have mm : Motion h (u 2) x p Y := by rwa [hi]
  have hs := signed_unit hv hj l.rate hy
  have hu := hs.unit hv (by norm_num)
  have hh : v (p - algebraMap ℂ F j * Y) ≤ 1 := by
    rw [signed_norm l.scale.ne hj, map_mul, hu, one_mul] at hg
    have he := reg_mul l.scale.small.le hg
    rwa [mul_inv_cancel_left₀ l.scale.ne] at he
  obtain ⟨S, hS⟩ := h.residue hv (l.shift mm hk hj hh)
  have hd := l.at_reg mm hk hb hj hy hS hc hg
  rcases le_or_gt (v (p ^ 2 + Y ^ 2)) (v (k ^ 2)) with h1 | h1
  · exact l.at_end mm hk hb hj hy hS hq' hc h1
  exact l.at_mid mm hk hb hj hy hS hq' hd h1

end QS.PressurePlace
