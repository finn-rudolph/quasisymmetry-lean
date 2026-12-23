module

public import QS.Lib.ParticularPlaceLargeSpin
public import QS.Lib.ParticularPlaceLargeSpinC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {a : ℚ}

open Face Rows Cert

/-- The exceptional exponent of spin at infinity is excluded by C.
At zero just the Q test suffices. -/
theorem High.spin_bound (l : High h v x p (p - x)⁻¹ a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hk : ord v k ≠ 0) : v Y ≤ max (v k) (v x) := by
  by_contra! hy
  have hx : v x < v Y := (le_max_right _ _).trans_lt hy
  obtain ⟨hk', hY⟩ := l.spin_test m hq hg hk hx ((le_max_left _ _).trans_lt hy)
  have ha : 0 < a := by
    rw [l.rel]
    exact div_pos_of_neg_of_neg ((ord_neg (pole_ne l.pole)).mpr l.pole) ((ord_neg m.nk).mpr hk')
  have nv := pole_ne (l.pole.trans hx)
  have ns := pole_ne (l.pole.trans_eq l.same.symm)
  have hn := mul_ne_zero m.nk ns
  have he : ord v Y = ord v (k * (p - x)) := by
    rw [hY, (ord_isOrder v).mul k _ m.nk ns, add_comm]
    unfold ord; rw [l.same]
  have hz : v (k⁻¹ * (p - x)⁻¹ * Y) = 1 := by
    have hs : v Y = v (k * (p - x)) :=
      le_antisymm ((ord_le hn nv).mp he.ge) ((ord_le nv hn).mp he.le)
    rw [← mul_inv, map_mul, map_inv₀, hs, inv_mul_cancel₀ (v.ne_zero_iff.mpr hn)]
  obtain ⟨Z, hZ⟩ := h.residue l.scale.place hz.le
  have hd := Scale.log_mul (inv_ne_zero m.nk) l.scale.ne (h.log_inv m.nk l.vel) l.log
  rw [show -1 + -(a : ℂ) = -(a + 1 : ℂ) by ring] at hd
  have ht := chart (h := h) (x := x) (p := p) (T := Y) u (κ := 1) (K := 0) (d := 0) (D := 1) (y := 1) (Y := 1)
    (a := a) (b := (a : ℂ) + 1) (k₀ := 1) (X := a) (P := (a : ℂ) + 1) (A := Z)
    (inv_ne_zero m.nk) l.scale.ne (limit_zero.mp (limit_inv_pole hk')) l.scale.small
    (by simpa using l.scale) (by simpa using l.log) (by simpa using hd)
    (by simpa using limit_inv_mul v m.nk) one_ne_zero (by simpa using l.tilt)
    (by simpa using l.rate) (by simpa using hZ)
  have h0 := cross_c_zero ha (ht.vanish cross_c hc)
  rw [h0] at hZ
  exact (limit_zero.mp hZ).ne hz

theorem High.cancel (l : High h v x p (p - x)⁻¹ a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hk : ord v k ≠ 0) (hk' : v k < v x) (ha : (a : ℂ) + 1 ≠ 0) :
    ∃ J : ℂ, J ^ 2 = -1 ∧ HasLimit v ((p - x)⁻¹ * Y) (-J * ((a : ℂ) + 1)) := by
  have hv := l.scale.place
  have hb := l.spin_bound m hq hc hg hk
  rw [max_eq_right hk'.le] at hb
  have hn := zero_lt_one.trans (l.pole.trans_eq l.same.symm)
  have hy : v ((p - x)⁻¹ * Y) ≤ 1 := by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ hn, l.same]; exact hb
  have hr : HasLimit v (k ^ 2 * ((p - x)⁻¹) ^ 2) 0 := by
    rw [← mul_pow]
    apply limit_zero.mpr
    exact sq_zero (by rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ hn, l.same]; exact hk')
  obtain ⟨Z, hZ⟩ := h.residue hv hy
  have he := hq.diagonal l.scale l.log l.tilt l.rate hZ l.height hr
  have ha' : (a : ℂ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 by rw [l.rel]; exact div_ne_zero (ord_ne_of_pole l.pole) hk)
  have hh : ((a : ℂ) + 1) ^ 2 + Z ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (-20 : ℂ) ≠ 0 by norm_num) ha')
    linear_combination he
  refine ⟨-Z / ((a : ℂ) + 1), ?_, ?_⟩
  · field_simp
    linear_combination hh
  · rwa [neg_mul, div_mul_cancel₀ _ ha, neg_neg]

end QS.PressurePlace
