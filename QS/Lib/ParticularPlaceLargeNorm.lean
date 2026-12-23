module

public import QS.Lib.ParticularPlaceLargeBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {a : ℚ} {t : F}

open Face Rows Cert

theorem High.norm_equation (l : High h v x p t a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hk : ord v k ≠ 0)
    (hg : 1 < v (p ^ 2 + Y ^ 2)) (hg' : v (k ^ 2) < v (p ^ 2 + Y ^ 2)) :
    ord v (p ^ 2 + Y ^ 2) = 2 * ord v x + 2 * ord v k := by
  have hv := l.scale.place
  have hm := limit_inv_pole hg
  have hw := limit_inv_mul v (pole_ne hg)
  have ha := spin_over_norm l.scale.small (l.rate.reg hv) hg
  have hd := l.scale.log m.nk hk l.vel (pole_ne hg)
  rw [one_mul] at hd
  have hr : HasLimit v (k ^ 2 * (p ^ 2 + Y ^ 2)⁻¹) 0 := limit_zero.mpr (by
    rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ (zero_lt_one.trans hg)]; exact hg')
  obtain ⟨_, hu⟩ := l.scale.det_limit (pole_ne hg) (hw.reg hv)
  have he := hq.balance l.scale (inv_ne_zero (pole_ne hg)) l.log (h.log_inv (pole_ne hg) hd)
    hm l.tilt l.rate l.height (l.spin m) ha hr hw hu
  unfold weighted at he
  let g := ord v (p ^ 2 + Y ^ 2) / ord v k
  have hf : (2 * (g : ℂ) + a) * (g - 2 * (a : ℂ) - 2) = 0 := by
    unfold g
    rw [Rat.cast_div]
    linear_combination he / 2
  have hf' : (2 * g + a) * (g - 2 * a - 2) = 0 := by exact_mod_cast hf
  unfold g at hf'
  rw [l.rel] at hf'
  rcases mul_eq_zero.mp hf' with h1 | h1
  · field_simp at h1
    linarith only [h1, (ord_neg (pole_ne hg)).mpr hg, (ord_neg (pole_ne l.pole)).mpr l.pole]
  field_simp at h1
  linarith only [h1]

theorem High.pole_norm (l : High h v x p (p - x)⁻¹ a) (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hk : 1 < v k) : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2) := by
  by_contra! h₀
  have he := l.norm_equation m hq (ord_ne_of_pole hk) ((sq_pole hk).trans h₀) h₀
  have h1 := (ord_neg m.nk).mpr hk
  have hb := l.spin_bound m hq hc hg h1.ne
  have hp : v p ≤ v x := by
    have hl := v.map_add_le l.same.le (le_refl (v x))
    rwa [sub_add_cancel] at hl
  have h3 : v (x ^ 2) < v (p ^ 2 + Y ^ 2) := by
    rw [← ord_lt hg (pow_ne_zero 2 (pole_ne l.pole)), sq x,
      (ord_isOrder v).mul x x (pole_ne l.pole) (pole_ne l.pole)]
    linarith only [he, h1]
  have h4 : v (p ^ 2) ≤ v (x ^ 2) := by
    rw [map_pow, map_pow]
    exact pow_le_pow_left₀ zero_le hp 2
  have h5 : v (Y ^ 2) < v (p ^ 2 + Y ^ 2) := by
    rcases le_max_iff.mp hb with hY | hY
    · apply lt_of_le_of_lt _ h₀
      rw [map_pow, map_pow]; exact pow_le_pow_left₀ zero_le hY 2
    apply lt_of_le_of_lt _ h3
    rw [map_pow, map_pow]; exact pow_le_pow_left₀ zero_le hY 2
  exact lt_irrefl _ (v.map_add_lt (h4.trans_lt h3) h5)

end QS.PressurePlace
