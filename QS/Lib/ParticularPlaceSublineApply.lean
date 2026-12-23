module

public import QS.Lib.ParticularPlaceSublineLimit
public import QS.Lib.ParticularPlaceSublineValue
public import QS.Lib.ParticularPlaceQuadraticApply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {a : ℚ}

open Face Rows Cert

theorem High.chart_side (l : High h v x p (p - x)⁻¹ a)
    (hk : 1 < v k) (hs : a < 1) (hy : v Y ≤ max (v k) (v x)) :
    ∃ Z, ∀ c, Chart v (p - x)⁻¹ ((p - x) / k) jumpW sideW (jet h x p Y c)
      (amplitudes c 1 a ((a : ℂ) + 1) Z a 1) := by
  have nk := pole_ne hk
  have ns := pole_ne (l.pole.trans_eq l.same.symm)
  have hd := (ord_neg nk).mpr hk
  rw [l.rel, div_lt_iff_of_neg hd, one_mul, ord_lt nk (pole_ne l.pole)] at hs
  rw [max_eq_left hs.le] at hy
  have h1 : v ((p - x) / k) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hk), l.same]; exact hs
  have h2 : v (k⁻¹ * Y) ≤ 1 := by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans hk)]; exact hy
  obtain ⟨Z, hZ⟩ := h.residue l.scale.place h2
  refine ⟨Z, fun c => ?_⟩
  have he : (p - x)⁻¹ * ((p - x) / k) = k⁻¹ := by field_simp
  apply chart c l.scale.ne (div_ne_zero ns nk) l.scale.small h1 <;>
    try simp only [zpow_zero, zpow_one, mul_one, he]
  · exact l.scale
  · exact l.log
  · exact h.log_inv nk l.vel
  · exact limit_inv_mul v nk
  · exact one_ne_zero
  · exact l.tilt
  · exact l.rate
  · exact hZ

theorem High.exact_linear (l : High h v x p (p - x)⁻¹ a)
    (m : Motion h (r.n : ℂ) x p Y) (hq : QIdentity h r x p Y)
    (hq' : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : u 2 * u 3 = 1)
    (hN : NIdentity h u x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0) (hk : 1 < v k)
    (ha : 0 < a) : a = 1 := by
  refine (l.linear_bound m hq hq' hc hm hn hN hg hk).eq_or_lt.resolve_right fun hs => ?_
  obtain ⟨Z, c⟩ := l.chart_side hk hs (l.spin_bound m hq hc hg (ord_ne_of_pole hk))
  apply no_side ha hn ((c u).vanish side_q hq') ((c u).vanish side_c hc)
  apply side_eval _ (hN.side c)
  apply (c u).vanish side_l
  apply side_rest _ _ hm
  have hm' := (c u).vanish side_m (by rw [clean_eval]; exact hm)
  let y := amplitudes u 1 a ((a : ℂ) + 1) Z a 1
  have hu : u 3 ≠ 0 := right_ne_zero_of_mul_eq_one hn
  have he := check_ok side_chief y
  change eval y sideChief = _ at he
  rw [show eval y sideChief = 0 from hm', chiefTerm, Formula.val] at he
  have hf := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [y, Formula.val, amplitudes, power])
  rw [Formula.val] at hf
  have hn' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hi : chiefParam.val y = 0 := (mul_eq_zero.mp hf).resolve_left
    (by norm_num [y, Formula.val, amplitudes, power, hu, hn'])
  have hI := congrArg (algebraMap ℂ F) hi
  simp only [chiefParam, Formula.val, map_add, map_mul, map_zero, map_intCast] at hI ⊢
  exact hI

end QS.PressurePlace
