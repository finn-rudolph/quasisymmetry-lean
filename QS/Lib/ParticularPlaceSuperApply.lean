module

public import QS.Lib.ParticularPlaceHighStep
public import QS.Lib.ParticularPlaceSuper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {a : ℚ} {r : PressureProfiles} {u : ℕ → ℂ} {t : F}

open Face Rows Cert

theorem HighSign.chart_super (l : HighSign h v x p Y t a J)
    (nk : k ≠ 0) (hk : 1 < v k) (ht : v (k * t) < 1)
    (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) (u : ℕ → ℂ) :
    ∃ Z : ℂ, Chart v k⁻¹ (k * t) jumpW superW
      (putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u))
      (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (2 - a : ℂ))) := by
  obtain ⟨hd, Z, hz⟩ := l.last nk hg
  refine ⟨Z, Chart.sign ?_ J⟩
  have e : k⁻¹ * (k * t)⁻¹ = k⁻¹ ^ 2 * t⁻¹ := by rw [mul_inv, sq, mul_assoc]
  apply chart u (inv_ne_zero nk) (mul_ne_zero nk l.scale.ne) (limit_zero.mp (limit_inv_pole hk)) ht <;>
    try simp only [zpow_zero, zpow_one, zpow_neg_one, mul_one, inv_mul_cancel_left₀ nk, e]
  · exact l.scale
  · exact l.log
  · exact hd
  · exact limit_inv_mul v nk
  · exact one_ne_zero
  · exact l.tilt
  · exact l.rate
  · exact hz

theorem HighSign.no_middle (l : HighSign h v x p Y t a J)
    (nk : k ≠ 0) (hk : 1 < v k) (ht : v (k * t) < 1)
    (hs : v (k⁻¹ ^ (1 : ℤ) / (k * t)) < 1)
    (hg : v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2)) (ha : 0 < a)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : u 2 * u 3 = 1) : False := by
  obtain ⟨Z, c⟩ := l.chart_super nk hk ht hg u
  have hq' := c.vanish super_q (signed_zero sign_Q l.hj hq)
  have hc' := c.vanish super_c_bound (signed_zero sign_C l.hj hc)
  have hM := signed_zero sign_M l.hj hm
  have hm' := c.interval hs super_m hM
  rw [super_q_face] at hq'
  rw [super_c_face] at hc'
  apply high_impossible (.inr ha) l.hj hn hq' hc'
  rw [← super_m_face]
  apply c.interval hs super_m_rest
  apply chief_zero _ _ hM
  let y := putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (2 - a : ℂ))
  have hu : u 3 ≠ 0 := right_ne_zero_of_mul_eq_one hn
  have he := check_ok chief_check y
  change eval y chief = _ at he
  rw [show eval y chief = 0 from hm', chiefTerm, Formula.val] at he
  have hf := (mul_eq_zero.mp he.symm).resolve_left
    (by norm_num [y, Formula.val, putSign, amplitudes, power])
  rw [Formula.val] at hf
  have hn' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hi : chiefParam.val y = 0 := (mul_eq_zero.mp hf).resolve_left
    (by norm_num [y, Formula.val, putSign, amplitudes, power, hu, hn'])
  have hI := congrArg (algebraMap ℂ F) hi
  simp only [chiefParam, Formula.val, map_add, map_mul, map_zero, map_intCast] at hI ⊢
  exact hI

theorem High.allowed (l : High h v x p (p - x)⁻¹ a)
    (m : Motion h (r.n : ℂ) x p Y) (hq : QIdentity h r x p Y)
    (hq' : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : u 2 * u 3 = 1)
    (hg : p ^ 2 + Y ^ 2 ≠ 0) (hk : 1 < v k) : a ≤ 1 ∨ a = 2 := by
  rcases le_or_gt a 1 with h1 | h1
  · exact .inl h1
  right
  refine (l.quadratic m hq hq' hc hm hn hg hk).eq_or_lt.resolve_right fun h2 => ?_
  have hd := (ord_neg m.nk).mpr hk
  have hx : v k < v x := by
    rwa [l.rel, lt_div_iff_of_neg hd, one_mul, ord_lt (pole_ne l.pole) m.nk] at h1
  have ht : v (k * (p - x)⁻¹) < 1 := by
    rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ (zero_lt_one.trans (l.pole.trans_eq l.same.symm)),
      l.same]; exact hx
  have h3 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  obtain ⟨j, hj, hy⟩ := l.cancel m hq hc hg hd.ne hx h3
  have L : HighSign h v x p Y (p - x)⁻¹ a j := ⟨l, hj, h3, hy⟩
  apply L.no_middle m.nk hk ht _ (l.pole_norm m hq hc hg hk) (by linarith) hq' hc hm hn
  rw [l.rel, div_lt_iff_of_neg hd, two_mul, ← (ord_isOrder v).mul k k m.nk m.nk, ← sq,
    ord_lt (pow_ne_zero 2 m.nk) (pole_ne l.pole)] at h2
  rw [zpow_one, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul,
    map_div₀, div_lt_one₀ (zero_lt_one.trans (sq_pole hk)), l.same]
  exact h2

end QS.PressurePlace
