module

public import QS.Lib.ParticularPlaceSpeedJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {S : ℂ}

open Face Rows Cert

theorem Motion.speed_small (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : 1 < v k) (hx : v x ≤ 1)
    (hl : HasLimit v ((p - x) / k) S) (hs : S ^ 2 = -1 / 4) (hy : HasLimit v (Y / k) 0)
    (hc : CIdentity h u x p Y) (hi : u 2 * u 3 = 1) :
    v Y ≤ 1 := by
  by_contra! hy'
  let t := 2 / k
  let j := 2 * S
  have hj : j ^ 2 = -1 := by unfold j; rw [mul_pow, hs]; norm_num
  have ht : v t < 1 := small_of_reg_div_pole hv.two.le hk
  have ht' : t ≠ 0 := div_ne_zero two_ne_zero m.nk
  have h₀ : HasLimit v (t * k) 2 := by unfold t; rw [div_mul_cancel₀ _ m.nk]; exact limit_two v
  have hl' : HasLimit v (t * (h.diff k / k)) j := by
    unfold t
    rw [m.log_k, div_mul_eq_mul_div, mul_div_assoc]
    exact (limit_two v).mul hl hv
  have hY := pole_ne hy'
  have l := h.scale hv ht' ht m.nk (ord_ne_of_pole hk) (hl'.reg hv)
  have hX : HasLimit v (t * x) 0 := limit_zero.mpr (by rw [mul_comm]; exact mul_small hx ht)
  have hP := hX.add hl'
  rw [m.log_k, ← mul_add, add_sub_cancel, zero_add] at hP
  have hd : HasLimit v (t * (h.diff t / t)) (-j) := by
    have hd' := h.log_inv m.nk hl'
    have h2 : h.diff 2 = 0 := by simpa only [map_ofNat] using h.diff_const (2 : ℂ)
    have he : h.diff t / t = h.diff k⁻¹ / k⁻¹ := by
      unfold t
      rw [div_eq_mul_inv (2 : F) k, h.diff_mul, h2, zero_mul, zero_add, mul_div_mul_left _ _ two_ne_zero]
    rwa [he]
  let c := ord v Y / ord v k
  have h1 := h.log_inv hY (l.log m.nk (ord_ne_of_pole hk) hl' hY)
  have h1' : HasLimit v (t * (h.diff Y⁻¹ / Y⁻¹)) (-(j * (c : ℂ))) := by
    unfold c; rwa [Rat.cast_div]
  have hu : Chart v t Y⁻¹ lastW lastV (jet h x p Y u)
      (amplitudes u 2 0 j 1 j (j * c)) := by
    apply chart u ht' (inv_ne_zero hY) ht (limit_zero.mp (limit_inv_pole hy')) <;>
      try simp only [zpow_zero, zpow_one, mul_one, one_mul]
    · exact l
    · exact hd
    · exact h1'
    · exact h₀
    · exact two_ne_zero
    · exact hX
    · exact hP
    · exact limit_inv_mul v hY
  have he : v (t ^ (1 : ℤ) / Y⁻¹) < 1 := by
    unfold t
    rw [zpow_one, div_inv_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_small hv.two.le (limit_zero.mp hy)
  have hpos : 0 < c := div_pos_of_neg_of_neg ((ord_neg hY).mpr hy') ((ord_neg m.nk).mpr hk)
  exact last_false hi hj hpos (hu.interval he last_c_bound hc)

theorem bounded_speed_class (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hq' : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y) (hi : u 2 * u 3 = 1)
    (hv : IsPlace v) (hk : 1 < v k) (hx : v x ≤ 1)
    (hl : 1 < v (p - x)) (hL : v (p - x) ≤ v k) :
    v Y ≤ 1 ∧ ∃ s : ℂ, HasLimit v ((p - x) / k) s ∧ s ^ 2 = -1 / 4 := by
  obtain ⟨Z, hZ⟩ := h.residue hv (show v (Y / k) ≤ 1 by
    rw [map_div₀, div_le_one₀ (zero_lt_one.trans hk)]
    exact weak_speed m hq hg hv hk hx hl hL)
  rcases hL.eq_or_lt with hL | hL
  · have he : v ((p - x) / k) = 1 := by rw [map_div₀, hL, div_self (zero_lt_one.trans hk).ne']
    obtain ⟨S, hS, hS'⟩ := residue_unit h hv he
    obtain ⟨rfl, hs⟩ := m.linear_speed hv hk hx hS hS' hZ hq hc
    exact ⟨m.speed_small hv hk hx hS hs hZ hc hi, S, hS, hs⟩
  exact (m.no_sublinear hv hk hx hl hL hZ hq' hc).elim

end QS.PressurePlace
