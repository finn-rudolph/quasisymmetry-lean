module

public import QS.Lib.ParticularPlaceFirst
public import QS.Lib.ParticularPlaceLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {m Z : ℂ} {d : ℚ}

open Face Rows Cert

theorem first_inconsistent (m d : ℂ) (hd : d - 6 ≠ 0)
    (eq : m * (d - 8) - 3 = 0)
    (ec : m ^ 2 * ((d - 8) * (d - 10)) + (m * (-5 * d + 10) - 48) = 0) : False := by
  apply hd
  linear_combination (((m * (d - 8) + 3) * (d - 10) - 5 * d + 10) * eq - (d - 8) * ec) / 54

theorem first_test (hc : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (h0 : m ≠ 0) (hb : m + 1 ≠ 0) (hz : Z ≠ 0) (hd : d < 4)
    (hQ : eval (atData 1 u J m d Z) (top mainW signLoss 8 (-1) (signPoly rowQ)) = 0)
    (hC : eval (atData 1 u J m d Z) (top mainW signLoss 10 (-1) (signPoly rowC32)) = 0) :
    False := by
  have hn : u 2 ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have h4 : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.ne)
  have h6 : (d : ℂ) - 6 ≠ 0 := by exact_mod_cast (show d - 6 ≠ 0 by linarith)
  have h8 : (d : ℂ) - 8 ≠ 0 := by exact_mod_cast (show d - 8 ≠ 0 by linarith)
  rw [atZero_ok q_first hc hj] at hQ
  rw [atZero_ok c_first hc hj] at hC
  norm_num [firstQ, firstC, scaled, power, Formula.val, args, hn, h0, hb, hz,
    ← sub_eq_add_neg, h4, h8] at hQ hC
  exact first_inconsistent m d h6 hQ (by linear_combination hC)

theorem Motion.loss_bound {X b : ℂ} {e : ℤ} {D : ℕ} (r : Motion h (u 2) x p Y)
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1)
    (hz : ZeroData v (u 2) k x p Y X (J * b) b)
    (he : X = (b - e * (b - 1)) * J)
    (f : ∀ (g : F) (d : ℚ) (Z : ℂ), Z ≠ 0 → 0 < d → d < D → v (k ^ (D : ℤ) / g) < 1 →
      Chart v k g mainW signLoss
        (putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u))
        (atData e u J (b - 1) d Z) → False) :
    v (k ^ 2 * (p - algebraMap ℂ F J * Y)) ≤ v (k ^ D) := by
  by_contra! hg
  let g := k ^ 2 * (p - algebraMap ℂ F J * Y)
  have hg' : g ≠ 0 := v.ne_zero_iff.mp ((zero_le.trans_lt hg).ne')
  have hs : v g < 1 := by
    have ha := hz.rate.sub ((limit_const v J).mul hz.spin hv)
    rw [mul_left_comm (algebraMap ℂ F J), ← mul_sub, mul_assoc J, sub_self] at ha
    exact limit_zero.mp ha
  have hp := (ord_pos r.nk).mpr hk
  have hd : ord v g / ord v k < D := by
    rw [div_lt_iff₀ hp, ← ord_pow r.nk]
    exact (ord_lt hg' (pow_ne_zero D r.nk)).mpr hg
  refine f g _ (J * u 2)⁻¹ (inv_ne_zero (mul_ne_zero (sign_ne hj) r.nn))
    (div_pos ((ord_pos hg').mpr hs) hp) hd ?_ ?_
  · rw [zpow_natCast, map_div₀, div_lt_one₀ (zero_le.trans_lt hg)]
    exact hg
  rw [Rat.cast_div]
  apply r.loss_chart hv hk hj _ _ hg' hs rfl
  · simpa only [sub_add_cancel, he, mul_assoc] using hz.tilt
  · rw [sub_add_cancel, mul_left_comm, ← mul_assoc]; exact hz.rate

theorem Motion.first {b : ℂ} (r : Motion h (u 2) x p Y)
    (hc : u 2 * u 3 = 1) (hr : Raw (jet h x p Y u))
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1) (hb : b ≠ 0) (h1 : b ≠ 1)
    (hz : ZeroData v (u 2) k x p Y J (J * b) b) : v (p ^ 2 + Y ^ 2) ≤ 1 := by
  have hi : v (k ^ 2 * (p - algebraMap ℂ F J * Y)) ≤ v (k ^ 4) := by
    apply r.loss_bound (u := u) (e := 1) hv hk hj hz (by norm_num)
    intro g d Z hZ _ hd hg l
    norm_num at hd
    exact first_test hc hj (sub_ne_zero.mpr h1) (by rwa [sub_add_cancel]) hZ hd
      (l.interval hg q_zero_ends (signed_zero sign_Q hj hr.1))
      (l.interval hg c_zero_ends (signed_zero sign_C32 hj hr.2.1))
  have he := (hz.rate.add ((limit_const v J).mul hz.spin hv)).reg hv
  rw [mul_left_comm (algebraMap ℂ F J), ← mul_add] at he
  have hh := (mul_le_of_le_one_left (show (0 : ℤᵐ⁰) ≤ v (k ^ 2 *
    (p - algebraMap ℂ F J * Y)) from zero_le) he).trans hi
  rw [← map_mul, mul_mul_mul_comm, ← pow_add, ← norm_factor hj, map_mul] at hh
  exact le_of_mul_le_mul_left (by simpa using hh : v (k ^ 4) * v (p ^ 2 + Y ^ 2) ≤
    v (k ^ 4) * 1) (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero 4 r.nk)))

end QS.PressurePlace
