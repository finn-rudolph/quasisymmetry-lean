module

public import QS.Lib.ParticularPlaceFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Boundary charts cover both a nonzero coefficient at the specified
loss and the case of higher actual order, including q identically zero. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {b : ℂ}

open Face Rows Cert

theorem Motion.boundary (r : Motion h (u 2) x p Y) (hv : IsPlace v)
    (hk : v k < 1) (hj : J ^ 2 = -1)
    (hz : ZeroData v (u 2) k x p Y (2 * (J * b) - J) (J * b) b) (D : ℕ)
    (hq : v (k ^ 2 * (p - algebraMap ℂ F J * Y)) ≤ v (k ^ D)) :
    ∃ Z : ℂ, Chart v k k (weight (-1) 2 (2 - D)) flat
      (putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u))
      (atData (-1) u J (b - 1) D Z) := by
  let L := ((-1 : ℤ) : ℂ) * (b - 1) * (J * u 2)
  have hl : HasLimit v (k ^ 2 * (h.diff k / k)) L := by
    rw [r.log_k, mul_sub, show L = J * b * u 2 -
      (2 * (J * b) - J) * u 2 by unfold L; push_cast; ring]
    exact hz.rate.sub hz.tilt
  have hn := pow_ne_zero 2 r.nk
  have ho := ((ord_pos r.nk).mpr hk).ne'
  have l := h.scale hv hn (sq_zero hk) r.nk ho (hl.reg hv)
  have ht : HasLimit v (k ^ 2 * (h.diff (k ^ 2) / k ^ 2)) (-(-2 * L)) := by
    rw [r.speed_sq, mul_div_cancel₀ _ hn, mul_assoc, neg_mul, neg_neg]
    rw [r.log_k] at hl
    exact (limit_two v).mul hl hv
  have hD := pow_ne_zero D r.nk
  have hd := l.log r.nk ho hl hD
  rw [ord_pow r.nk, Rat.cast_mul, mul_div_cancel_right₀ _
    (Rat.cast_ne_zero.mpr ho), Rat.cast_natCast] at hd
  have hf := Scale.log_mul hn (inv_ne_zero hD) ht (h.log_inv hD hd)
  have he : k ^ (2 - (D : ℤ)) = k ^ 2 * (k ^ D)⁻¹ := by
    rw [zpow_sub₀ r.nk, zpow_natCast, zpow_ofNat, div_eq_mul_inv]
  have hr : v (k ^ (2 - (D : ℤ)) * (p - algebraMap ℂ F J * Y)) ≤ 1 := by
    rw [he, mul_right_comm, ← div_eq_mul_inv, map_div₀,
      div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hD))]
    exact hq
  obtain ⟨Z, hZ⟩ := h.residue_mul hv (mul_ne_zero (sign_ne hj) r.nn) hr
  refine ⟨Z, ?_⟩
  rw [flat_eq]
  apply Chart.sign
  apply chart u r.nk r.nk hk hk
  · simpa using l
  · simpa [L] using ht
  · rw [he, show -(((D : ℂ) - 2) * L) = -(-2 * L) + -(L * D) by ring]
    simpa using hf
  · simpa using limit_inv_mul v r.nk
  · exact one_ne_zero
  · rw [show (b - 1 + 1 - ((-1 : ℤ) : ℂ) * (b - 1)) * (J * u 2) =
      (2 * (J * b) - J) * u 2 by push_cast; ring]
    simpa using hz.tilt
  · rw [show (b - 1 + 1) * (J * u 2) = J * b * u 2 by ring]
    simpa using hz.rate
  · simpa using hZ

theorem four_test {m Z : ℂ} (hc : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (h0 : m ≠ 0) (hb : m + 1 ≠ 0)
    (hQ : eval (atData (-1) u J m 4 Z) (top lossFour flat 4 0 (signPoly rowQ)) = 0)
    (hC : eval (atData (-1) u J m 4 Z) (top lossFour flat 6 0 (signPoly rowC32)) = 0) :
    u 35 ^ 2 - 3 * J * u 26 = 0 := by
  have hn : u 2 ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have eq := index_ok q_four hc hj m Z
  have ec := index_ok c_four hc hj m Z
  norm_num only [Int.cast_ofNat] at eq ec
  rw [eq] at hQ
  rw [ec] at hC
  norm_num [fourQ, fourC, stepK, stepZ, baseFactor, power, Formula.val, args,
    hn, h0, hb] at hQ hC
  have hu : u 2 ^ 2 * Z = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination ((3 * m + 5) * hQ - hC) / 168
  linear_combination hQ - (2 * m - 2) * hu

end QS.PressurePlace
