module

public import QS.Lib.ParticularPlaceHighValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {a : ℚ} {r : PressureProfiles} {u : ℕ → ℂ}

open Face Rows Cert

theorem HighSign.reg (l : HighSign h v x p Y (p - x)⁻¹ a J)
    (m : Motion h (r.n : ℂ) x p Y) (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y)
    (hk : v k < 1) (ha : a < -2) : v (p ^ 2 + Y ^ 2) ≤ 1 := by
  by_contra! hg
  have he := l.norm_equation m hq ((ord_pos m.nk).mpr hk).ne' hg ((sq_zero hk).trans hg)
  let t := (p - x)⁻¹
  let G := p ^ 2 + Y ^ 2
  have hv := l.scale.place
  have ns := pole_ne (l.pole.trans_eq l.same.symm)
  have nk := pow_ne_zero 2 m.nk
  have nn := mul_ne_zero (pow_ne_zero 2 ns) nk
  have h1 : ord v G = ord v ((p - x) ^ 2 * k ^ 2) := by
    rw [(ord_isOrder v).mul _ _ (pow_ne_zero 2 ns) nk, sq, sq k,
      (ord_isOrder v).mul _ _ ns ns, (ord_isOrder v).mul _ _ m.nk m.nk, he,
      two_mul, two_mul]
    unfold ord; rw [l.same]
  have hs : v (t / k ^ 2 * t * G) = 1 := by
    have h2 := le_antisymm ((ord_le nn (pole_ne hg)).mp h1.ge) ((ord_le (pole_ne hg) nn).mp h1.le)
    rw [show t / k ^ 2 * t = ((p - x) ^ 2 * k ^ 2)⁻¹ by
      unfold t; rw [mul_inv, ← inv_pow, sq ((p - x)⁻¹), div_eq_mul_inv, mul_right_comm], map_mul, map_inv₀, h2,
      inv_mul_cancel₀ (v.ne_zero_iff.mpr nn)]
  obtain ⟨Z, hZ⟩ := h.residue hv hs.le
  have hy := l.signed_value hZ
  rw [mul_inv_cancel_right₀ l.scale.ne] at hy
  have hd := h.log_inv m.nk l.vel
  have hd' := Scale.log_mul (inv_ne_zero m.nk) (inv_ne_zero m.nk) hd hd
  rw [← sq, inv_pow] at hd'
  have hw := Scale.log_mul l.scale.ne (inv_ne_zero nk) l.log hd'
  rw [← div_eq_mul_inv, show -(a : ℂ) + (-1 + -1) = -(a + 2 : ℂ) by ring] at hw
  have hv' : v (t / k ^ 2) < 1 := by rw [div_eq_mul_inv, ← inv_pow]; exact limit_zero.mp l.height
  have h0 : Chart v k (t / k ^ 2) highA crossD
      (jet h x p (p - algebraMap ℂ F J * Y) u)
      (amplitudes u 1 a ((a : ℂ) + 1) (Z / (2 * ((a : ℂ) + 1))) a ((a : ℂ) + 2)) := by
    have h2 : k ^ (2 : ℤ) * (t / k ^ 2) = t := by simpa using mul_div_cancel₀ t nk
    apply chart u m.nk (div_ne_zero (show t ≠ 0 from l.scale.ne) nk) hk hv' <;>
      try simp only [zpow_neg_one, zpow_zero, zpow_one, one_mul, mul_one]
    all_goals try rw [h2]
    · exact l.scale
    · exact l.log
    · exact hw
    · exact limit_inv_mul v m.nk
    · exact one_ne_zero
    · exact l.tilt
    · exact l.rate
    · exact hy
  have hf := high_exclude ha l.hj ((h0.sign J).vanish high_c_good (signed_zero sign_C l.hj hc))
  have hz := (div_eq_zero_iff.mp hf).resolve_right (mul_ne_zero two_ne_zero l.unit)
  rw [hz] at hZ
  exact (limit_zero.mp hZ).ne hs

end QS.PressurePlace
