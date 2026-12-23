module

public import QS.Lib.ParticularPlaceFiniteData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The local expansion `Lift` at a fast pole and its consequences for the frame. -/

@[expose] public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t L N A z W K b : F}
  {a y s : ℂ}

def Lift (v : Valuation F ℤᵐ⁰) (n s : ℂ) (k x L Y : F) : Prop :=
  v (k ^ 2 * (Y - algebraMap ℂ F s)) ≤ 1 ∧
  ∃ y a : ℂ, y ^ 2 = -1 / 4 ∧ 2 * a ^ 2 = -(n ^ 2) ∧ HasLimit v x a ∧
    v (k * (L - algebraMap ℂ F y * k)) ≤ 1

theorem frame (m : Motion h n x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hl : Lift v n s k x (p - x) Y) :
    v Y ≤ 1 ∧ ∃ t A : F, Frame h v t (p - x) (algebraMap ℂ F (n ^ 2)) A x ∧
      k ^ 2 = -4 * t ^ 2 := by
  obtain ⟨hY, y, a, hy, ha, hx, hL⟩ := hl
  have hK := sq_pole hk
  have hs := lower_power hK hY
  have hr : v Y ≤ 1 := by simpa using v.map_add_le hs.le (hv.const_le s)
  let t := algebraMap ℂ F y * k
  let A := algebraMap ℂ F a
  have h1 : v (algebraMap ℂ F y) = 1 := hv.const_eq (by
    intro h0; rw [h0] at hy; norm_num at hy)
  have ht : v t = v k := by unfold t; rw [map_mul, h1, one_mul]
  have hu : v (t * (p - x - t)) ≤ 1 := by
    rw [map_mul, ht, ← map_mul]
    exact hL
  have he := lower_power (hk.trans_eq ht.symm) hu
  have hrate : v (p - x) = v t := by
    simpa only [sub_add_cancel] using v.map_add_eq_of_lt_right (he.trans (hk.trans_eq ht.symm))
  have hA : 2 * A ^ 2 = -algebraMap ℂ F (n ^ 2) := by
    rw [← map_neg, ← ha, map_mul, map_ofNat, map_pow]
  have hT : t ^ 2 = algebraMap ℂ F (-1 / 4) * k ^ 2 := by
    unfold t
    rw [mul_pow, ← map_pow, hy]
  refine ⟨hr, t, A, ⟨hv, hk.trans_eq ht.symm, ?_, hrate, hu, h.diff_const _, h.diff_const _,
    hv.const_le _, hv.const_eq (pow_ne_zero _ m.nn), hA, hx, ?_⟩, ?_⟩
  · unfold t
    rw [h.diff_mul, h.diff_const, zero_mul, zero_add, m.speed, mul_assoc]
  · have hN := hv.const_le (n ^ 2)
    have hg := reg_div_unit_or_pole hN hK.le
    have hb := reg_mul (hv.num 2) (reg_mul (hv.const_le (-1 / 4))
      (v.map_sub_le (reg_mul (reg_mul (hv.num 2) (hv.const_le n)) hr) hg))
    convert hb using 2
    rw [m.tilt, hT, map_pow]
    rw [map_pow] at hA
    have hn := m.nk
    field_simp
    linear_combination k ^ 4 * hA
  · rw [hT, map_div₀, map_neg, map_one, map_ofNat]
    ring

end QS.PressurePlace.Fast
