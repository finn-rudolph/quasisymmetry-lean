module

public import QS.Lib.ParticularPlaceAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Global compactness for the linear-tilt class. The free coefficient
u encodes the common order-two difference of x and L. -/

@[expose] public section

namespace QS.PressurePlace.Tilt

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {b y t u : ℂ} {z L : F}

def Lift (v : Valuation F ℤᵐ⁰) (y t u : ℂ) (k x L Y : F) : Prop :=
  v (k ^ 2 * (Y - algebraMap ℂ F t)) ≤ 1 ∧
  v (k * (x - L)) ≤ 1 ∧
  v (L / k) ≤ 1 ∧
  v (L ^ 2 - algebraMap ℂ F y * k ^ 2) ≤ 1 ∧
  v (k ^ 2 * (x - L) - algebraMap ℂ F u * L) ≤ 1

theorem lift_z (hv : IsPlace v) (hk : 1 < v k) (hl : Lift v y t u k x L Y)
    {a : ℂ} (he : z = L + algebraMap ℂ F a * (x - L)) :
    v (z ^ 2 - algebraMap ℂ F y * k ^ 2) ≤ 1 ∧
    v (k ^ 2 * (x - z) - algebraMap ℂ F ((1 - a) * u) * z) ≤ 1 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hl
  have hr := (Fast.lower_power hk h1).le
  have ha := hv.const_le a
  have hs := reg_mul ha hr
  have hL : v (L * (x - L)) ≤ 1 := by
    have hf := reg_mul h2 h1
    rwa [← mul_assoc, div_mul_cancel₀ _ (pole_ne hk)] at hf
  constructor
  · convert v.map_add_le (v.map_add_le h3 (reg_mul (reg_mul (hv.num 2) ha) hL))
      (reg_pow hs 2) using 2
    rw [he]
    ring
  · convert reg_mul (hv.const_le (1 - a)) (v.map_sub_le h4 (reg_mul (hv.const_le u) hs)) using 2
    rw [he, map_mul, map_sub, map_one]
    ring

theorem lift_z_eq (hb : b ≠ 2) (he : z = (p - algebraMap ℂ F b * x) /
    (2 - algebraMap ℂ F b)) :
    z = p - x + algebraMap ℂ F ((1 - b) / (2 - b)) * (x - (p - x)) := by
  have hn := (map_ne_zero (algebraMap ℂ F)).mpr (sub_ne_zero.mpr hb.symm)
  rw [map_sub, map_ofNat] at hn
  rw [he, map_div₀, map_sub, map_sub, map_one, map_ofNat]
  field_simp
  ring

theorem finite_z (f : FiniteData n k x p Y) (hv : IsPlace v) (hk : v k ≤ 1)
    (hn : k ≠ 0) (hb : b ≠ 2) (ha : k ^ 2 * (Y - algebraMap ℂ F t) =
      algebraMap ℂ F b * algebraMap ℂ F n)
    (he : z = (p - algebraMap ℂ F b * x) / (2 - algebraMap ℂ F b)) :
    v (z ^ 2 - algebraMap ℂ F y * k ^ 2) ≤ 1 ∧
    v (k ^ 2 * (x - z) - algebraMap ℂ F u * z) ≤ 1 := by
  have hd := hv.const_eq (sub_ne_zero.mpr hb.symm)
  rw [map_sub, map_ofNat] at hd
  have hz : v z ≤ 1 := by
    rw [he]
    exact reg_div_unit_or_pole (f.w_reg hv hk hn ha) hd.ge
  have hu := reg_pow hk 2
  have hs := (f.regular hv hk).1
  rw [mul_sub (k ^ 2)]
  exact ⟨v.map_sub_le (reg_pow hz 2) (reg_mul (hv.const_le _) hu),
    v.map_sub_le (v.map_sub_le hs (reg_mul hu hz)) (reg_mul (hv.const_le _) hz)⟩

end QS.PressurePlace.Tilt
