module

public import QS.Lib.ParticularPlaceQuadraticValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {V Z T : ℂ}

open Face Cert Rows

theorem Face.NIdentity.quad (hn : NIdentity h u x p Y)
    (l : Scale h v (k⁻¹ ^ 2)) (hk : 1 < v k)
    (ht : HasLimit v (k⁻¹ ^ 2 * (h.diff (k⁻¹ ^ 2) / (k⁻¹ ^ 2))) (-(2 * V)))
    (hx : HasLimit v (k⁻¹ ^ 2 * x) (2 * V)) (hp : HasLimit v (k⁻¹ ^ 2 * p) (3 * V))
    (hy : HasLimit v (k⁻¹ ^ 2 * Y) T) (hj : J ^ 2 = -1)
    (hq : HasLimit v (p - algebraMap ℂ F J * Y) (Z / V)) :
    eval (putSign J (amplitudes u 1 (2 * V) (3 * V) (Z / V) (2 * V) 0))
      (top quadSigned flat 12 0 (signPoly nHigh)) = 0 := by
  have nk := pole_ne hk
  have ni := inv_ne_zero nk
  have hi := limit_zero.mp (limit_inv_pole hk)
  have h1 : k⁻¹ ^ (2 : ℤ) = k⁻¹ ^ 2 := by simp
  have H (c : ℕ → ℂ) : Chart v k⁻¹ k⁻¹ quadOrd flat (jet h x p Y c)
      (amplitudes c 1 (2 * V) (3 * V) T (2 * V) (2 * V)) := by
    rw [flat_eq]
    apply chart c ni ni hi hi <;> try simp only [zpow_zero, zpow_one, mul_one, h1]
    · exact l
    · exact ht
    · exact ht
    · exact limit_inv_mul v nk
    · exact one_ne_zero
    · exact hx
    · exact hp
    · exact hy
  have S : Chart v k⁻¹ k⁻¹ quadSigned flat
      (jet h x p (p - algebraMap ℂ F J * Y) u)
      (amplitudes u 1 (2 * V) (3 * V) (Z / V) (2 * V) 0) := by
    rw [flat_eq]
    apply chart u ni ni hi hi <;> try simp only [zpow_zero, zpow_one, mul_one, one_mul, h1]
    · exact l
    · exact ht
    · have ho : h.diff 1 = 0 := by simpa using h.diff_const 1
      simp [ho, HasLimit]
    · exact limit_inv_mul v nk
    · exact one_ne_zero
    · exact hx
    · exact hp
    · exact hq
  obtain ⟨e, P, he, hk', hz⟩ := hn
  have he' := (H e).weaker (quad_error he hk')
  have hu := (H u).weaker quad_rest
  rw [split_n] at hz
  rw [zpow_zero, one_mul, ← hz, mul_add] at he'
  rw [zpow_zero, one_mul] at hu
  have hm := v.map_sub_lt he' hu
  rw [add_sub_cancel_right] at hm
  have ht' := (S.sign J).top_limit quad_bound
  rw [zpow_zero, one_mul, signPoly_eval sign_N _
    (by simp only [putSign, ↓reduceIte, ← map_pow, hj, map_neg, map_one]),
    signed_jet h x p Y hj u] at ht'
  exact ht'.unique (limit_zero.mpr hm) l.place

end QS.PressurePlace
