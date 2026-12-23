module

public import QS.Lib.ParticularPlaceFiniteSign
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Elimination of the remaining faces at finite places. -/

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles}

theorem no_fractional (q : ℚ) (hq : 0 < q)
    (he : (2 * q + 7) * (q ^ 2 + 5 * q - 4) = 0) : False := by
  have hh := (mul_eq_zero.mp he).resolve_left (show 2 * q + 7 ≠ 0 by linarith)
  have hir : Irrational (Real.sqrt 41) := by norm_num
  have h1 : (2 * (q : ℝ) + 5) ^ 2 = 41 := by
    have hh' : (q : ℝ) ^ 2 + 5 * q - 4 = 0 := by exact_mod_cast hh
    linear_combination 4 * hh'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  apply hir
  refine ⟨2 * q + 5, ?_⟩
  push_cast
  rw [← h1, Real.sqrt_sq (by linarith)]

theorem finite_signed_inconsistent {K g A d : ℂ} (hk : K ≠ 0)
    (hq : -4 * g + 4 * A + (d - 4) * K = 0)
    (hc : 76 * g + 8 * A + (7 - 3 * d) * K = 0)
    (hm : 877 * g + 32 * A + (130 - 40 * d) * K = 0)
    (hn : -716 * A - 335 * d * K - 8932 * g + 1220 * K = 0) : False := by
  apply hk
  linear_combination (30033 * hq - 22404 * hc + 2272 * hm + 19 * hn) / 41580

/-- Remaining tests after Q₂ at a finite nonzero place. In every tilt
test the scale is 1/x and the limit of p/x is 1. -/
structure FiniteTests (h : Curve F k) (r : PressureProfiles) (v : Valuation F ℤᵐ⁰)
    (x p Y : F) : Prop where
  quadratic : Scale h v x⁻¹ → 1 < v x → HasLimit v (x⁻¹ * p) 1 →
    ∀ μ : ℂ, HasLimit v (x⁻¹ * (h.diff x / x)) μ → μ ≠ 1 →
      80 * μ ^ 2 - 77 * μ + 2 = 0
  equal : Scale h v x⁻¹ → 1 < v x → HasLimit v (x⁻¹ * p) 1 →
    HasLimit v (x⁻¹ * (h.diff x / x)) 1 → v (p ^ 2 + Y ^ 2) = v (x ^ 2) →
    ∀ A : ℂ, HasLimit v (x⁻¹ * Y) A → A ≠ 0 → A * (A ^ 2 + 1) = 0
  fractional : Scale h v x⁻¹ → 1 < v x → HasLimit v (x⁻¹ * p) 1 →
    HasLimit v (x⁻¹ * (h.diff x / x)) 1 → v (p ^ 2 + Y ^ 2) = v (x ^ 2) →
    1 < v Y → v Y < v x →
      let q := ord v Y / ord v x
      (2 * q + 7) * (q ^ 2 + 5 * q - 4) = 0
  regular : Scale h v x⁻¹ → 1 < v x → HasLimit v (x⁻¹ * p) 1 →
    HasLimit v (x⁻¹ * (h.diff x / x)) 1 → v (p ^ 2 + Y ^ 2) = v (x ^ 2) →
    ∀ A K : ℂ, HasLimit v Y A → HasLimit v (k ^ 2) K →
      14 * K * A - 13 * K * r.I₂ + 37 * r.n = 0 ∧
      98 * K * A - 91 * K * r.I₂ - 61 * r.n = 0
  signed : Scale h v x⁻¹ → 1 < v x → HasLimit v (x⁻¹ * p) 1 →
    HasLimit v (x⁻¹ * (h.diff x / x)) 1 →
    ∀ j K g : ℂ, j ^ 2 = -1 → HasLimit v (x⁻¹ * Y) (-j) → HasLimit v (k ^ 2) K →
    HasLimit v (p ^ 2 + Y ^ 2) g →
      let A := (r.I₂ : ℂ) ^ 2 - 3 * j * (r.b 1 1 : ℂ)
      let d := dCoef r
      76 * g + 8 * A + (7 - 3 * d) * K = 0 ∧
      877 * g + 32 * A + (130 - 40 * d) * K = 0 ∧
      -716 * A - 335 * d * K - 8932 * g + 1220 * K = 0
  polar : v x ≤ 1 → 1 < v p → ∀ j : ℂ, j ^ 2 = -1 → HasLimit v (p⁻¹ * Y) (-j) →
    v (p ^ 2 + Y ^ 2) ≤ 1 → False

theorem FiniteTests.not_resonant (e : FiniteTests h r v x p Y)
    (l : Scale h v x⁻¹) (hk : v k = 1) (hn : (r.n : ℂ) ≠ 0)
    (hx : 1 < v x) (hp : HasLimit v (x⁻¹ * p) 1)
    (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1) (he : v (p ^ 2 + Y ^ 2) = v (x ^ 2)) :
    False := by
  have hv := l.place
  have hg : v (x⁻¹ ^ 2 * (p ^ 2 + Y ^ 2)) = 1 := by
    rw [inv_pow, map_mul, he, map_inv₀, inv_mul_cancel₀ (v.ne_zero_iff.mpr
      (pow_ne_zero _ (pole_ne hx)))]
  rw [mul_add, ← mul_pow, ← mul_pow] at hg
  have hy := reg_of_sq (x := x⁻¹ * Y) (by
    simpa only [add_sub_cancel_left] using v.map_sub_le hg.le (reg_pow (hp.reg hv) 2))
  obtain ⟨a, ha⟩ := h.residue hv hy
  by_cases h0 : a = 0
  · rw [h0] at ha
    have hs : v Y < v x := by
      have hh := limit_zero.mp ha
      rwa [← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hx)] at hh
    by_cases hb : 1 < v Y
    · exact no_fractional _ (ord_ratio hx hb) (e.fractional l hx hp hd he hb hs)
    obtain ⟨A, hA⟩ := h.residue hv (le_of_not_gt hb)
    obtain ⟨K, hK⟩ := h.residue hv (unit_square hk).le
    obtain ⟨hc, hq⟩ := e.regular l hx hp hd he A K hA hK
    apply hn
    linear_combination (7 * hc - hq) / 320
  · have hc := (mul_eq_zero.mp (e.equal l hx hp hd he a ha h0)).resolve_left h0
    have hh := (hp.pow hv 2).add (ha.pow hv 2)
    rw [one_pow, add_comm (1 : ℂ), hc] at hh
    exact (limit_zero.mp hh).ne hg

end QS.PressurePlace
