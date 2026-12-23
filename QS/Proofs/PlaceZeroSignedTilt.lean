module

public import QS.Proofs.PlaceZeroSignedEdge
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When the tilt sign is opposite, the shifted tilt has the same pole
as R. Riccati fixes the relative residue without choosing a local root of k. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {a : ℚ} {n : ℂ}

theorem opposite_shift (m : Motion h n x p Y) (hj : J ^ 2 = -1)
    (hx : HasLimit v (k ^ 2 * x) (-J * n)) (hr : R + R = p + algebraMap ℂ F J * Y)
    (c : Edge h v R q (-J * n) a) :
    let t := x - algebraMap ℂ F (-J * n) / k ^ 2
    ∃ T : ℂ, HasLimit v (R⁻¹ * t) T ∧ (a : ℂ) * T = 4 := by
  intro t
  let N := algebraMap ℂ F n
  let C := 2 * algebraMap ℂ F (-J*n)
  have hv := c.scale.place
  have nt := pow_ne_zero 2 c.nk
  have nn := mul_ne_zero (neg_ne_zero.mpr (sign_ne hj)) m.nn
  have he : k ^ 2 * h.diff t = k ^ 2 * t ^ 2 + k ^ 2 * N ^ 2 + C * (R + R) := by
    unfold t N C
    rw [m.signed (J := -J) (by rwa [neg_sq]), mul_add, mul_div_cancel₀ _ nt, mul_add, hr,
      map_neg, neg_mul _ Y, sub_neg_eq_add]
  have hn : v (k ^ 2 * N ^ 2) < 1 := by
    rw [mul_comm]
    exact mul_small (reg_pow (hv.const_le _) 2) (sq_zero c.small)
  have ht : v (k ^ 2 * t) < 1 := by
    unfold t
    rw [mul_sub, mul_div_cancel₀ _ nt]
    exact hx
  have hb : v t ≤ v R := by
    by_contra! hgt
    have hp := c.big.trans hgt
    have hd := h.log_eq hv c.nk c.hk.ne' (pole_ne hp) (ord_ne_of_pole hp)
    have hs : v (k ^ 2 * t ^ 2) < v t := by
      rw [sq t, ← mul_assoc, map_mul]
      exact mul_lt_of_lt_one_left (zero_lt_one.trans hp) ht
    have hh : v (C * (R + R)) < v t := by
      rw [map_mul, show v C = 1 from hv.two_n nn, one_mul]
      exact v.map_add_lt hgt hgt
    have hlt := v.map_add_lt (v.map_add_lt hs (hn.trans hp)) hh
    have hu := c.speed.unit hv (neg_ne_zero.mpr nn)
    rw [map_mul] at hu
    rw [← he, map_mul, hd, ← mul_assoc, hu, one_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨T, hT⟩ := h.residue hv (show v (R⁻¹ * t) ≤ 1 by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans c.big)]
    exact hb)
  refine ⟨T,hT, ?_⟩
  have hd := c.scale.deriv (inv_ne_zero c.hR) c.rate hT
  have h1 := (limit_zero.mpr ht).mul hT hv
  have h2 := (limit_zero.mpr c.hri).mul (limit_zero.mpr hn) hv
  have h3 := ((limit_two v).mul (limit_const v (-J*n)) hv).mul
    ((limit_inv_mul v c.hR).add (limit_inv_mul v c.hR)) hv
  have hs := (h1.add h2).add h3
  rw [show k ^ 2 * t * (R⁻¹ * t) + R⁻¹ * (k ^ 2 * N ^ 2) +
        2 * algebraMap ℂ F (-J*n) * (R⁻¹*R + R⁻¹*R) = k ^ 2 * R⁻¹ * h.diff t by
      rw [mul_right_comm _ _ (h.diff t), he]; unfold C; ring] at hs
  apply mul_left_cancel₀ nn
  linear_combination hd.unique hs hv

theorem prepare_edge (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hp : v (k ^ 2 * p) < 1) (hx : HasLimit v (k ^ 2 * x) (J*n))
    (hr : 1 < v R) (hl : v (k ^ 2 * R) < 1) (hq : v q ≤ v (k ^ 2)) :
    Edge h v R q (J*n) (ord v R⁻¹ / ord v k) := by
  have hs := (limit_zero.mpr hp).sub hx
  rw [← mul_sub, ← m.log_k, zero_sub] at hs
  exact ⟨m.nk,hk,h.scale hv (pow_ne_zero 2 m.nk) (sq_zero hk) m.nk
    ((ord_pos m.nk).mpr hk).ne' (hs.reg hv), hs, hr, hl, hq, rfl⟩

end QS.PressurePlace.SignedZero
