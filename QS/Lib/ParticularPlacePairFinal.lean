module

public import QS.Lib.ParticularPlacePairApply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ}

open Rows Face Cert

theorem pair_product (m : Motion h (u 2) x p Y) (hn : u 2 * u 3 = 1)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1)
    (hx : HasLimit v (k ^ 2 * x) (J * u 2)) (hp : v (k ^ 2 * p) < 1)
    (hy : v (k ^ 2 * Y) < 1)
    (hR : v (k ^ 2) < v (p + algebraMap ℂ F J * Y))
    (hQ : v (k ^ 2) < v (p - algebraMap ℂ F J * Y)) :
    v (p + algebraMap ℂ F J * Y) * v (p - algebraMap ℂ F J * Y) ≤ v (k ^ 2) := by
  let R := (p + algebraMap ℂ F J * Y) / 2
  let q := (p - algebraMap ℂ F J * Y) / 2
  have h1 : R + q = p := by unfold R q; ring
  have h2 : q + q = p - algebraMap ℂ F J * Y := by unfold q; ring
  have hr : v R = v (p + algebraMap ℂ F J * Y) := by
    unfold R; rw [map_div₀, hv.two, div_one]
  have hs : v q = v (p - algebraMap ℂ F J * Y) := by
    unfold q; rw [map_div₀, hv.two, div_one]
  rw [← hr, ← hs, ← map_mul]
  apply pair_exclusion m hn hq hc hv hk hj hx hp h1 h2
  · rw [map_mul, hr, ← map_mul, mul_add, mul_left_comm _ (algebraMap ℂ F J)]
    exact v.map_add_lt hp (mul_small (hv.const_le J) hy)
  · rw [map_mul, hs, ← map_mul, mul_sub, mul_left_comm _ (algebraMap ℂ F J)]
    exact v.map_sub_lt hp (mul_small (hv.const_le J) hy)
  · rwa [hr]
  · rwa [hs]

theorem pair_final (m : Motion h (u 2) x p Y) (hn : u 2 * u 3 = 1)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hv : IsPlace v) (hk : v k < 1) (hp : v (k ^ 2 * p) < 1)
    (hy : v (k ^ 2 * Y) < 1)
    (edge : ∀ j : ℂ, j ^ 2 = -1 →
      v (p - algebraMap ℂ F j * Y) ≤ v (k ^ 2) → v (p + algebraMap ℂ F j * Y) ≤ 1) :
    v p ≤ 1 ∧ v Y ≤ 1 ∧ v (p ^ 2 + Y ^ 2) ≤ v (k ^ 2) := by
  obtain ⟨a, hx⟩ := h.residue hv (m.zero_bound hv hk hp.le hy.le)
  obtain ⟨j, hj, rfl⟩ := sign_of_sq m.nn (a := a) (by
    linear_combination -m.zero_leading hv hk hx (limit_zero.mpr hp) (limit_zero.mpr hy))
  let R := p + algebraMap ℂ F j * Y
  let q := p - algebraMap ℂ F j * Y
  have hh : v R ≤ 1 ∧ v q ≤ 1 ∧ v R * v q ≤ v (k ^ 2) := by
    rcases le_or_gt (v q) (v (k ^ 2)) with hQ | hQ
    · have hR := edge j hj hQ
      exact ⟨hR, hQ.trans (sq_zero hk).le, (mul_le_of_le_one_left zero_le hR).trans hQ⟩
    rcases le_or_gt (v R) (v (k ^ 2)) with hR | hR
    · have hq' : v q ≤ 1 := by
        have hj' := edge (-j) (by rwa [neg_sq]) (by rw [map_neg, neg_mul, sub_neg_eq_add]; exact hR)
        rwa [map_neg, neg_mul, ← sub_eq_add_neg] at hj'
      exact ⟨hR.trans (sq_zero hk).le, hq', (mul_le_of_le_one_right zero_le hq').trans hR⟩
    have he : v R * v q ≤ v (k ^ 2) := pair_product m hn hq hc hv hk hj hx hp hy hR hQ
    refine ⟨le_of_not_gt fun hr => ?_, le_of_not_gt fun hq' => ?_, he⟩
    · exact (hQ.trans (lt_mul_of_one_lt_left (zero_le.trans_lt hQ) hr)).not_ge he
    · exact (hR.trans (lt_mul_of_one_lt_right (zero_le.trans_lt hR) hq')).not_ge he
  have hr := v.map_add_le hh.1 hh.2.1
  have hs := v.map_sub_le hh.1 hh.2.1
  rw [show R + q = 2 * p by unfold R q; ring, map_mul, hv.two, one_mul] at hr
  rw [show R - q = 2 * algebraMap ℂ F j * Y by unfold R q; ring, map_mul,
    hv.two_n (sign_ne hj), one_mul] at hs
  rw [norm_factor hj, map_mul]
  exact ⟨hr, hs, hh.2.2⟩

end QS.PressurePlace
