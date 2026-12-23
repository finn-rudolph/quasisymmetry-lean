module

public import QS.Lib.ParticularPlacePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace.Face

open Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x R q : F} {h : Curve F k}
  {v : Valuation F ℤᵐ⁰} {A B X : ℂ}

noncomputable def bothData (u : ℕ → ℂ) (X A B : ℂ) (i : ℕ) : ℂ :=
  if i < 2 then 1 else if i = 4 then X
  else if 5 ≤ i ∧ i < 12 then rise (2 * X) (-(X * A)) 1 (i - 5)
  else if 12 ≤ i ∧ i < 19 then rise (2 * X) (-(X * B)) 1 (i - 12)
  else if 19 ≤ i ∧ i < 25 then 0 else u i

theorem pair_chart (u : ℕ → ℂ) (l : Scale h v (k ^ 2)) (nk : k ≠ 0)
    (hx : HasLimit v (k ^ 2 * x) X) (ht : HasLimit v (k ^ 2 * (h.diff (k ^ 2) / k ^ 2)) (-(2 * X)))
    (nR : R ≠ 0) (nq : q ≠ 0) (hr : v (k ^ 2 * R) < 1) (hs : v (k ^ 2 * q) < 1)
    (ha : HasLimit v (k ^ 2 * (h.diff R / R)) (-(X * A)))
    (hb : HasLimit v (k ^ 2 * (h.diff q / q)) (-(X * B))) :
    Chart v (k ^ 2 * R) (k ^ 2 * q) firstJet lastJet (shift k bothJet (jet h x R q u))
      (bothData u X A B) := by
  have nt := mul_ne_zero l.ne nR
  have ns := mul_ne_zero l.ne nq
  have hd : (k ^ 2 * R) ^ (0 : ℤ) * (k ^ 2 * q) ^ (0 : ℤ) * k ^ (2 : ℤ) = k ^ 2 := by simp
  have hR : (k ^ 2 * R) ^ (-1 : ℤ) * (k ^ 2 * q) ^ (0 : ℤ) * k ^ (2 : ℤ) = R⁻¹ := by
    simp; field_simp
  have hq : (k ^ 2 * R) ^ (0 : ℤ) * (k ^ 2 * q) ^ (-1 : ℤ) * k ^ (2 : ℤ) = q⁻¹ := by
    simp; field_simp
  have ip := jet3 nt ns nk hd hR l ht (h.log_inv nR ha) (limit_inv_mul v nR)
  have iy := jet3 nt ns nk hd hq l ht (h.log_inv nq hb) (limit_inv_mul v nq)
  refine ⟨l.place, nt, ns, hr, hs, fun i => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 =>
    simp [firstJet, lastJet, bothJet, shift, wt, cap, jet, bothData, nk, HasLimit]
  | 4 => simpa [firstJet, lastJet, bothJet, shift, wt, cap, jet, bothData] using hx
  | 5 => exact ip 0
  | 6 => exact ip 1
  | 7 => exact ip 2
  | 8 => exact ip 3
  | 9 => exact ip 4
  | 10 => exact ip 5
  | 11 => exact ip 6
  | 12 => exact iy 0
  | 13 => exact iy 1
  | 14 => exact iy 2
  | 15 => exact iy 3
  | 16 => exact iy 4
  | 17 => exact iy 5
  | 18 => exact iy 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simp [cap, shift, jet, bothData, HasLimit]
  | i + 25 =>
    have hi : ¬i + 25 < 19 := by omega
    simp only [cap, shift, hi, ↓reduceIte, zpow_zero, one_mul]
    have he : bothData u X A B (i + 25) = u (i + 25) := by
      unfold bothData
      split_ifs <;> first | omega | rfl
    rw [he]; exact limit_const v _

end QS.PressurePlace.Face
