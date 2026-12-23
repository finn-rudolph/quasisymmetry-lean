module

public import QS.Lib.ParticularPlaceLimits
public import QS.Lib.CertCheck
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Reading the top part of a polynomial in two simultaneous weight
filtrations. The second one allows exact open-edge tests between
two endpoint weights, even for ramified germs. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert
open scoped LaurentSeries WithZero

/-- The pressure row model has 19 potentially nonconstant slots, indexed 0 through 18. -/
def cap (w : ℕ → ℤ) (i : ℕ) := if i < 19 then w i else 0

def degN (w : ℕ → ℤ) (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => degN w m i + w i * (digit m i : ℤ)

def deg (w : ℕ → ℤ) (m : ℕ) := degN w m 19

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s : F} {v : Valuation F ℤᵐ⁰}

theorem mono_mul (f g : ℕ → F) (m : ℕ) :
    mono (fun i => f i * g i) m = mono f m * mono g m := by
  simp only [mono, mul_pow, Finset.prod_mul_distrib]

theorem mono_weight (ht : t ≠ 0) (w : ℕ → ℤ) (m : ℕ) :
    mono (fun i => t ^ cap w i) m = t ^ deg w m := by
  have he (n : ℕ) :
      (∏ i ∈ Finset.range n, (t ^ w i) ^ digit m i) = t ^ degN w m n := by
    induction n with
    | zero => simp [degN]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, degN, zpow_add₀ ht, zpow_mul, zpow_natCast]
  rw [mono_eq_prod _ (le_max_left m 19), deg, ← he]
  have ha : (∏ i ∈ Finset.range 19, (t ^ cap w i) ^ digit m i) =
      ∏ i ∈ Finset.range 19, (t ^ w i) ^ digit m i := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    simp [cap, Finset.mem_range.mp hi]
  rw [← ha]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 19))
  intro i _ hi
  simp [cap, show ¬i < 19 by simpa using hi]

theorem limit_mono (hv : IsPlace v) {z : ℕ → F} {a : ℕ → ℂ}
    (hz : ∀ i, HasLimit v (z i) (a i)) (m : ℕ) : HasLimit v (mono z m) (mono a m) := by
  have he (n : ℕ) : HasLimit v (∏ i ∈ Finset.range n, z i ^ digit m i)
      (∏ i ∈ Finset.range n, a i ^ digit m i) := by
    induction n with
    | zero => simp [HasLimit]
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ih.mul ((hz n).pow hv _) hv
  exact he m

theorem factor_limit (hv : IsPlace v) (ht : v t < 1) {A a : ℤ} (ha : a ≤ A) :
    HasLimit v (t ^ (A - a)) (if a = A then 1 else 0) := by
  rcases ha.eq_or_lt with h | h
  · simp [h, HasLimit]
  have hh := (limit_zero.mpr ht).pow hv (A - a).toNat
  simp only [h.ne, ↓reduceIte]
  rwa [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h.le),
    zero_pow (show (A - a).toNat ≠ 0 by omega)] at hh

structure Chart (v : Valuation F ℤᵐ⁰) (t s : F) (w u : ℕ → ℤ) (z : ℕ → F) (a : ℕ → ℂ) : Prop where
  place : IsPlace v
  nt : t ≠ 0
  ns : s ≠ 0
  st : v t < 1
  ss : v s < 1
  limits : ∀ i, HasLimit v (t ^ cap w i * (s ^ cap u i * z i)) (a i)

theorem Chart.limit {z : ℕ → F} {a : ℕ → ℂ} {w u : ℕ → ℤ}
    (l : Chart v t s w u z a) {A B : ℤ} {m : ℕ} (ha : deg w m ≤ A) (hb : deg u m ≤ B) :
    HasLimit v (t ^ A * (s ^ B * mono z m))
      (if deg w m = A ∧ deg u m = B then mono a m else 0) := by
  have hm := limit_mono l.place l.limits m
  rw [mono_mul, mono_mul, mono_weight l.nt, mono_weight l.ns] at hm
  have he := (factor_limit l.place l.st ha).mul ((factor_limit l.place l.ss hb).mul hm
    l.place) l.place
  rw [show t ^ (A - deg w m) * (s ^ (B - deg u m) *
      (t ^ deg w m * (s ^ deg u m * mono z m))) = t ^ A * (s ^ B * mono z m) by
    rw [mul_left_comm (s ^ _), ← mul_assoc, ← zpow_add₀ l.nt, sub_add_cancel,
      ← mul_assoc (s ^ _), ← zpow_add₀ l.ns, sub_add_cancel]] at he
  by_cases hw : deg w m = A <;> by_cases hu : deg u m = B <;> simpa [hw, hu] using he

end QS.PressurePlace.Face
