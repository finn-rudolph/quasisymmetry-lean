module

public import QS.Proofs.IndependentClockDimensionClock
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Write both phases on the common clock. For negative n invert the
clock once, so that the eigenvalue uses the usual imaginary unit. -/

@[expose] public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock IntermediateField LaurentSeries

noncomputable section

def signedClock (d : PressureData) (s : ℝ) : ℂ⸨X⸩ :=
  if d.profiles.n < 0 then (d.pairClockAt s)⁻¹ else d.pairClockAt s

theorem signed_ne (d : PressureData) (s : ℝ) : signedClock d s ≠ 0 := by
  unfold signedClock
  split
  · exact inv_ne_zero (pairClock_ne d s)
  · exact pairClock_ne d s

theorem signed_mem (d : PressureData) (s : ℝ) : signedClock d s ∈ d.pairClockField s := by
  unfold signedClock
  split
  · exact inv_mem (pairClock_mem d s)
  · exact pairClock_mem d s

theorem signed_conj (d : PressureData) (s : ℝ) :
    laurentConj (signedClock d s) = (signedClock d s)⁻¹ := by
  have hc : laurentConj (d.pairClockAt s) = (d.pairClockAt s)⁻¹ := laurentConj_clock _
  unfold signedClock
  split
  · rw [map_inv₀, hc]
  · exact hc

theorem signed_D (d : PressureData) (s : ℝ) :
    derivative ℂ (signedClock d s) =
      HahnSeries.C (Complex.I * d.profiles.n) * signedClock d s := by
  unfold signedClock
  split
  next hn =>
    have h := pairClock_ne d s
    rw [derivative_inv h, pairClock_D, abs_of_neg hn, Complex.ofReal_neg, mul_neg,
      map_neg]
    field_simp
  next hn => rw [pairClock_D, abs_of_nonneg (le_of_not_gt hn)]

theorem signed_power_D (d : PressureData) (s : ℝ) (m : ℕ) :
    derivative ℂ (signedClock d s ^ m) =
      HahnSeries.C (Complex.I * (m * (d.profiles.n : ℂ))) * signedClock d s ^ m := by
  cases m with
  | zero => rw [pow_zero, derivative_one, Nat.cast_zero, zero_mul, mul_zero, map_zero, zero_mul]
  | succ m =>
    rw [derivative_pow, signed_D, pow_succ]
    simp only [map_mul, map_natCast, Nat.cast_succ, map_add, map_one]
    ring

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {j m : ℕ}

theorem signed_pair (hr : d.RegularOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) :
    ∃ c : ℂ,
      taylorAt (d.modes.a j m) s + HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s =
        HahnSeries.C c * signedClock d s ^ m ∧
      taylorAt (d.modes.a j m) s - HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s =
        HahnSeries.C (starRingEnd ℂ c) * (signedClock d s)⁻¹ ^ m := by
  obtain ⟨c, hc⟩ := eigen_multiple (pow_ne_zero m (signed_ne d s))
    (signed_power_D d s m) (oscillator_eigen hr hs hj hm)
  refine ⟨c, hc, ?_⟩
  have hconj (z : ℂ) : laurentConj (HahnSeries.C z) = HahnSeries.C (starRingEnd ℂ z) := by
    ext i
    simp only [coeff_laurentMap, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp
  have he := congrArg laurentConj hc
  rw [map_add, map_mul, map_mul, map_pow, signed_conj, hconj, hconj, Complex.conj_I, map_neg,
    taylor_real, taylor_real, laurentConj_realToLaurent, laurentConj_realToLaurent] at he
  rw [← he, taylor_real, taylor_real]
  ring

theorem pair_phases_mem (hr : d.RegularOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) :
    taylorAt (d.modes.a j m) s ∈ d.pairClockField s ∧
    taylorAt (d.modes.b j m) s ∈ d.pairClockField s := by
  obtain ⟨c, hp, hm⟩ := signed_pair hr hs hj hm
  apply phases_mem
  · rw [hp]
    exact mul_mem (C_mem _ _) (pow_mem (signed_mem d s) _)
  · rw [hm]
    exact mul_mem (C_mem _ _) (pow_mem (inv_mem (signed_mem d s)) _)

/-- Choosing a phase on the boundary of the norm-pole chart does not
require the actual germ to have zero cosine at its center. -/
theorem phase_zero (c : ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ c*t + starRingEnd ℂ c * t⁻¹ = 0 := by
  by_cases hc : c = 0
  · exact ⟨1, one_ne_zero, by simp [hc]⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-starRingEnd ℂ c / c) (by decide : 0 < 2)
  have hn : t ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    exact div_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hc)) hc ht.symm
  refine ⟨t, hn, ?_⟩
  apply mul_right_cancel₀ hn
  rw [add_mul, mul_assoc c, ← sq, ht, mul_div_cancel₀ _ hc, inv_mul_cancel_right₀ hn,
    zero_mul, neg_add_cancel]

end

end QS.IndependentClock
