module

public import QS.Defs.IndependentClock
public import QS.Lib.ActiveClockFieldActivity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clock comparison for `IndependentClockDimension`. The two Taylor clocks have a common
positive power including the initial phase at the real center. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock IntermediateField LaurentSeries

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem pairClock_D (d : PressureData) (s : ℝ) :
    derivative ℂ (d.pairClockAt s) =
      HahnSeries.C (Complex.I * |d.profiles.n|) * d.pairClockAt s :=
  derivative_taylorLaurent_clock _

theorem pairClock_ne (d : PressureData) (s : ℝ) : d.pairClockAt s ≠ 0 :=
  taylorLaurent_clock_ne_zero _

theorem pairClock_mem (d : PressureData) (s : ℝ) : d.pairClockAt s ∈ d.pairClockField s :=
  mem_adjoin_simple_self ℂ _

theorem pairClock_transcendental (hn : d.profiles.n ≠ 0) (s : ℝ) :
    Transcendental ℂ (d.pairClockAt s) := by
  intro h
  have hb := mem_algebraicClosure_iff.mpr h
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ ℂ⸨X⸩), IntermediateField.mem_bot] at hb
  obtain ⟨c, hc⟩ := hb
  have hz : derivative ℂ (d.pairClockAt s) = 0 := by rw [← hc, algebraMap_C, derivative_C]
  rw [pairClock_D] at hz
  exact mul_ne_zero (HahnSeries.C_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hn))))
    (pairClock_ne d s) hz

private theorem clock_power (κ : ℝ) (s : ℝ) (m : ℕ) :
    taylorLaurent (fun l : ℝ => Complex.exp (Complex.I * κ * l)) s ^ m =
    taylorLaurent (fun l : ℝ => Complex.exp (Complex.I * ((m : ℝ) * κ : ℝ) * l)) s := by
  rw [taylorLaurent, ← map_pow, ← taylorSeries_pow (contDiff_clock κ).contDiffAt]
  unfold taylorLaurent
  congr 2
  funext l
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

theorem common_power {p : ℤ} {h : ℕ} (hg : 0 < d.profiles.g)
    (hw : IsReducedSpeed (d.profiles.g * d.profiles.n) p h) (s : ℝ) :
    d.pairClockAt s ^ h = d.clockAt s ^ p.natAbs := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast hw.2.1.ne'
  have he := congrArg abs ((eq_div_iff hh).mp hw.2.2.2)
  rw [abs_mul, abs_mul, abs_of_pos hg, abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ ↑h),
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at he
  have hf : (h : ℝ) * |d.profiles.n| = p.natAbs * d.profiles.g⁻¹ := by
    rw [← he]
    have := hg.ne'
    field_simp
  change taylorLaurent (fun l : ℝ => Complex.exp (Complex.I * |d.profiles.n| * l)) s ^ h =
    taylorLaurent (fun l : ℝ => Complex.exp (Complex.I * (d.profiles.g⁻¹ : ℝ) * l)) s ^ p.natAbs
  rw [clock_power, clock_power _ s p.natAbs, hf]

theorem reduced (hc : d.CompatibleOn J) (hs : s ∈ J) (ha : d.ActiveThroughAt s 2) :
    ∃ (p : ℤ) (h : ℕ), IsReducedSpeed (d.profiles.g * d.profiles.n) p h ∧
      (h = 1 ∨ h = 2) ∧ d.pairClockAt s ^ h = d.clockAt s ^ p.natAbs := by
  obtain ⟨j, m, hj, hm, ha⟩ := ha
  obtain ⟨_, _, p, h, hw, hh⟩ := active_support hc hs (hj.trans (by decide)) hm ha
  have hle := (Nat.le_of_dvd hm.1 hh).trans (hm.2.1.trans hj)
  have hpos := hw.2.1
  exact ⟨p, h, hw, by omega, common_power hc.1 hw s⟩

theorem compare_clocks {p : ℤ} {h : ℕ}
    (hw : IsReducedSpeed (d.profiles.g * d.profiles.n) p h)
    (hp : d.pairClockAt s ^ h = d.clockAt s ^ p.natAbs) (v : ℂ⸨X⸩) :
    Transcendental (d.clockField s) v ↔ Transcendental (d.pairClockField s) v := by
  have hξ : IsAlgebraic (d.clockField s) (d.pairClockAt s) := by
    apply IsAlgebraic.of_pow hw.2.1
    rw [hp]
    exact algebraic_of_mem (pow_mem (clock_mem d s) _)
  have hu : IsAlgebraic (d.pairClockField s) (d.clockAt s) := by
    apply IsAlgebraic.of_pow (Int.natAbs_pos.mpr hw.1)
    rw [← hp]
    exact algebraic_of_mem (pow_mem (pairClock_mem d s) _)
  exact ⟨fun h₁ h₂ => h₁ (algebraic_descend (algebraic_adjoin_le
    (S := {d.pairClockAt s}) (by rintro _ rfl; exact hξ)) h₂), fun h₂ h₁ => h₂ (algebraic_descend
      (algebraic_adjoin_le (S := {d.clockAt s}) (by rintro _ rfl; exact hu)) h₁)⟩

end QS.IndependentClock
