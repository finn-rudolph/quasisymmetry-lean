module

public import QS.Lib.ActiveClockFieldModes
import QS.Lib.TaylorFieldReal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Activity is detected by the formal oscillator, and the clock can be
recovered algebraically from one nonzero pair in a common subfield. -/

public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {j m : ℕ}

theorem taylor_coeff_zero (f : ℝ → ℝ) (s : ℝ) :
    (taylorAt f s).coeff 0 = (f s : ℂ) := by
  rw [taylor_real, realToLaurent_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
    coeff_coe_powerSeries, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_taylorSeries]
  rfl

theorem oscillator_norm (hr : d.RegularOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) :
    taylorAt (d.modes.a j m) s ^ 2 + taylorAt (d.modes.b j m) s ^ 2 =
      HahnSeries.C ((d.modes.a j m s ^ 2 + d.modes.b j m s ^ 2 : ℝ) : ℂ) := by
  obtain ⟨ha, hb, _⟩ := hr.modes _ _ hj hm
  have ha' := ha.contDiffAt (hr.isOpen.mem_nhds hs)
  have hb' := hb.contDiffAt (hr.isOpen.mem_nhds hs)
  let f := fun l => d.modes.a j m l ^ 2 + d.modes.b j m l ^ 2
  have hf : taylorAt f s =
      taylorAt (d.modes.a j m) s ^ 2 + taylorAt (d.modes.b j m) s ^ 2 := by
    unfold f
    rw [taylor_add (ha'.pow 2) (hb'.pow 2), taylor_pow ha', taylor_pow hb']
  have hd : derivative ℂ (taylorAt f s) = 0 := by
    obtain ⟨da, db⟩ := oscillator_D hr hs hj hm
    rw [hf, map_add, sq, sq, derivative_mul, derivative_mul, da, db]
    ring
  rw [← hf]
  exact ((derivative_eq_zero_iff _).mp hd).trans (congrArg HahnSeries.C (taylor_coeff_zero f s))

theorem inactive_zero (hr : d.RegularOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) (ha : ¬d.modes.ActiveAt s j m) :
    taylorAt (d.modes.a j m) s = 0 ∧ taylorAt (d.modes.b j m) s = 0 := by
  have h := oscillator_norm hr hs hj hm
  have hz : d.modes.a j m s ^ 2 + d.modes.b j m s ^ 2 = 0 :=
    le_antisymm (le_of_not_gt ha) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hz, Complex.ofReal_zero, map_zero, taylor_real, taylor_real] at h
  have he := not_not.mp (mt realToLaurent_sq_add_sq_ne_zero (not_not.mpr h))
  rw [taylor_real, taylor_real, he.1, he.2, map_zero]
  exact ⟨rfl, rfl⟩

theorem active_support (hc : d.CompatibleOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) (ha : d.modes.ActiveAt s j m) :
    d.profiles.j₂ = 0 ∧ d.profiles.j₄ = 0 ∧
      ∃ (p : ℤ) (h : ℕ), IsReducedSpeed (d.profiles.g * d.profiles.n) p h ∧ h ∣ m := by
  have h0 : ¬d.modes.AbsentOn J j m := by
    intro h
    obtain ⟨a, b⟩ := h s hs
    simp [TransportPairs.ActiveAt, a, b] at ha
  obtain ⟨_, _, h | ⟨he, hf, p, h, hw, hdiv⟩⟩ := hc
  · exact (h0 (h j m hj hm)).elim
  exact ⟨he, hf, p, h, hw, by_contra fun hn => h0 (hdiv _ _ hj hm hn)⟩

theorem active_eigen_ne (hr : d.RegularOn J) (hs : s ∈ J) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) (ha : d.modes.ActiveAt s j m) :
    taylorAt (d.modes.a j m) s + HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s ≠ 0 := by
  have hI : (HahnSeries.C Complex.I : ℂ⸨X⸩) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have h := oscillator_norm hr hs hj hm
  intro hz
  rw [eq_neg_of_add_eq_zero_left hz] at h
  have he : HahnSeries.C ((d.modes.a j m s ^ 2 + d.modes.b j m s ^ 2 : ℝ) : ℂ) = (0 : ℂ⸨X⸩) := by
    rw [← h]
    ring_nf
    rw [hI]
    ring
  exact HahnSeries.C_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ha)) he

theorem frequency_ne (hr : d.RegularOn J) (hm : TransportPairs.slot j m) :
    (HahnSeries.C (m * (d.profiles.n : ℂ)) : ℂ⸨X⸩) ≠ 0 :=
  HahnSeries.C_ne_zero (mul_ne_zero (by exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt hm.1))
    (Complex.ofReal_ne_zero.mpr hr.transverse))

theorem algebraic_of_zpow_mem {A : IntermediateField ℂ ℂ⸨X⸩} {u : ℂ⸨X⸩} {z : ℤ}
    (hz : z ≠ 0) (hm : u ^ z ∈ A) : IsAlgebraic A u := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast] at hm
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero (by simpa using hz)) (algebraic_of_mem hm)
  · rw [zpow_neg, zpow_natCast, inv_mem_iff] at hm
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero (by simpa using hz)) (algebraic_of_mem hm)

theorem active_signed (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) (ha : d.modes.ActiveAt s j m) :
    ∃ (z : ℤ) (a : ℂ), z ≠ 0 ∧ HahnSeries.C a ≠ (0 : ℂ⸨X⸩) ∧
      taylorAt (d.modes.a j m) s + HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s =
        HahnSeries.C a * d.clockAt s ^ z ∧
      taylorAt (d.modes.a j m) s - HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s =
        HahnSeries.C (starRingEnd ℂ a) * d.clockAt s ^ (-z) := by
  obtain ⟨_, _, p, h, hw, hh⟩ := active_support hc hs hj hm ha
  obtain ⟨z, a, he, he'⟩ := signed_modes hr hs hj hm hc.1 hw hh
  have hv := active_eigen_ne hr hs hj hm ha
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, mul_one] at he
    have hd := oscillator_eigen hr hs hj hm
    dsimp only at hd
    rw [he, derivative_C, ← he, map_mul _ Complex.I] at hd
    exact mul_ne_zero (mul_ne_zero (HahnSeries.C_ne_zero Complex.I_ne_zero)
      (frequency_ne hr hm)) hv hd.symm
  exact ⟨z, a, hz, left_ne_zero_of_mul (he ▸ hv :
    HahnSeries.C a * d.clockAt s ^ z ≠ 0), he, he'⟩

theorem clock_of_pair_mem (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hj : j ≤ 4) (hm : TransportPairs.slot j m) (ha : d.modes.ActiveAt s j m)
    {A : IntermediateField ℂ ℂ⸨X⸩} (ma : taylorAt (d.modes.a j m) s ∈ A)
    (mb : taylorAt (d.modes.b j m) s ∈ A) : IsAlgebraic A (d.clockAt s) := by
  obtain ⟨z, a, hz, hne, he, _⟩ := active_signed hr hc hs hj hm ha
  have hmem := A.div_mem (A.add_mem ma (A.mul_mem (C_mem A Complex.I) mb)) (C_mem A a)
  rw [he, mul_div_cancel_left₀ _ hne] at hmem
  exact algebraic_of_zpow_mem hz hmem

end QS.ActiveClock
