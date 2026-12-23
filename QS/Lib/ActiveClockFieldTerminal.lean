module

public import QS.Lib.ActiveClockFieldRemoval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover both phases from the terminal C columns of the pressure recurrence,
without an expansion at a place of the clock field. -/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries Filter Topology

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {m r : ℕ}
  {E : Subalgebra ℂ ℂ⸨X⸩}

theorem quadratic_pair (hr : d.RegularOn J) (hs : s ∈ J) (hi : HasIncrementsOn d J)
    (h : TaylorRowsThrough d s r) (hr2 : 2 ≤ r) (a : DiskData d E s 1) :
    d.modes.a 2 2 ∈ germs E s ∧ d.modes.b 2 2 ∈ germs E s := by
  apply pair_of_sine a.stable hr hs (by decide) (by unfold TransportPairs.slot; decide)
  have h₂ := a.delta_mem hr hs h hr2 2 le_rfl (by decide)
  refine mem_congr (mul_mem (constant_mem (-2)) h₂) ?_
  filter_upwards [hr.isOpen.mem_nhds hs] with l hl
  rw [Pi.mul_apply, (hi.quadratic l hl).2]
  ring

/-- Differentiating the second column separates the two cubic frequencies
when it is combined with the third column. -/
theorem cubic_column_deriv (hr : d.RegularOn J) (hi : HasIncrementsOn d J)
    {l : ℝ} (hl : l ∈ J) :
    deriv (deltaC d 4 2) l = d.profiles.n * (d.modes.a 3 1 l - 27 * d.modes.a 3 3 l) / 5 := by
  have he : deltaC d 4 2 =ᶠ[𝓝 l] fun t => (d.modes.b 3 1 t - 9 * d.modes.b 3 3 t) / 5 :=
    eventually_of_mem (hr.isOpen.mem_nhds hl) fun t ht => (hi.cubic t ht).2.1
  have h₁ := hr.modes 3 1 (by decide) (by unfold TransportPairs.slot; decide)
  have h₃ := hr.modes 3 3 (by decide) (by unfold TransportPairs.slot; decide)
  have hb := (h₁.2.1.contDiffAt (hr.isOpen.mem_nhds hl)).differentiableAt (by simp)
  have he' := (h₃.2.1.contDiffAt (hr.isOpen.mem_nhds hl)).differentiableAt (by simp)
  rw [he.deriv_eq, deriv_div_const, deriv_fun_sub hb (he'.const_mul 9),
    deriv_const_mul _ he', (h₁.2.2 l hl).2, (h₃.2.2 l hl).2]
  push_cast
  ring

theorem cubic_pairs (hr : d.RegularOn J) (hs : s ∈ J) (hi : HasIncrementsOn d J)
    (h : TaylorRowsThrough d s r) (hr3 : 3 ≤ r) (a : DiskData d E s 2)
    (hm : TransportPairs.slot 3 m) :
    d.modes.a 3 m ∈ germs E s ∧ d.modes.b 3 m ∈ germs E s := by
  have h₂ := a.delta_mem hr hs h hr3 2 le_rfl (by decide)
  have h₃ := a.delta_mem hr hs h hr3 3 (by decide) (by decide)
  have h₃₃ : d.modes.a 3 3 ∈ germs E s := by
    refine mem_congr (div_const_mem (add_mem (div_const_mem (deriv_mem a.stable h₂)
      d.profiles.n) h₃) (-24 / 5)) ?_
    filter_upwards [hr.isOpen.mem_nhds hs] with l hl
    rw [Pi.add_apply, cubic_column_deriv hr hi hl, (hi.cubic l hl).2.2]
    have hn := hr.transverse
    field_simp
    ring
  apply pair_of_cosine a.stable hr hs (by decide) hm
  have he : m = 1 ∨ m = 3 := by unfold TransportPairs.slot at hm; omega
  rcases he with rfl | rfl
  · refine mem_congr (sub_mem (mul_mem (constant_mem 3) h₃₃)
      (mul_mem (constant_mem 5) h₃)) ?_
    filter_upwards [hr.isOpen.mem_nhds hs] with l hl
    simp only [Pi.sub_apply, Pi.mul_apply, (hi.cubic l hl).2.2]
    ring
  · exact h₃₃

theorem quartic_pairs (hr : d.RegularOn J) (hs : s ∈ J) (hi : HasIncrementsOn d J)
    (h : TaylorRowsThrough d s r) (hr4 : 4 ≤ r) (a : DiskData d E s 3)
    (hm : TransportPairs.slot 4 m) :
    d.modes.a 4 m ∈ germs E s ∧ d.modes.b 4 m ∈ germs E s := by
  have h₂ := a.delta_mem hr hs h hr4 2 le_rfl (by decide)
  have h₄ := a.delta_mem hr hs h hr4 4 (by decide) (by decide)
  have h₄₄ : d.modes.b 4 4 ∈ germs E s := by
    refine mem_congr (div_const_mem h₂ (-4)) ?_
    filter_upwards [hr.isOpen.mem_nhds hs] with l hl
    rw [(hi.quartic l hl).2.1]
    ring
  apply pair_of_sine a.stable hr hs (by decide) hm
  have he : m = 2 ∨ m = 4 := by unfold TransportPairs.slot at hm; omega
  rcases he with rfl | rfl
  · refine mem_congr (sub_mem (mul_mem (constant_mem 2) h₄₄)
      (mul_mem (constant_mem 3) h₄)) ?_
    filter_upwards [hr.isOpen.mem_nhds hs] with l hl
    simp only [Pi.sub_apply, Pi.mul_apply, (hi.quartic l hl).2.2.2]
    ring
  · exact h₄₄

end QS.ActiveClock
