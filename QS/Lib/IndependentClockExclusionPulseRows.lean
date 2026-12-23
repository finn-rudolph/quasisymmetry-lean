module

public import QS.Lib.IndependentClockExclusionPulseRange
public import QS.Lib.IndependentClockExclusionPulseTilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Evaluate the combination using the actual Taylor rows. The check
about its support is isolated in the argument of source_mem. -/

public section

namespace QS.ClockExclusion.Series.Pulse

open ActiveClock PressurePlace PressurePlace.Face Packed

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

omit [CharZero K] in
theorem sum_zero {l : List (Formula × Packed)}
    (he : ∀ c ∈ l, Gives y c.2 0) : Gives y (combined l) 0 := by
  intro hh
  rw [combined,collect_val hh,List.map_map]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  have hv := (pack_val c.1).mul (he c hc)
  rw [mul_zero] at hv
  exact hv (List.all_eq_true.mp hh _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

theorem vanish (h : Kinematics y) (r : FiniteRows y) :
    Gives y (combined multiples) 0 := by
  apply sum_zero
  simp only [multiples,List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact r.n5 5 le_rfl
  · exact r.m6 6 le_rfl
  · exact r.m6 5 (by decide)
  · exact r.q4 5 (by decide)
  · exact r.q4 4 (by decide)
  · have he := pack_val (y := y) r5
    rw [fifth h r.toEarly] at he
    exact he
  · have he := pack_val (y := y) r4
    rw [fourth h r.toEarly] at he
    exact he
  · exact r.n5 3 (by decide)
  exact r.q4 3 (by decide)

theorem leftover_zero (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) (hj : y 29 = 0) :
    leftover.val y = 0 := by
  have hp := Cubic.pivot h r hb hd
  rw [hj,mul_zero,zero_div,sub_zero] at hp
  have hu : Cubic.E₀.val y = E y := by simp [Cubic.E₀,E,Formula.val,sub_eq_add_neg]
  have hh : defect.val y = 0 := by
    simp only [defect,B,Edge.prod,Edge.sum,Formula.val,val_power,hu]
    push_cast
    linear_combination 60*hp
  simp only [leftover,Edge.prod,Formula.val,hh,mul_zero]

theorem source_mem (hc : onlyScalars (normal residual) = true)
    (h : Kinematics y) (r : FiniteRows y) (hb : y 26 = 0)
    (hd : D y = 12*E y+7) (hj : y 29 = 0)
    {I : Subfield K} (hf : ∀ i, fixed i → y i ∈ I) : source.val y ∈ I := by
  have he := original hc h (Initial.tilt h r.toEarly) (by
    intro c hmem
    rcases List.mem_append.mp hmem with hm|hm
    · exact modes h r.toEarly c hm
    exact Cubic.last_data h r.toEarly hb hd hj c hm) hf
  have hp := (vanish h r).add (pack_val (Formula.add leftover source)).neg
  rw [Formula.val,leftover_zero h r hb hd hj,zero_add,zero_add] at hp
  have hr : val y residual = -source.val y := hp (ok_base (Bool.and_eq_true_iff.mp hc).1)
  rw [hr] at he
  exact I.neg_mem_iff.mp he

end QS.ClockExclusion.Series.Pulse
