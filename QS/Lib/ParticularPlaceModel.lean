module

public import QS.Lib.ParticularPlaceEval
import Mathlib.Tactic.IntervalCases

/-! The `PressureRowModel` variable ordering for the actual lower germs. Slots 19–24
vanish by particularity and slots 31–34 have their unrestricted meanings
from ParticularPlaceInputs. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open Cert Pressure PressureRowModel
open scoped ContDiff LaurentSeries Topology

noncomputable section

variable {s : ℝ} {d : PressureData} {U : Set ℝ}
  {F : IntermediateField ℂ ℂ⸨X⸩} {k : F}

def jet (h : Curve F k) (x p Y : F) (c : ℕ → ℂ) : ℕ → F
  | 0 => k
  | 1 => k⁻¹
  | 4 => x
  | 5 => p
  | 6 => h.diff p
  | 7 => h.diff (h.diff p)
  | 8 => h.diff^[3] p
  | 9 => h.diff^[4] p
  | 10 => h.diff^[5] p
  | 11 => h.diff^[6] p
  | 12 => Y
  | 13 => h.diff Y
  | 14 => h.diff (h.diff Y)
  | 15 => h.diff^[3] Y
  | 16 => h.diff^[4] Y
  | 17 => h.diff^[5] Y
  | 18 => h.diff^[6] Y
  | 19 | 20 | 21 | 22 | 23 | 24 => 0
  | i => algebraMap ℂ F (c i)

def constants (d : PressureData) (s : ℝ) (i : ℕ) : ℂ := (vars (auxData d) i s : ℂ)

theorem constant_tail (d : PressureData) (s : ℝ) (i : ℕ) :
    vars d (25 + i) = fun _ => vars d (25 + i) s := by
  rw [Nat.add_comm]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | _ + 14 => rfl

theorem taylor_absent (hr : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3)
    {j m : ℕ} (hj : j ≤ 3) (hjm : TransportPairs.slot j m) :
    taylorAt (d.modes.a j m) s = 0 ∧ taylorAt (d.modes.b j m) s = 0 := by
  have he := hp j m hj hjm
  constructor
  · rw [taylor_congr (g := fun _ => (0 : ℝ)) (Filter.eventually_of_mem
      (hr.isOpen.mem_nhds hs) (fun l hl => (he l hl).1)),
      taylor_const, Complex.ofReal_zero, map_zero]
  · rw [taylor_congr (g := fun _ => (0 : ℝ)) (Filter.eventually_of_mem
      (hr.isOpen.mem_nhds hs) (fun l hl => (he l hl).2)),
      taylor_const, Complex.ofReal_zero, map_zero]

theorem taylor_jet (hr : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3)
    (h : Curve (d.germField s) (d.coord s 0)) (i : ℕ) :
    (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s) i : ℂ⸨X⸩) =
      taylorAt (vars (auxData d) i) s := by
  by_cases hi : i < 25
  · have h1 := taylor_absent hr hs hp (j := 1) (m := 1) (by decide) (by unfold TransportPairs.slot; decide)
    have h2 := taylor_absent hr hs hp (j := 2) (m := 2) (by decide) (by unfold TransportPairs.slot; decide)
    have h3 := taylor_absent hr hs hp (j := 3) (m := 1) (by decide) (by unfold TransportPairs.slot; decide)
    have h4 := taylor_absent hr hs hp (j := 3) (m := 3) (by decide) (by unfold TransportPairs.slot; decide)
    have hi' := taylor_inv (hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)) (hr.positive s hs).ne'
    interval_cases i <;>
      simp only [jet, constants, vars, auxData, Function.iterate_succ_apply', Function.iterate_zero_apply,
        Curve.coe_diff, taylor_k, taylor_x, taylor_p, taylor_Y, taylor_deriv, taylor_const, hi',
        h1.1, h1.2, h2.1, h2.2, h3.1, h4.1] <;> rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    have e := constant_tail (auxData d) s i
    rw [e, taylor_const]
    rw [Nat.add_comm]
    rfl

theorem jet_zero (hr : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3)
    (h : Curve (d.germField s) (d.coord s 0)) {P : CPoly}
    (hz : ∀ l ∈ U, inputValue (auxData d) P l = 0) :
    eval (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s)) P = 0 := by
  apply (d.germField s).val.injective
  rw [map_eval, map_zero]
  have he := funext (taylor_jet hr hs hp h)
  change eval (fun i =>
    (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s) i : ℂ⸨X⸩)) P = 0
  rw [he]
  exact eval_germ hr hs hz

end

end QS.PressurePlace.Rows
