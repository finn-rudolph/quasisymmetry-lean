module

public import QS.Proofs.PlaceZeroSignedQuarticMove
public import QS.Lib.PlaceProjectionInputs
public import QS.Lib.ParticularPlaceModel
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Taylor transfer at the particular seed. The new transported modes
vanish. The seventh derivatives transfer by the same Taylor map. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Quartic

open scoped ContDiff
open Cert Rows PressureInput PressureRowModel PressureQuartic

noncomputable section

open scoped LaurentSeries
open Pressure
open QS.PressurePlace.Quartic (expanded expanded_lt)

variable {d : PressureData} {U : Set ℝ} {s : ℝ}

def extra (d : PressureData) (s : ℝ) (i : ℕ) : ℂ :=
  if i < 39 then constants d s i
  else if i = 40 ∨ i = 41 then 0 else (expanded d i s : ℂ)

theorem taylorE (h : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3)
    (c : Curve (d.germField s) (d.coord s 0)) (i : ℕ) (hi : i ≠ 42) (hj : i ≠ 43) :
    (jet c (d.germX s) (d.coord s 2) (d.coord s 3) (extra d s) i : ℂ⸨X⸩) =
      taylorAt (expanded d i) s := by
  by_cases h0 : i < 39
  · rw [expanded_lt h0, ← taylor_jet h hs hp c i]
    match i with
    | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
    | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
    | 2 | 3 => rfl
    | i + 25 =>
      change ((algebraMap ℂ _ (extra d s (i+25))) : ℂ⸨X⸩) = _
      rw [extra, ite_eq_left h0]
      rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h0)
  rw [Nat.add_comm] at hi hj ⊢
  match i with
  | 1 =>
    rw [show taylorAt (expanded d (1+39)) s = 0 from
      (taylor_absent h hs hp (by decide) slot_three_one').2]
    simp [jet, extra]
  | 2 =>
    rw [show taylorAt (expanded d (2+39)) s = 0 from
      (taylor_absent h hs hp (by decide) slot_three_three').2]
    simp [jet, extra]
  | 3 | 4 => contradiction
  | 0 | 5 | 6 | 7 | 8 | _ + 9 =>
    simp only [expanded, vars4, vars, taylor_const]
    rfl

theorem taylor7 (h : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3)
    (c : Curve (d.germField s) (d.coord s 0)) (i : ℕ) :
    (jet7 c (d.germX s) (d.coord s 2) (d.coord s 3) (extra d s) i : ℂ⸨X⸩) =
      taylorAt (expanded d i) s := by
  by_cases hi : i = 42
  · subst i
    simp only [jet7, put7, ↓reduceIte, expanded, vars4, Function.iterate_succ_apply',
      Function.iterate_zero_apply, Curve.coe_diff, taylor_p, taylor_deriv]
    rfl
  by_cases hj : i = 43
  · subst i
    simp only [jet7, put7, hi, ↓reduceIte, expanded, vars4, Function.iterate_succ_apply',
      Function.iterate_zero_apply, Curve.coe_diff, taylor_Y, taylor_deriv]
    rfl
  simp only [jet7, put7, hi, hj, ↓reduceIte]
  exact taylorE h hs hp c i hi hj

theorem jetE_zero (h : d.RegularOn U) (hs : s ∈ U)
    (hp : d.ParticularThrough U 3) (c : Curve (d.germField s) (d.coord s 0))
    {P : CPoly} (hz : ∀ l ∈ U, val (expanded d) l P = 0) :
    eval (jet7 c (d.germX s) (d.coord s 2) (d.coord s 3) (extra d s)) P = 0 := by
  apply (d.germField s).val.injective
  rw [map_eval, map_zero]
  have hu : ∀ i, ContDiffAt ℝ ∞ (expanded d i) s := fun i =>
    (QS.PressurePlace.Quartic.smooth h i).contDiffAt (h.isOpen.mem_nhds hs)
  have he := taylor_congr (f := fun l => eval (fun i => expanded d i l) P)
    (g := fun _ => 0) (Filter.eventually_of_mem (h.isOpen.mem_nhds hs) hz)
  change eval (fun i =>
    (jet7 c (d.germX s) (d.coord s 2) (d.coord s 3) (extra d s) i : ℂ⸨X⸩)) P = 0
  rw [funext (taylor7 h hs hp c)]
  rwa [(transfer_eval hu P).2, taylor_const, Complex.ofReal_zero, map_zero] at he

end

end QS.PressurePlace.SignedZero.Quartic
