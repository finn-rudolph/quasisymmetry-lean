module

public import QS.Proofs.PlaceProjectionResidual
import Mathlib.Tactic.IntervalCases
import QS.Lib.CertSum

/-! The projection used in `ParticularPlaces`. Transfer the arclength
identity to the jet field at the specified center. All four bounds
hold on the very same remainder, with the same profile assignment. -/

@[expose] public section

namespace QS.PressurePlace.Lift

open Pressure PressureRowModel Rows Face Quartic Cert
open scoped ContDiff LaurentSeries

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

def coefficients (d : PressureData) (s : ℝ) (i : ℕ) : ℂ := (args d i s : ℂ)

theorem args_smooth (hr : d.RegularOn J) (i : ℕ) : ContDiffOn ℝ ∞ (args d i) J := by
  unfold args
  split
  · exact Quartic.smooth hr i
  · exact contDiffOn_vars (auxRegular hr) i

private theorem extended_tail (d : PressureData) (s : ℝ) (i : ℕ) :
    args d (25 + i) = fun _ => args d (25 + i) s := by
  unfold args
  split
  · rename_i hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj, Nat.add_comm]
    match j with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  · exact constant_tail (auxData d) s i

theorem extended_jet (hr : d.RegularOn J) (hs : s ∈ J) (hp : d.ParticularThrough J 3)
    (h : Curve (d.germField s) (d.coord s 0)) (i : ℕ) :
    (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (coefficients d s) i : ℂ⸨X⸩) =
      taylorAt (args d i) s := by
  by_cases hi : i < 25
  · rw [args, ite_eq_right (by omega), ← taylor_jet hr hs hp h i]
    interval_cases i <;> rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [extended_tail d s i, taylor_const, Nat.add_comm]
    rfl

theorem n_jet (hr : d.RegularOn J) (hs : s ∈ J) (hp : d.ParticularThrough J 3)
    (h4 : P4 d J) (hc : ∀ l ∈ J, Pressure.C d 4 3 l = 0)
    (h : Curve (d.germField s) (d.coord s 0)) :
    eval (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s)) rowN =
      eval (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (coefficients d s)) remainder := by
  have he : ∀ l ∈ J, inputValue (auxData d) rowN l = PressureInput.val (args d) l remainder := by
    intro l hl
    apply sub_eq_zero.mp
    rw [n_residual hr h4 hl, hc l hl, mul_zero]
  have ht := taylor_congr (s := s)
    (f := fun l => eval (fun i => vars (auxData d) i l) rowN)
    (g := fun l => eval (fun i => args d i l) remainder)
    (Filter.eventually_of_mem (hr.isOpen.mem_nhds hs) he)
  have hu := fun i => (contDiffOn_vars (auxRegular hr) i).contDiffAt (hr.isOpen.mem_nhds hs)
  have hv := fun i => (args_smooth hr i).contDiffAt (hr.isOpen.mem_nhds hs)
  rw [(transfer_eval hu rowN).2, (transfer_eval hv remainder).2] at ht
  apply (d.germField s).val.injective
  rw [map_eval, map_eval]
  change eval (fun i =>
    (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s) i : ℂ⸨X⸩)) rowN =
      eval (fun i =>
        (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (coefficients d s) i : ℂ⸨X⸩)) remainder
  rw [funext (taylor_jet hr hs hp h), funext (extended_jet hr hs hp h)]
  exact ht

theorem projection (hr : d.RegularOn J) (hs : s ∈ J) (hp : d.ParticularThrough J 3)
    (h5 : P5 d J) (h : Curve (d.germField s) (d.coord s 0)) :
    NProjection h (constants d s) (d.germX s) (d.coord s 2) (d.coord s 3) :=
  ⟨coefficients d s, remainder, finite_degree, speed_degrees, total_degree,
    n_jet hr hs hp h5.1 (fun l hl => (h5.2 l hl).2.1) h⟩

end

end QS.PressurePlace.Lift
