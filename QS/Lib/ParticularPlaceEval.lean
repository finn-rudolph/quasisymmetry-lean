module

public import QS.Lib.ParticularPlaceFormula
public import QS.Lib.ParticularPlaceInputs
import QS.Lib.CertSum
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Taylor transfer for an arbitrary certificate polynomial. -/

public section

namespace QS.PressurePlace.Rows

open Cert Pressure PressureRowModel
open scoped ContDiff LaurentSeries Topology

variable {s : ℝ} {u : ℕ → ℝ → ℝ}

theorem transfer_prod (hu : ∀ i, ContDiffAt ℝ ∞ (u i) s) (N : ℕ) :
    ContDiffAt ℝ ∞ (fun l => ∏ i ∈ Finset.range N, u i l) s ∧
      taylorAt (fun l => ∏ i ∈ Finset.range N, u i l) s =
        ∏ i ∈ Finset.range N, taylorAt (u i) s := by
  induction N with
  | zero => simp [taylor_const, contDiffAt_const]
  | succ N ih =>
    simp only [Finset.prod_range_succ]
    exact ⟨ih.1.mul (hu N), by rw [taylor_mul ih.1 (hu N), ih.2]⟩

theorem transfer_term (hu : ∀ i, ContDiffAt ℝ ∞ (u i) s) (m : ℕ) (c : ℤ) :
    ContDiffAt ℝ ∞ (fun l => (c : ℝ) * mono (fun i => u i l) m) s ∧
      taylorAt (fun l => (c : ℝ) * mono (fun i => u i l) m) s =
        (c : ℂ⸨X⸩) * mono (fun i => taylorAt (u i) s) m := by
  have hh := transfer_prod (u := fun i l => u i l ^ digit m i)
    (fun i => (hu i).pow _) m
  unfold mono
  refine ⟨contDiffAt_const.mul hh.1, ?_⟩
  rw [taylor_mul contDiffAt_const hh.1, taylor_const, Complex.ofReal_intCast, map_intCast, hh.2]
  exact congrArg _ (Finset.prod_congr rfl (fun i _ => taylor_pow (hu i) _))

theorem transfer_eval (hu : ∀ i, ContDiffAt ℝ ∞ (u i) s) (P : CPoly) :
    ContDiffAt ℝ ∞ (fun l => eval (fun i => u i l) P) s ∧
      taylorAt (fun l => eval (fun i => u i l) P) s =
        eval (fun i => taylorAt (u i) s) P := by
  induction P with
  | nil => simp [taylor_const, contDiffAt_const]
  | cons a P ih =>
    have ht := transfer_term hu a.2 a.1
    simp only [eval_cons]
    exact ⟨ht.1.add ih.1, by rw [taylor_add ht.1 ih.1, ht.2, ih.2]⟩

theorem eval_germ {U : Set ℝ} {d : PressureData} {P : CPoly} (hr : d.RegularOn U)
    (hs : s ∈ U) (hz : ∀ l ∈ U, inputValue (auxData d) P l = 0) :
    eval (fun i => taylorAt (vars (auxData d) i) s) P = 0 := by
  have hu : ∀ i, ContDiffAt ℝ ∞ (vars (auxData d) i) s := fun i =>
    (contDiffOn_vars (auxRegular hr) i).contDiffAt (hr.isOpen.mem_nhds hs)
  have he := taylor_congr (f := fun l => eval (fun i => vars (auxData d) i l) P)
    (g := fun _ => 0) (Filter.eventually_of_mem (hr.isOpen.mem_nhds hs) hz)
  rwa [(transfer_eval hu P).2, taylor_const, Complex.ofReal_zero, map_zero] at he

end QS.PressurePlace.Rows
