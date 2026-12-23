module

public import QS.Proofs.AlgFastRowsWithout
public import QS.Proofs.PlaceProjectionResidual
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! The shared, unrestricted real-arclength identity. Exclude the unused slots 11 and 18, since
the transfer uses only derivatives through order five. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Bridge

open HahnSeries LaurentSeries Cert RowLift PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}
  {w : Frame d s F}


open Pressure TaylorField Filter Topology
open PressurePlace.Face (nLeading rowN)
open scoped ContDiff

theorem leading_slots : suppOk supportedSlots 39 (orAll nLeading.poly) = true := by decide +kernel

theorem leading_weight : checkWeight nLeading.poly = true := by decide +kernel

open PressurePlace.Lift (args remainder n_residual)

theorem slots : suppOk allowed 48 (orAll remainder) = true := by decide +kernel

theorem extra (d : PressureData) (i : ℕ) (hi : i ∈ [44,45,46,47]) :
    args d i = fun _ => strengths d i := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

theorem below {i : ℕ} (hi : i ∈ supportedSlots) : i < 39 := by
  have he : ∀ j ∈ supportedSlots, j < 39 := by decide
  exact he i hi

theorem original (h : Chart d J s) (i : ℕ) (hi : i ∈ supportedSlots) :
    Matches (raw d i) (extended d s i) := by
  have hl := below hi
  rw [extended,ite_eq_right (by omega : ¬44 ≤ i)]
  exact raw_input h _ hi

theorem assigned (h : Chart d J s) (i : ℕ) (hi : i ∈ allowed) :
    Matches (args (d.without 3) i) (extended d s i) := by
  rcases List.mem_append.mp hi with hi|hi
  · have hh := below hi
    rw [args,ite_eq_right (by omega : ¬44 ≤ i)]
    exact original h _ hi
  · have hh : 44 ≤ i := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
      omega
    rw [extra _ _ hi,extended,ite_eq_left hh]
    exact ⟨contDiffAt_const,by rw [taylor_const]; rfl⟩

def germ (h : Chart d J s) : state d s :=
  Subalgebra.inclusion h.orbit_le (start (residual d s))

theorem germ_match (h : Chart d J s) :
    Matches (C (d.without 3) 4 3) (germ h) := by
  have hs : ContDiffOn ℝ ∞ (C (d.without 3) 4 3) J :=
    ((axial_inputs h.regular h.center h.particular).column (le_refl 4) 3).1
  exact ⟨hs.contDiffAt (h.regular.isOpen.mem_nhds h.center),rfl⟩

theorem source_germ (h : Chart d J s) :
    eval (inputs d s) jet_N_0 + eval (extended d s) nLeading.poly -
      eval (extended d s) remainder = 360 * germ h := by
  have hp := Matches.row pilot_slots (raw_input h)
  have hn := Matches.row leading_slots (original h)
  have hr := Matches.row slots (assigned h)
  have he := (hp.add hn).sub hr
  have ht := (Matches.int 360).mul (germ_match h)
  have hh : (fun t => eval (fun i => raw d i t) jet_N_0 +
      eval (fun i => raw d i t) nLeading.poly - eval (fun i => args (d.without 3) i t) remainder)
      =ᶠ[𝓝 s] (fun t => ((360:ℤ):ℝ) * C (d.without 3) 4 3 t) := by
    refine eventuallyEq_of_mem (h.regular.isOpen.mem_nhds h.center) fun t ht => ?_
    have hw := n_residual (regular h) (lower h) ht
    unfold inputValue rowN at hw
    rw [eval_append] at hw
    rw [Int.cast_ofNat]
    exact hw
  apply Subtype.ext
  exact he.2.symm.trans ((taylor_congr hh).trans (by simpa only [Int.cast_ofNat] using ht.2))

end

end QS.ParticularAlg.Fast.Rows.Bridge
