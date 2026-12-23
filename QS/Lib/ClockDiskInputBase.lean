module

public import QS.Lib.ClockDiskInputIncrements
public import QS.Lib.ClockDiskInputQ4Curve
public import QS.Proofs.PlaceProjectionQuartic
import QS.Proofs.DiskRowsDelta
import QS.Lib.ParticularPlaceEval
import Mathlib.Tactic.IntervalCases

/-! How to specialize the unrestricted rows before taking orders. Omit just the modes covered by
the newest increment in `PressureRows`. For example, use `u.base_c42 Quartic.c42_identity` and
`u.base_four_columns.1` for the C₄₂ row without its cubic modes. The first pair is preserved
even if its first residue vanishes. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock PressureRowModel PressurePlace.Quartic
open Cert Filter Topology
open scoped ContDiff

noncomputable section

/-- Drop both cubic pairs in either the 48- or the 50-slot convention. -/
def omit3 (x : ℕ → Ser) (i : ℕ) :=
  if i = 23 ∨ i = 24 ∨ i = 40 ∨ i = 41 then 0 else x i

private theorem eq_expanded (d : PressureData) (i : ℕ)
    (hi : ¬ (i = 23 ∨ i = 24 ∨ i = 40 ∨ i = 41)) :
    expanded d i = expanded (d.without 3) i := by
  by_cases hj : i ≤ 47
  · interval_cases i <;> first | rfl | omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 48 ≤ i by omega)
    rw [Nat.add_comm]
    rfl

theorem omit3_taylor (d : PressureData) (s : ℝ) :
    omit3 (fun i => taylorAt (expanded d i) s) =
      fun i => taylorAt (expanded (d.without 3) i) s := by
  funext i
  unfold omit3
  split
  · next hi =>
      rcases hi with rfl | rfl | rfl | rfl <;>
        change 0 = taylorAt (fun _ => 0) s <;>
        rw [taylor_const, Complex.ofReal_zero, map_zero]
  · next hi => dsimp only; rw [eq_expanded d i hi]

theorem omit3_wide (d : PressureData) (s : ℝ) :
    omit3 (fun i => taylorAt (wide d i) s) =
      fun i => taylorAt (wide (d.without 3) i) s := by
  funext i
  by_cases h : i = 48 ∨ i = 49
  · rcases h with rfl | rfl <;> rfl
  · have he (d : PressureData) : wide d i = expanded d i := by
      unfold wide
      split <;> first | rfl | omega
    unfold omit3
    dsimp only
    rw [he d, he (d.without 3)]
    exact congrFun (omit3_taylor d s) i

variable (u : Curve)

theorem change_omitted (j : ℕ) : TauChange (u.d.without j) u.s (corrected u.d) :=
  tauChange (DiskRows.regular_without u.hr j) u.hs (corrected_same u.hr u.hs u.rows).same

theorem transfer_omitted {x : ℕ → ℝ → ℝ} {a : ℝ} {p : CPoly} {f g : ℝ → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (x i) u.J)
    (he : ∀ l ∈ u.J, PressureInput.val x l p = a * g l) (hf : SameJet u.s f g) :
    eval (fun i => taylorAt (x i) u.s) p = c a * taylorAt f u.s := by
  have hn := u.hr.isOpen.mem_nhds u.hs
  have hev : (fun l => eval (fun i => x i l) p) =ᶠ[𝓝 u.s] (fun l => a * g l) :=
    eventually_of_mem hn he
  rw [← (PressurePlace.Rows.transfer_eval (fun i => (hs i).contDiffAt hn) p).2,
    taylor_congr hev, taylor_const_mul, ← hf.eq]

theorem base_c42
    (hi : ∀ {d : PressureData} {J : Set ℝ}, d.RegularOn J → d.RatesOn J →
      ∀ {l : ℝ}, l ∈ J → PressureInput.val (expanded d) l row42 = 120 * C d 4 2 l) :
    eval (omit3 u.diskVars) row42 = 120 * u.baseC 4 2 := by
  have h := corrected_regular u.hr
  have hr := ratesOn_of_riccatiOn h (corrected_riccati u.d u.J)
  have ho := DiskRows.regular_without h 3
  rw [u.diskVars_corrected, omit3_taylor]
  simpa only [Complex.ofReal_ofNat, map_ofNat] using!
    u.transfer_omitted (smooth ho) (fun _ hl => hi ho hr hl) ((u.change_omitted 3).C_eq 4 2)

/-- The unrestricted row is in exactly the same coordinates as C₄₂. -/
theorem base_c43 : eval (omit3 u.diskVars) row = 360 * u.baseC 4 3 := by
  have h := corrected_regular u.hr
  have hr := ratesOn_of_riccatiOn h (corrected_riccati u.d u.J)
  have ho := DiskRows.regular_without h 3
  rw [u.diskVars_corrected, omit3_taylor]
  simpa only [Complex.ofReal_ofNat, map_ofNat] using!
    u.transfer_omitted (smooth ho) (fun _ hl => c43_identity ho hr hl) ((u.change_omitted 3).C_eq 4 3)

theorem base_q4
    (hi : ∀ {d : PressureData} {J : Set ℝ}, d.RegularOn J → d.RatesOn J →
      ∀ {l : ℝ}, l ∈ J → PressureInput.val (wide d) l rowQ4 = 60 * Q d 4 l) :
    eval (omit3 u.diskVars8) rowQ4 = 60 * u.baseQ 4 := by
  have h := corrected_regular u.hr
  have hr := ratesOn_of_riccatiOn h (corrected_riccati u.d u.J)
  have ho := DiskRows.regular_without h 3
  rw [u.diskVars8_corrected, omit3_wide]
  simpa only [Complex.ofReal_ofNat, map_ofNat] using!
    u.transfer_omitted (smooth_wide ho) (fun _ hl => hi ho hr hl) ((u.change_omitted 3).Q_eq 4)

end

end QS.ClockCurve.Curve
