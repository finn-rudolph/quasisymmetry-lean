module

public import QS.Proofs.PlaceProjectionQuartic
public import QS.Lib.PlaceProjectionDegrees
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination

/-! The unrestricted scaled residual with only P4 assumed. This form keeps C₄₃ on the right, so it
can also be used before imposing P5. Slots 31–34 mean B₀₃, j₂, j₄ and j₂/n² throughout,
including in the polynomial for the special case j₂ = j₄ = B₀₃ = 0. The four displaced
strengths enter the remainder at indices 44–47. -/

@[expose] public section

namespace QS.PressurePlace.Lift

open PressureInput PressureRowModel PressureQuartic Cert Face Rows Quartic RowLift

noncomputable section

variable {d : PressureData} {J : Set ℝ} {l : ℝ}

/-- The jet arguments for the remainder. These use only the jets of
the original auxiliaries and four additional constants. -/
def args (d : PressureData) (i : ℕ) :=
  if 44 ≤ i then expanded d i else vars (auxData d) i

theorem val_args (d : PressureData) (l : ℝ) {p : CPoly}
    (hp : suppOk (List.range 39 ++ [44, 45, 46, 47]) 48 (orAll p) = true) :
    val (args d) l p = val (expanded d) l p := by
  simp only [val, eval]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  unfold mono
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : digit t.2 i = 0
  · rw [hi, pow_zero, pow_zero]
  have hs := suppOk_spec hp i (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (digit_le_orAll ht i)))
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hs
  dsimp only [args]
  split
  · rfl
  · rw [expanded_lt (by omega)]

theorem changes_small : small changes = true := by decide +kernel
theorem leading_small : small nLeading.poly = true := by decide +kernel

/-- The quartic projection on the actual input data, with every term of the correction
retained and the original normalization of C₄₃. -/
theorem n_residual (hr : d.RegularOn J) (h4 : Pressure.P4 d J) (hl : l ∈ J) :
    inputValue (auxData d) rowN l - val (args d) l remainder = 360 * Pressure.C d 4 3 l := by
  have hR := ratesOn_of_riccatiOn hr h4.1
  have hq := c43_identity hr hR hl
  rw [row, val_addP, val_small d l jetSmall] at hq
  have he := lifted hr h4 hl
  change val (vars (auxData d)) l jet_N_0 + val (vars (auxData d)) l changes =
    val (vars (auxData d)) l jet_C43_0 at he
  change val (vars (auxData d)) l rowN - _ = _
  rw [rowN, val_append, val_args d l rem_support, remainder, val_redP ((env hr hR).guards l hl),
    val_append, val_append, val_negP, val_negP, val_small d l changes_small,
    val_small d l leading_small]
  linear_combination he + hq

end

end QS.PressurePlace.Lift
