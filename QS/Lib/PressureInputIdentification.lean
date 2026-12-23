module

public import QS.Lib.PressureInputQ2
public import QS.Lib.PressureInputRow3
public import QS.Data.RowLiftJetC43
public import QS.Lib.PressureQuarticKeyChecks

/-! **Identification of the four input rows of `QS.PressureRowModel`.**

* `q2_input` in `PressureInputQ2` identifies Q₂.
* `c32_input` and `q3_input` in `PressureInputRow3` identify C₃₂ and Q₃.
* `c43_input` below derives C₄₃ from `c43_identified_keys` in `PressureQuarticKeyChecks`.

Each identification uses only `RegularOn J`, `RatesOn J` and `PilotRegime d`.
For `F = beforeFree d 4 (shape d 3)`, the identity `five_C43` gives
`5 C₄₃ = [u v³] Pv d F - 4 [v⁴] Pu d F` for every `d`. This avoids forming the terminal
polynomial of degree four. The calculation uses 44 variables, the 39 of `PressureRowModel` and
`b 4 0`, `b₃₁`, `b₃₃`, `P7`, `T7`. The two entries use powers of `u` only up to the relevant
truncation. Lean checks the corrections `a4`, `b4` of `F` modulo `u⁴`, `u³` and `W d F` modulo
`u²` one coefficient at a time. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.PressureRowModel

/-- Identify the input row `C₄₃` under `PilotRegime` using `c43_identified_keys`. -/
theorem c43_input : ∀ (d : PressureData) (J : Set ℝ), d.RegularOn J → d.RatesOn J → PilotRegime d →
    ∀ l ∈ J, inputValue d QS.RowLift.jet_C43_0 l = 360 * Pressure.C d 4 3 l :=
  QS.PressureQuartic.c43_identified_keys

/-- Identify all four input rows on the same arclength set. -/
theorem inputIdentification : InputIdentification := fun d J h hR hP l hl =>
  ⟨q2_input h hR hP l hl, c32_input h hR hP l hl, q3_input h hR hP l hl, c43_input d J h hR hP l hl⟩

/-- The reduced equations for a physical disk, using the four input identifications. -/
theorem physical_reduced_identified {D : BoozerDisk} {c : TransportPairs} (h : D.HasPressureRows c)
    (hj : D.profiles.j₂ = 0 ∧ D.profiles.j₄ = 0) :
    (∀ l, inputValue (D.rowData c) QS.RowLift.jet_C_0 l = 0) ∧
      (∀ l, inputValue (D.rowData c) QS.RowLift.jet_M_0 l = 0) ∧
      ∀ l, inputValue (D.rowData c) QS.RowLift.jet_N_0 l = 0 :=
  physical_reduced inputIdentification h hj

end QS.PressureInput
