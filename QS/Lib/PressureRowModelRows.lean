module

public import QS.Lib.PressureRowModel
public import QS.Lib.RowLiftRowC
public import QS.Lib.RowLiftRowM
public import QS.Lib.RowLiftRowN
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination

/-! The reduced-row theorems applied to the smooth model in `PressureRowModel`.

* `row_C_at`, `row_M_at`, `row_N_at`: the three certified differential combinations, read at a
  point `l ∈ J` of the arclength set. Every `δ` becomes an arclength derivative `deriv` of the
  evaluated input row, every variable its value in `PressureRowModelVars`.
* `C_of_inputs`, `M_of_inputs`, `N_of_inputs`, `reduced_of_inputs`: vanishing on `J` of the
  input rows gives vanishing of the reduced rows on `J` (Q₂, C₃₂ ⇒ C; Q₂, C₃₂, Q₃ ⇒ M; Q₂, C,
  M, C₄₃ ⇒ N). The target multiplier of each row is `-1`, and `δ 0 = 0`, so no derivative of a
  vanishing row needs a separate argument.

Under `RegularOn J` and `RatesOn J`, `reduced_of_P5` uses `InputsIdentifiedOn d J` to
read the four input values as `3 Q₂, 24 C₃₂, 12 Q₃, 360 C₄₃` of the pressure recurrence.
For disks of `PressureRows` with zero shear jets, `physical_reduced` uses this identification
under `PilotRegime` to obtain the reduced rows on ℝ. -/

@[expose] public section

namespace QS.PressureRowModel

open QS QS.Cert QS.RowLift

noncomputable section

variable {d : PressureData} {J : Set ℝ}

/-- Row `C` at a point of `J`. -/
theorem row_C_at (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue d mult_C_0 l * inputValue d jet_C32_0 l +
      inputValue d mult_C_1 l * inputValue d jet_Q2_0 l +
      inputValue d mult_C_2 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_C_3 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_C_4 l * inputValue d jet_C_0 l = 0 := by
  have e := congrArg (ev ⟨l, hl⟩) (row_C_model (point d J) (δ h.isOpen) (model_of_ratesOn h hR))
  have q1 := ev_δ_of h.isOpen (ev_eval_point h jet_Q2_0)
  have q2 := ev_δ_of h.isOpen q1
  simp only [map_add, map_mul, map_zero, q1, q2, ev_eval_point h] at e
  exact e

/-- Row `M` at a point of `J`. -/
theorem row_M_at (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue d mult_M_0 l * inputValue d jet_Q3_0 l +
      inputValue d mult_M_1 l * inputValue d jet_C32_0 l +
      inputValue d mult_M_2 l * deriv (inputValue d jet_C32_0) l +
      inputValue d mult_M_3 l * inputValue d jet_Q2_0 l +
      inputValue d mult_M_4 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_M_5 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_M_6 l * inputValue d jet_M_0 l = 0 := by
  have e := congrArg (ev ⟨l, hl⟩) (row_M_model (point d J) (δ h.isOpen) (model_of_ratesOn h hR))
  have q1 := ev_δ_of h.isOpen (ev_eval_point h jet_Q2_0)
  have q2 := ev_δ_of h.isOpen q1
  have c1 := ev_δ_of h.isOpen (ev_eval_point h jet_C32_0)
  simp only [map_add, map_mul, map_zero, q1, q2, c1, ev_eval_point h] at e
  exact e

/-- Row `N` at a point of `J`. -/
theorem row_N_at (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue d mult_N_0 l * inputValue d jet_C43_0 l +
      inputValue d mult_N_1 l * deriv (deriv (deriv (deriv (inputValue d jet_Q2_0)))) l +
      inputValue d mult_N_2 l * deriv (deriv (deriv (inputValue d jet_Q2_0))) l +
      inputValue d mult_N_3 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_N_4 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_N_5 l * inputValue d jet_Q2_0 l +
      inputValue d mult_N_6 l * deriv (deriv (deriv (inputValue d jet_Q2_0))) l +
      inputValue d mult_N_7 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_N_8 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_N_9 l * inputValue d jet_Q2_0 l +
      inputValue d mult_N_10 l * deriv (inputValue d jet_C_0) l +
      inputValue d mult_N_11 l * inputValue d jet_Q2_0 l +
      inputValue d mult_N_12 l * inputValue d jet_C_0 l +
      inputValue d mult_N_13 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_N_14 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_N_15 l * deriv (deriv (inputValue d jet_C_0)) l +
      inputValue d mult_N_16 l * deriv (deriv (deriv (inputValue d jet_Q2_0))) l +
      inputValue d mult_N_17 l * inputValue d jet_Q2_0 l +
      inputValue d mult_N_18 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_N_19 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_N_20 l * deriv (deriv (deriv (inputValue d jet_Q2_0))) l +
      inputValue d mult_N_21 l * inputValue d jet_Q2_0 l +
      inputValue d mult_N_22 l * deriv (inputValue d jet_Q2_0) l +
      inputValue d mult_N_23 l * deriv (deriv (inputValue d jet_Q2_0)) l +
      inputValue d mult_N_24 l * deriv (inputValue d jet_M_0) l +
      inputValue d mult_N_25 l * inputValue d jet_M_0 l +
      inputValue d mult_N_26 l * inputValue d jet_C_0 l +
      inputValue d mult_N_27 l * deriv (inputValue d jet_C_0) l +
      inputValue d mult_N_28 l * inputValue d jet_N_0 l = 0 := by
  have e := congrArg (ev ⟨l, hl⟩) (row_N_model (point d J) (δ h.isOpen) (model_of_ratesOn h hR))
  have q1 := ev_δ_of h.isOpen (ev_eval_point h jet_Q2_0)
  have q2 := ev_δ_of h.isOpen q1
  have q3 := ev_δ_of h.isOpen q2
  have q4 := ev_δ_of h.isOpen q3
  have c1 := ev_δ_of h.isOpen (ev_eval_point h jet_C_0)
  have c2 := ev_δ_of h.isOpen c1
  have m1 := ev_δ_of h.isOpen (ev_eval_point h jet_M_0)
  simp only [map_add, map_mul, map_zero, q1, q2, q3, q4, c1, c2, m1, ev_eval_point h] at e
  exact e

/-! ### Vanishing of the reduced rows -/

/-- The target multiplier `[(-1, 0)]` of the three rows evaluates to `-1` in any ring. -/
theorem eval_target {A : Type*} [CommRing A] (x : ℕ → A) : eval x [(Int.negSucc 0, 0)] = -1 := by
  simp [eval, mono]

theorem eval_mult_C_4 {A : Type*} [CommRing A] (x : ℕ → A) : eval x mult_C_4 = -1 := eval_target x
theorem eval_mult_M_6 {A : Type*} [CommRing A] (x : ℕ → A) : eval x mult_M_6 = -1 := eval_target x
theorem eval_mult_N_28 {A : Type*} [CommRing A] (x : ℕ → A) : eval x mult_N_28 = -1 := eval_target x

/-- Q₂ and C₃₂ vanish on `J` ⇒ the reduced row `C` vanishes on `J`. -/
theorem C_of_inputs (h : d.RegularOn J) (hR : d.RatesOn J)
    (hQ2 : ∀ l ∈ J, inputValue d jet_Q2_0 l = 0) (hC32 : ∀ l ∈ J, inputValue d jet_C32_0 l = 0) :
    ∀ l ∈ J, inputValue d jet_C_0 l = 0 := by
  apply inputValue_eq_zero h
  have e := row_C_model (point d J) (δ h.isOpen) (model_of_ratesOn h hR)
  rw [eval_point_eq_zero h hQ2, eval_point_eq_zero h hC32, eval_mult_C_4] at e
  simp only [map_zero, mul_zero, zero_add] at e
  linear_combination -e

/-- Q₂, C₃₂ and Q₃ vanish on `J` ⇒ the reduced row `M` vanishes on `J`. -/
theorem M_of_inputs (h : d.RegularOn J) (hR : d.RatesOn J)
    (hQ2 : ∀ l ∈ J, inputValue d jet_Q2_0 l = 0) (hC32 : ∀ l ∈ J, inputValue d jet_C32_0 l = 0)
    (hQ3 : ∀ l ∈ J, inputValue d jet_Q3_0 l = 0) :
    ∀ l ∈ J, inputValue d jet_M_0 l = 0 := by
  apply inputValue_eq_zero h
  have e := row_M_model (point d J) (δ h.isOpen) (model_of_ratesOn h hR)
  rw [eval_point_eq_zero h hQ2, eval_point_eq_zero h hC32, eval_point_eq_zero h hQ3,
    eval_mult_M_6] at e
  simp only [map_zero, mul_zero, zero_add] at e
  linear_combination -e

/-- Q₂, C, M and C₄₃ vanish on `J` ⇒ the reduced row `N` vanishes on `J`. -/
theorem N_of_inputs (h : d.RegularOn J) (hR : d.RatesOn J)
    (hQ2 : ∀ l ∈ J, inputValue d jet_Q2_0 l = 0) (hC : ∀ l ∈ J, inputValue d jet_C_0 l = 0)
    (hM : ∀ l ∈ J, inputValue d jet_M_0 l = 0) (hC43 : ∀ l ∈ J, inputValue d jet_C43_0 l = 0) :
    ∀ l ∈ J, inputValue d jet_N_0 l = 0 := by
  apply inputValue_eq_zero h
  have e := row_N_model (point d J) (δ h.isOpen) (model_of_ratesOn h hR)
  rw [eval_point_eq_zero h hQ2, eval_point_eq_zero h hC, eval_point_eq_zero h hM,
    eval_point_eq_zero h hC43, eval_mult_N_28] at e
  simp only [map_zero, mul_zero, zero_add] at e
  linear_combination -e

/-- **Reduction on smooth data.** If the four input rows vanish on `J`, so do the three reduced
rows. -/
theorem reduced_of_inputs (h : d.RegularOn J) (hR : d.RatesOn J)
    (hQ2 : ∀ l ∈ J, inputValue d jet_Q2_0 l = 0) (hC32 : ∀ l ∈ J, inputValue d jet_C32_0 l = 0)
    (hQ3 : ∀ l ∈ J, inputValue d jet_Q3_0 l = 0) (hC43 : ∀ l ∈ J, inputValue d jet_C43_0 l = 0) :
    (∀ l ∈ J, inputValue d jet_C_0 l = 0) ∧ (∀ l ∈ J, inputValue d jet_M_0 l = 0) ∧
      ∀ l ∈ J, inputValue d jet_N_0 l = 0 := by
  have hC := C_of_inputs h hR hQ2 hC32
  have hM := M_of_inputs h hR hQ2 hC32 hQ3
  exact ⟨hC, hM, N_of_inputs h hR hQ2 hC hM hC43⟩

/-! ### Identifying the input rows on a physical disk -/

/-- The plateau specialization sets the shear coefficients `j₂`, `j₄` and the strength coefficient
`B₀₃` to zero. The 39-variable rows omit these three variables. -/
def PilotRegime (d : PressureData) : Prop :=
  d.profiles.j₂ = 0 ∧ d.profiles.j₄ = 0 ∧ d.profiles.b 0 3 = 0

/-- At each point of `J` the input jets equal the pressure rows with scales 3, 24, 12 and 360. -/
def InputsIdentifiedOn (d : PressureData) (J : Set ℝ) : Prop :=
  ∀ l ∈ J, inputValue d jet_Q2_0 l = 3 * Pressure.Q d 2 l ∧
    inputValue d jet_C32_0 l = 24 * Pressure.C d 3 2 l ∧
    inputValue d jet_Q3_0 l = 12 * Pressure.Q d 3 l ∧
    inputValue d jet_C43_0 l = 360 * Pressure.C d 4 3 l

/-- Under `PilotRegime` the four input rows agree on every open set where the data
are regular and the rates hold. See `QS.PressureInput.inputIdentification` in
`QS.Lib.PressureInputIdentification` for the proof. -/
def InputIdentification : Prop :=
  ∀ (d : PressureData) (J : Set ℝ), d.RegularOn J → d.RatesOn J → PilotRegime d → InputsIdentifiedOn d J

/-- With the input rows identified, P5 (Riccati, `Q₂ = C₃₂ = Q₃ = 0`, `C₄₂ = C₄₃ = Q₄ = 0`) gives the three
reduced rows on `J`. Only `Q₂, C₃₂, Q₃, C₄₃` of P5 are used. -/
theorem reduced_of_P5 (h : d.RegularOn J) (hR : d.RatesOn J) (hI : InputsIdentifiedOn d J)
    (hP : Pressure.P5 d J) :
    (∀ l ∈ J, inputValue d jet_C_0 l = 0) ∧ (∀ l ∈ J, inputValue d jet_M_0 l = 0) ∧
      ∀ l ∈ J, inputValue d jet_N_0 l = 0 := by
  refine reduced_of_inputs h hR (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
  · rw [(hI l hl).1, (hP.1.2 l hl).1, mul_zero]
  · rw [(hI l hl).2.1, (hP.1.2 l hl).2.1, mul_zero]
  · rw [(hI l hl).2.2.1, (hP.1.2 l hl).2.2, mul_zero]
  · rw [(hI l hl).2.2.2, (hP.2 l hl).2.1, mul_zero]

/-- For a gauged disk with the pairs of `PressureRows` (`HasPressureRows`) and zero shear jets,
the identification gives the three reduced rows on the whole arclength line. `B₀₃ = 0` comes
from `CompatibleOn`; `j₂ = j₄ = 0` is automatic there when a tested pair is present, so `hj`
restricts only the branch without pairs. -/
theorem physical_reduced (hI : InputIdentification) {D : BoozerDisk} {c : TransportPairs}
    (h : D.HasPressureRows c) (hj : D.profiles.j₂ = 0 ∧ D.profiles.j₄ = 0) :
    (∀ l, inputValue (D.rowData c) jet_C_0 l = 0) ∧ (∀ l, inputValue (D.rowData c) jet_M_0 l = 0) ∧
      ∀ l, inputValue (D.rowData c) jet_N_0 l = 0 := by
  have hreg : (D.rowData c).RegularOn Set.univ := h.1
  have hR : (D.rowData c).RatesOn Set.univ := h.2.2.2.2.2.1
  have hP : Pressure.P5 (D.rowData c) Set.univ := h.2.2.2.2.2.2.2.1
  have hregime : PilotRegime (D.rowData c) := ⟨hj.1, hj.2, h.2.1.2.1⟩
  obtain ⟨h1, h2, h3⟩ := reduced_of_P5 hreg hR (hI _ _ hreg hR hregime) hP
  exact ⟨fun l => h1 l trivial, fun l => h2 l trivial, fun l => h3 l trivial⟩

end

end QS.PressureRowModel
