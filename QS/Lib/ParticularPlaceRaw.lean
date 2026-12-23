module

public import QS.Lib.ParticularPlacePolar
import QS.Lib.CertSum

/-! The three unreduced rows at a zero of curvature with their original normalizations
3, 24, 12. Use the unrestricted corrections already verified for C and M. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Cert RowLift PressureInput PressureRowModel
open scoped LaurentSeries WithZero

noncomputable section

def rowQ := jet_Q2_0
def rowC32 := jet_C32_0 ++ correction
def rowQ3 := jet_Q3_0 ++ q3Change

theorem sign_Q : checkSign rowQ = true := by decide +kernel
theorem sign_C32 : checkSign rowC32 = true := by decide +kernel
theorem sign_Q3 : checkSign rowQ3 = true := by decide +kernel

def Raw {F : Type*} (z : ℕ → F) [Field F] : Prop :=
  eval z rowQ = 0 ∧ eval z rowC32 = 0 ∧ eval z rowQ3 = 0

theorem raw_germ {d : PressureData} {U : Set ℝ} {s : ℝ}
    (hr : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3) (h4 : Pressure.P4 d U)
    (h : Curve (d.germField s) (d.coord s 0)) :
    Raw (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s)) := by
  have hR := ratesOn_of_riccatiOn hr h4.1
  refine ⟨jet_zero hr hs hp h ?_, jet_zero hr hs hp h ?_, jet_zero hr hs hp h ?_⟩
  · intro l hl
    change eval (fun i => vars (auxData d) i l) jet_Q2_0 = 0
    rw [q_identity hr hR hl, (h4.2 l hl).1, mul_zero]
  · intro l hl
    have he := c_identity hr hR hl
    rw [(h4.2 l hl).2.1, mul_zero] at he
    unfold inputValue rowC32
    rw [eval_append]
    exact he
  · intro l hl
    have he := q3_identity hr hR hl
    rw [(h4.2 l hl).2.2, mul_zero] at he
    unfold inputValue rowQ3
    rw [eval_append]
    exact he

end

end QS.PressurePlace.Face
