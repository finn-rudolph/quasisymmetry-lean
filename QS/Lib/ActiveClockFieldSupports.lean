module

public import QS.Lib.ActiveClockFieldGrade
public import QS.Lib.ActiveClockFieldOrbit

/-! Triangular support bounds for the scaled derivatives of the two solves. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Cert RowLift Packed

noncomputable section

def fixedState := [0,1,2,3,4,5,12,19,20,21,22,25,26,27,28,29,30,35,36,37,43]
def ratesState := [40,41,42] ++ fixedState
def pivotState := [44,45] ++ ratesState
def quadState := 46 :: pivotState

def uses (p : Packed) (is : List ℕ) := suppOk is 49 (orAll p.terms)

def DL := L.diff (flow (v 44) (v 45)) consts

theorem flow_support :
    uses L ratesState = true ∧ uses B ratesState = true ∧
    DL.ok = true ∧ limit DL 2 = true ∧ uses DL pivotState = true := by
  decide +kernel

theorem M_support : uses M quadState = true := by decide +kernel

theorem Orbit.DL_val {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K}
    (h : Orbit x δ) : val x DL = x 46 :=
  (h.L_val.diff (h.components (var x 44) (var x 45)) h.model.consts_ok flow_support.2.2.1).trans h.dl

end

end QS.ActiveClock.Polar
