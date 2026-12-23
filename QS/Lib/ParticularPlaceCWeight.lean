module

public import QS.Lib.ParticularPlaceCRows
public import QS.Lib.ParticularPlaceModel
public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.CertSum

/-! Effective C with the unrestricted angular terms restored. Two weight vectors can be combined
to retain exactly an open edge. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula Rows PressureRowModel
open scoped LaurentSeries WithZero

noncomputable section

def rowC : CPoly := RowLift.jet_C_0 ++ correction

theorem c_germ {d : PressureData} {U : Set ℝ} {s : ℝ}
    (hr : d.RegularOn U) (hs : s ∈ U) (hp : d.ParticularThrough U 3) (h4 : Pressure.P4 d U)
    (h : Curve (d.germField s) (d.coord s 0)) :
    eval (jet h (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s)) rowC = 0 := by
  apply jet_zero hr hs hp h
  intro l hl
  unfold inputValue rowC
  rw [eval_append]
  exact (Rows.reduced hr h4 hl).2

def weight (κ D Y : ℤ) : ℕ → ℤ
  | 0 => κ
  | 1 => -κ
  | 4 | 5 => D
  | 6 => D + D
  | 7 => 3 * D
  | 8 => 4 * D
  | 9 => 5 * D
  | 10 => 6 * D
  | 11 => 7 * D
  | 12 => Y
  | 13 => Y + D
  | 14 => Y + 2 * D
  | 15 => Y + 3 * D
  | 16 => Y + 4 * D
  | 17 => Y + 5 * D
  | 18 => Y + 6 * D
  | _ => 0

def flat : ℕ → ℤ := fun _ => 0

/-- The seven special indices are the first three rate and spin
derivatives and the tilt. Parameters a and b are the negatives of
the scaled logarithmic derivatives of the scale factors for p and Y. -/
def model (X P T a b : Formula) : ℕ → Formula
  | 4 => X
  | 5 => P
  | 6 => mul a P
  | 7 => mul (mul (c 2) a) (mul a P)
  | 8 => mul (mul (c 3) a) (mul (mul (c 2) a) (mul a P))
  | 12 => T
  | 13 => mul b T
  | 14 => mul (add a b) (mul b T)
  | 15 => mul (add (mul (c 2) a) b) (mul (add a b) (mul b T))
  | i => x i

theorem c_bound_quad : good (weight 0 1 2) flat 8 0 rowC = true := by decide +kernel

def quadModel := model (c 1) (c 1) (x 12) (x 6) (mul (c 2) (x 6))

def quadResult :=
  let A := x 12
  let m := x 6
  mul (power A 3) (add (add (c (-108)) (mul (c (-792)) m))
    (add (mul (c 960) (power m 2)) (mul (c (-264)) (mul (mul (power (x 1) 2) (x 2)) A))))

theorem c_quad : check quadModel 16 (top (weight 0 1 2) flat 8 0 rowC) quadResult = true := by
  decide +kernel

end

end QS.PressurePlace.Face
