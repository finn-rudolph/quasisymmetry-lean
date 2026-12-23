module

public import QS.Lib.ParticularPlaceNominal
public import QS.Lib.ParticularPlaceSignedFace
public import QS.Data.RowLiftJetN
import QS.Lib.CertSum

/-! Leading data of the seventh degree reduction N. The normalization here is 360. Of the
unrestricted corrections to the reduced polynomial, only these two quartic-in-k terms are
needed. The rest (including the change of parameters in slots 31–34) must have degree at most
four at finite curvature and at most three in the bounded-speed chart at infinity. The bridge
from P5 to this statement is separated from the coefficient tests. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Rows Formula
open scoped LaurentSeries WithZero

noncomputable section

def nLeading :=
  let n := x 2
  let w := power (x 4) 2
  let f := mul (mul (c 432) (mul n (x 31))) (add (mul (c 3) w) (mul (c (-1)) (power n 2)))
  let g := mul (mul (c (-144)) (mul (x 4) (x 32))) (add (mul (x 3) w) n)
  mul (power (x 0) 4) (add f g)

def rowN := RowLift.jet_N_0 ++ nLeading.poly

def finiteW := weight 0 1 1

def nHigh := rowN.filter (fun e => decide (5 ≤ deg finiteW e.2))
def nLow := rowN.filter (fun e => !decide (5 ≤ deg finiteW e.2))

def NIdentity {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} (h : Curve F k) (u : ℕ → ℂ)
    (x p Y : F) : Prop :=
  ∃ (e : ℕ → ℂ) (R : CPoly), good finiteW flat 4 0 R = true ∧
    good (weight 1 0 0) (weight 1 0 1) 3 3 R = true ∧
    eval (jet h x p Y u) rowN = eval (jet h x p Y e) R

theorem split_n {A : Type*} [CommRing A] (z : ℕ → A) :
    eval z rowN = eval z nHigh + eval z nLow := by
  unfold nHigh nLow
  generalize rowN = P
  induction P with
  | nil => simp
  | cons a p ih =>
    cases hh : decide (5 ≤ deg finiteW a.2) <;>
      simp only [List.filter_cons, hh, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, eval_cons, ih] <;> ring

theorem n_low : good finiteW flat 4 0 nLow = true := by decide +kernel

theorem n_bound : good finiteW flat 7 0 nHigh = true := by decide +kernel

theorem n_reg :
    check (nominal (c 1) (c 1) zeroF (c 1) zeroF) 19
      (top finiteW flat 7 0 nHigh) (c (-138240)) = true := by decide +kernel

end

end QS.PressurePlace.Face
