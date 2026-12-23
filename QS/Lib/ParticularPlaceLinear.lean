module

public import QS.Lib.ParticularPlaceSubline
import QS.Lib.CertSum

/-! The leading projection at a linear tilt pole. All the terms omitted from 360N have total
degree at most six. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert Rows
open scoped LaurentSeries WithZero

noncomputable section

def NProjection {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} (h : Curve F k) (u : ℕ → ℂ)
    (x p Y : F) : Prop :=
  ∃ (e : ℕ → ℂ) (R : CPoly), good finiteW flat 4 0 R = true ∧
    good (weight 1 0 0) (weight 1 0 1) 3 3 R = true ∧ good jumpW flat 6 0 R = true ∧
    eval (jet h x p Y u) rowN = eval (jet h x p Y e) R

theorem NProjection.identity {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
    {u : ℕ → ℂ} (l : NProjection h u x p Y) : NIdentity h u x p Y := by
  obtain ⟨e, R, he, hk, _, hz⟩ := l
  exact ⟨e, R, he, hk, hz⟩

def lineM := top jumpW flat 4 0 leanM
def lineN := top jumpW flat 7 0 rowN
def lineSum := lineN ++ mulP sideFactor.poly lineM
def middleW := weight 1 1 0

theorem line_q : good jumpW flat 4 0 rowQ = true := by decide +kernel
theorem line_m : good jumpW flat 5 0 cleanM = true := by decide +kernel
theorem line_chief : top jumpW flat 5 0 cleanM = sideChief := by decide +kernel
theorem line_l : good jumpW flat 4 0 leanM = true := by decide +kernel
theorem line_n : good jumpW flat 7 0 rowN = true := by decide +kernel
theorem line_c : good jumpW middleW 5 4 rowC = true := by decide +kernel
theorem line_mul : noCarry (orAll sideFactor.poly) (orAll lineM) = true := by decide +kernel

theorem line_eval (z : ℕ → ℂ) (hn : eval z lineN = 0) (hm : eval z lineM = 0) :
    eval z lineSum = 0 := by
  rw [lineSum, eval_append, eval_mulP _ _ _ line_mul, hn, hm, mul_zero, add_zero]

end

end QS.PressurePlace.Face
