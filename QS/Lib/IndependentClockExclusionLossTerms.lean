module

public import QS.Lib.IndependentClockExclusionLossScale

/-! For both harmonics the leading growing term contains X−1, while the opposite term contains
X+1. The tilt derivative at X = 1 therefore suffices at the next order. We keep the original
integer row factors 3, 24, 12, 360. -/

@[expose] public section

namespace QS.ClockExclusion.Harmonic

open Cert RowLift PressurePlace PressurePlace.Face Formula Edge

noncomputable section

def part (count : ℕ → ℕ) (d h : ℤ) (p : CPoly) :=
  p.filter (fun v => decide (count v.2 = 1) && decide (loss d v.2 = h))

def X := x 4
def U := x 5
def D := x 6
def T := x 12
def V := x 13
def W := x 14
def Z₃ := x 15

def down := sum [X,.c (-1)]
def up := sum [X,.c 1]
def pair := sum [prod [down,x 19],prod [up,x 20]]
def diff := sum [x 21,prod [.c (-1),x 22]]

def mFactor := sum [
  prod [.c 2,T,U,X],T,prod [.c 4,U,V],prod [V,X],prod [.c (-2),W]]

def nFactor := sum [
  prod [.c 2,D,T,X],prod [.c 4,D,V],prod [.c (-4),T,power U 2,X],
  prod [.c 2,T,U,power X 2],prod [.c (-4),T,U],prod [.c (-8),power U 2,V],
  prod [.c 8,U,W],prod [V,power X 2],prod [W,X],prod [.c (-2),Z₃]]

def mFirst := prod [.c 6,power n 3,pair,mFactor]
def nFirst := prod [.c 24,j,power n 4,pair,nFactor]

def mSecond := prod [.c 24,power n 3,sum [
  prod [down,x 21,sum [U,.c 1]],prod [.c (-1),up,x 22,sum [U,.c (-1)]]]]

def beta (a : ℤ) := sum [D,prod [.c (-2),power U 2],prod [.c a,U],.c (-1)]

def nSecond := prod [.c 96,j,power n 4,sum [
  prod [down,x 21,beta (-3)],prod [.c (-1),up,x 22,beta 3]]]

theorem m_first : matchesRow (part first 2 1 jet_M_0) mFirst = true := by decide +kernel
theorem n_first : matchesRow (part first 4 1 jet_N_0) nFirst = true := by decide +kernel
theorem m_second : matchesRow (part second 2 2 jet_M_0) mSecond = true := by decide +kernel
theorem n_second : matchesRow (part second 4 2 jet_N_0) nSecond = true := by decide +kernel

/-- All other second-mode sources in the first three rows. -/
theorem c_three : matchesRow (part second 3 3 jet_C_0)
    (prod [.c 12,power n 2,diff]) = true := by decide +kernel
theorem m_three : matchesRow (part second 2 3 jet_M_0)
    (prod [.c 96,power n 2,T,diff]) = true := by decide +kernel
theorem m_four : matchesRow (part second 2 4 jet_M_0)
    (prod [.c 24,power n 2,x 35,diff]) = true := by decide +kernel
theorem m_six : matchesRow (part second 2 6 jet_M_0)
    (prod [.c (-84),power n 3,diff]) = true := by decide +kernel

theorem m_exhaustive : ∀ v ∈ jet_M_0, second v.2 = 1 →
    loss 2 v.2 = 2 ∨ loss 2 v.2 = 3 ∨ loss 2 v.2 = 4 ∨ loss 2 v.2 = 6 := by
  have he : jet_M_0.all (fun v => decide (second v.2 = 1 →
      loss 2 v.2 = 2 ∨ loss 2 v.2 = 3 ∨ loss 2 v.2 = 4 ∨ loss 2 v.2 = 6)) = true := by
    decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using he

end
end QS.ClockExclusion.Harmonic
