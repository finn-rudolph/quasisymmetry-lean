module

public import QS.Lib.IndependentClockExclusionCold
public import QS.Lib.IndependentClockExclusionFinalRows
public import QS.Lib.IndependentClockExclusionIndicial
import Mathlib.Tactic.NormNum

/-! Linear-speed branches and nonresonance for the finite ordinary
jet recursion. Work with the square of P/k, so neither sign of the
initial speed has been selected. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField

noncomputable section

variable (u : Site)

def mixed : ℂ := -3711/57904

structure BoundedLine : Prop where
  speed : u.Ordinary 1
  tilt : OrdGe u.o u.x 0
  spin : OrdGe u.o u.Y 0
  slope : u.rootAt (-1/4)

structure Growing (a : ℚ) : Prop where
  speed : u.Ordinary a
  tilt : u.Lead u.x (Edge.value u a true) a

inductive LinearSpin : Type
  | bounded (i : Bool)
  | large

namespace LinearSpin

def value : LinearSpin → ℂ
  | bounded i => root i
  | large => mixed

def determinant : LinearSpin → ℚ → ℚ
  | bounded i => indicialLinear i
  | large => indicialMixed

def stable (i : LinearSpin) := ∀ s : ℚ, 0 < s → s ≤ 2 → i.determinant s ≠ 0

theorem nonresonant (i : LinearSpin) : i.stable := by
  intro s hs hu
  cases i with
  | bounded j => exact linear_det j hs hu
  | large => exact mixed_det hs hu

end LinearSpin

structure Line (i : LinearSpin) : Prop extends u.Growing 1 where
  root : u.rootAt i.value
  small : ∀ j, i = .bounded j → OrdGe u.o u.Y 0
  large : i = .large → ∃ S : ℂ, S^2 = 29/(16*mixed)-4 ∧
    Higher u.o (u.Y/u.P - c S) 0

theorem Line.mixed_ne {S : ℂ} (hs : S^2 = 29/(16*mixed)-4) : S ≠ 0 := by
  intro e
  rw [e] at hs
  norm_num [mixed] at hs

end
end QS.ClockExclusion.Site
