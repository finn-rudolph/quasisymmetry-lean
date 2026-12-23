module

public import QS.Lib.ParticularPlaceBoundValue
public import QS.Lib.ParticularPlaceShifts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The half-speed relation from the C row and the three remaining comparisons of d, H and W. -/

@[expose] public section

namespace QS.PressurePlace

namespace Face

open Rows Formula Cert

theorem half_value {J T : ℂ} {u : ℕ → ℂ} (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hb : u 26 = 0) (he : u 27 - u 25 = 0)
    (hs : shiftCoef u J = 1 / 12)
    (hc : eval (amplitudes u 1 (J * u 2) (J * u 2 * (1 / 2)) T 0 0)
      (top fixedW flat 2 0 rowC) = 0) :
    u 32 / u 2 = (2 * (u 2 * u 35) + (2 - 4 * u 25 + 2 * u 27 - u 37) - 1) / 4 := by
  have ec := checked_ok fixedC_check (boundArgs u J (1 / 2) T 0) (by simp [boundArgs]) hn hj
  rw [bound_args hb he, hc] at ec
  norm_num only [fixedC, power, atEV, evenTerm, mixTerm, val, boundArgs] at ec
  rw [div_eq_iff (left_ne_zero_of_mul_eq_one hn)]
  unfold shiftCoef at hs
  linear_combination ec / 12 + 3 * u 2 * hs - (u 2 / 2) * he

end Face

namespace Pole

noncomputable section

def Wcoef (r : PressureProfiles) : ℂ := (r.n : ℂ) * (r.I₂ : ℂ)

def ThreeRows (d H W : ℂ) :=
  (d = 7 ∧ H = -13 / 3 ∧ W = -35 / 3) ∨
  (d = -8 / 9 ∧ H = -131 / 108 ∧ W = -40 / 27) ∨
  (d = 5064 / 583 ∧ H = -14148617 / 1359556 ∧ W = -8380520 / 339889)

theorem half_three {E d H W C : ℂ} (hb : Half E C) (hw : H = (2 * W + d - 1) / 4)
    (hf : FastProfile E d H C ∨ ∃ y, TiltProfile E d H C y) : ThreeRows d H W := by
  obtain ⟨rfl, rfl⟩ := hb
  rcases hf with ⟨rfl, he⟩ | ⟨y, rfl, (⟨rfl, he⟩ | ⟨rfl, he⟩)⟩
  · have hh : H = -13 / 3 := by linear_combination 5 * he
    exact .inl ⟨by norm_num, hh, by linear_combination 2 * hh - 2 * hw⟩
  · have hh : H = -131 / 108 := by linear_combination -3 * he
    exact .inr (.inl ⟨by norm_num, hh, by linear_combination 2 * hh - 2 * hw⟩)
  have hh : H = -14148617 / 1359556 := by linear_combination -3 * he
  exact .inr (.inr ⟨by norm_num, hh, by linear_combination 2 * hh - 2 * hw⟩)

end

end Pole

end QS.PressurePlace
