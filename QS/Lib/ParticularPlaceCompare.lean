module

public import QS.Lib.ParticularPlaceShifts
import Mathlib.Tactic.LinearCombination

/-! The paired quadratics in g are coprime by short Bézout identities. All entries are common
complex profile values. -/

public section

namespace QS.PressurePlace.Pole

variable {E d H C g r y : ℂ}

theorem SpinProfile.fast (h : SpinProfile E d H C r g)
    (hf : FastProfile E d H C) : False := by
  rcases h with ⟨rfl, -, (⟨-, rfl, rfl, hd⟩ | ⟨-, rfl, rfl, -⟩)⟩
  · obtain ⟨rfl, hc⟩ := hf
    apply one_ne_zero (α := ℂ)
    linear_combination ((8458464 * g - 758006) * hd + (22317120 * g - 11272500) * hc) / 1321631
  obtain ⟨rfl, hc⟩ := hf
  norm_num at hc

theorem SpinProfile.tilt (h : SpinProfile E d H C r g)
    (ht : TiltProfile E d H C y) : False := by
  rcases h with ⟨rfl, -, (⟨-, rfl, rfl, hd⟩ | ⟨-, rfl, rfl, -⟩)⟩
  · obtain ⟨rfl, (⟨rfl, hc⟩ | ⟨rfl, hc⟩)⟩ := ht
    · apply one_ne_zero (α := ℂ)
      linear_combination ((7174575 * g + 748683) * hd +
        (15497082 * g - 7420896) * hc) / 1398424
    · apply one_ne_zero (α := ℂ)
      linear_combination ((-807616549343725 * g - 677311045191209) * hd +
        (705048812408688 - 1744451746582446 * g) * hc) / 1965152062328248
  obtain ⟨-, (⟨-, hc⟩ | ⟨-, hc⟩)⟩ := ht <;> norm_num at hc

theorem TiltProfile.unique {y' : ℂ} (h : TiltProfile E d H C y)
    (h' : TiltProfile E d H C y') : y' = y := by
  linear_combination (h.1 - h'.1) / 80

end QS.PressurePlace.Pole
