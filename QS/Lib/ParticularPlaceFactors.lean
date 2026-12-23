module

public import QS.Lib.ParticularPlaceSigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a weak zero, use direct elimination in the normalized X and L residues. The C cofactor
modulo the Q cofactor is 1728 L³ (29 X + 88 L), so the only remaining substitution into M is
linear. -/

@[expose] public section

namespace QS.PressurePlace

noncomputable section

def coQ (X L : ℂ) := X ^ 2 + 24 * X * L + 64 * L ^ 2 + 1

def coC (X L : ℂ) := 6 * X ^ 4 + 264 * X ^ 3 * L + 888 * X ^ 2 * L ^ 2 + 17 * X ^ 2 +
  768 * X * L ^ 3 + 384 * X * L - 1672 * L ^ 2 + 11

def coM (X L : ℂ) := 33 * X ^ 6 + 1560 * X ^ 5 * L + 9420 * X ^ 4 * L ^ 2 + 139 * X ^ 4 +
  20016 * X ^ 3 * L ^ 3 + 4272 * X ^ 3 * L + 14304 * X ^ 2 * L ^ 4 + 13336 * X ^ 2 * L ^ 2 +
  142 * X ^ 2 + 20208 * X * L ^ 3 + 1824 * X * L + 13152 * L ^ 4 - 3060 * L ^ 2 + 36

theorem zero_cofactor {X L : ℂ} (hq : coQ X L = 0) (hc : coC X L = 0) (hm : coM X L = 0) :
    X ^ 2 = -1 := by
  unfold coQ at hq
  unfold coC at hc
  have he : L ^ 3 * (29 * X + 88 * L) = 0 := by
    linear_combination (hc - (6 * X ^ 2 + 120 * X * L - 2376 * L ^ 2 + 11) * hq) / 1728
  rcases mul_eq_zero.mp he with h | h
  · rw [(pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h] at hq
    linear_combination hq
  · have hx : X = -88 / 29 * L := by linear_combination h / 29
    rw [hx] at hq hm
    unfold coM at hm
    have hf : (0 : ℂ) = 1 := by
      linear_combination (50 / 6365529) * (hm -
        (-8304452640 / 707281 * L ^ 4 - 234397828 / 4205 * L ^ 2 + 6367329 / 50) * hq)
    exact (zero_ne_one hf).elim

theorem zero_alternatives {X P b : ℂ} (he : (2 * P - X) * X - 1 + 2 * b = 0)
    (ht : (X ^ 2 + 1) * ((X + 2 * (P - X)) ^ 2 + 1) = 0 ∨
      coQ X (P - X) = 0 ∧ coC X (P - X) = 0 ∧ coM X (P - X) = 0) :
    ∃ J : ℂ, J ^ 2 = -1 ∧ P = J * b ∧ (X = J ∨ X = 2 * P - J) := by
  have h : X ^ 2 = -1 ∨ (2 * P - X) ^ 2 = -1 := by
    rcases ht with ht | ⟨hq, hc, hm⟩
    · rcases mul_eq_zero.mp ht with u | u
      · exact .inl (eq_neg_of_add_eq_zero_left u)
      · right
        linear_combination u
    · exact .inl (zero_cofactor hq hc hm)
  rcases h with h | h
  · refine ⟨X, h, ?_, .inl rfl⟩
    linear_combination -X / 2 * he + (P - X / 2) * h
  · refine ⟨2 * P - X, h, ?_, .inr (by ring)⟩
    linear_combination -(2 * P - X) / 2 * he + X / 2 * h

end

end QS.PressurePlace
