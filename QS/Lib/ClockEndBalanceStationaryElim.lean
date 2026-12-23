module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The stationary C₄₃ test plus the exceptional entries of C₄₂.
The amplitudes here use +i on both branches. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Stationary

noncomputable section

def ThirdTests (r s : ℚ) (l m : ℂ) :=
  4*r = 1 ∨ (4*r = 3 ∧ s = -1) → (1-3*(s:ℂ))*l + 9*(s-1)*m = 0

theorem eliminate {r s : ℚ} {a l m : ℂ} (hr : 0 < r) (hs : s = 1 ∨ s = -1)
    (ha : a ≠ 0 → 2*r = 1) (hn : s = -1 → a = 0)
    (hl : l ≠ 0 → 4*r = 1) (hm : m ≠ 0 → 4*r = 3)
    (ht : ThirdTests r s l m)
    (eq : -96*(2*(r:ℂ)-s)*(r-s)^2+36*a-72*l+216*m = 0) :
    s = 1 ∧ a = 0 ∧ (r = 1/2 ∨ r = 1 ∨ (r = 3/4 ∧ m = 1/72)) := by
  have hx : a = 0 := by
    by_contra h
    have hi := hs.resolve_right (fun e => h (hn e))
    have he : r = 1/2 := by linarith [ha h]
    have h₁ : l = 0 := by by_contra h'; linarith [hl h']
    have h₂ : m = 0 := by by_contra h'; linarith [hm h']
    rw [hi,he,h₁,h₂] at eq
    push_cast at eq
    exact h (by linear_combination eq/36)
  subst a
  have hy : l = 0 := by
    by_contra h
    have h₂ : m = 0 := by by_contra h'; linarith [hl h,hm h']
    have he := ht (Or.inl (hl h))
    rcases hs with e|e <;> norm_num [e,h₂,h] at he
  subst l
  by_cases hz : m = 0
  · subst m
    have hf : (2*r-s)*(r-s)^2 = 0 := by
      apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
      push_cast
      linear_combination -eq/96
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hf
    rcases hs with e|e
    · refine ⟨e,rfl,?_⟩
      rcases hf with h|h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · rcases hf with h|h <;> linarith
  have he : r = 3/4 := by linarith [hm hz]
  rw [he] at eq
  rcases hs with e|e
  · rw [e] at eq
    push_cast at eq
    exact ⟨e,rfl,Or.inr (Or.inr ⟨he,by linear_combination eq/216⟩)⟩
  · have hh := ht (Or.inr ⟨hm hz,e⟩)
    norm_num [e,hz] at hh

end

end QS.ClockCurve.Curve.Rates.Stationary
