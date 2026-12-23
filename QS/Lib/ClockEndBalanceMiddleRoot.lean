module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Only the first harmonic on the positive branch survives Q,C. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Middle

noncomputable section

def F (r s p a : ℂ) :=
  a*r-a*s-a+8*p^2-8*p*r+10*p*s+2*r*s-2*s^2-1

def G (r s p a b : ℂ) :=
  3*a*p-4*a*r+4*a*s+5*a-2*b-32*p^2+32*p*r-66*p*s-8*r*s+18*s^2+2

def H (r s p a b : ℂ) :=
  a^2-34*a*p+42*a*r-48*a*s-47*a+16*b+624*p^2-592*p*r+
    768*p*s+64*r^2+36*r*s-142*s^2-58

theorem root {r p s : ℚ} {a b : ℂ} (hr : 0 < r) (hp : r < p) (hs : s = 1 ∨ s = -1)
    (ha : a ≠ 0 → 2*p = 1) (hb : b ≠ 0 → 3*p = 2)
    (hf : F r s p a = 0) (hg : G r s p a b = 0) :
    s = 1 ∧ p = 1/2 ∧ a = 2 ∧ b = 0 := by
  unfold F at hf
  unfold G at hg
  have hl : (3*p+1)*a-2*b-26*p*s+10*(s:ℂ)^2-2 = 0 := by
    linear_combination hg + 4*hf
  by_cases h : a = 0
  · subst a
    have hq : 8*p^2-8*p*r+10*p*s+2*r*s-2*s^2-1 = 0 := by
      apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
      push_cast
      linear_combination hf
    by_cases h' : b = 0
    · subst b
      have hl' : -26*p*s+10*s^2-2 = 0 := by
        apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
        push_cast
        linear_combination hl
      rcases hs with rfl|rfl
      · rw [show p = 4/13 by linarith] at hq hp
        linarith
      · linarith
    rw [show p = 2/3 by linarith [hb h']] at hq hp
    rcases hs with rfl|rfl <;> linarith
  have hp' : p = 1/2 := by linarith [ha h]
  have hb' : b = 0 := by by_contra hn; linarith [hb hn]
  subst p b
  rcases hs with rfl|rfl
  · refine ⟨rfl,rfl,?_,rfl⟩
    push_cast at hl
    linear_combination 2*hl/5
  push_cast at hl hf
  have he : 72*(r:ℂ)+30 = 0 := by linear_combination 2*r*hl-5*hf
  have hr' : 72*r+30 = 0 := by exact_mod_cast he
  linarith

theorem final_test {r : ℚ} (hr : r < 1/2) (hm : H r 1 (1/2) 2 0 = 0) : False := by
  unfold H at hm
  have he : (2*(r:ℂ)-3)*(4*r-5) = 0 := by linear_combination hm/8
  have he' : (2*r-3)*(4*r-5) = 0 := by
    apply (show Function.Injective (fun x : ℚ => (x:ℂ)) from Rat.cast_injective)
    push_cast
    exact he
  rcases mul_eq_zero.mp he' with e|e <;> linarith

end

end QS.ClockCurve.Curve.Middle
