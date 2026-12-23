module

public import QS.Lib.IndependentClockExclusionRanks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Limiting equations after eliminating E and C₀. Keep complex R, g until the two residual equations
force their values. -/

@[expose] public section

namespace QS.ClockExclusion

noncomputable section

variable {r g : ℂ}

def residueN (r g : ℂ) :=
  2*(r-1)*(95*r^2*g-4*r^2+14*r*g^2-109*r*g+6*r-6*g^2+34*g-2)/15

structure Residue (r g : ℂ) : Prop where
  spin : g ≠ 0 → (r-1)*(9*r+2*g-4)/4 = 0
  fourth : residueN r g = 0

inductive Speed (r g : ℂ) : Prop
  | full (hr : r = 1)
  | half (hr : r = 1/2) (hg : g = 0)
  | thirds (hr : r = 2/3) (hg : g = -1)
  | sixteenths (hr : r = 7/16) (hg : g = 1/32)

theorem Residue.speed (h : Residue r g) : Speed r g := by
  by_cases hr : r = 1
  · exact .full hr
  have hr' := pow_ne_zero 2 (sub_ne_zero.mpr hr)
  have hn := h.fourth
  unfold residueN at hn
  by_cases hg : g = 0
  · refine .half ?_ hg
    rw [hg] at hn
    apply mul_left_cancel₀ hr'
    linear_combination (-15/8)*hn
  have hs := h.spin hg
  have he : g = 2-9*r/2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hr)
    linear_combination 2*hs
  rw [he] at hn
  have ht : (3*r-2)*(16*r-7) = 0 := by
    apply mul_left_cancel₀ hr'
    linear_combination (-5/2)*hn
  rcases mul_eq_zero.mp ht with ht|ht
  · have e : r = 2/3 := by linear_combination ht/3
    exact .thirds e (by rw [he,e]; norm_num)
  have e : r = 7/16 := by linear_combination ht/16
  exact .sixteenths e (by rw [he,e]; norm_num)

/-- Rank obstruction for rational rates below 3/5. -/
def LowRank (r g : ℂ) :=
  ∀ s : ℚ, s < 3/5 →
    (r = 1 → g ≠ 0 → 12*g^2 + Rank.B (s:ℂ)*g + Rank.C (s:ℂ) = 0 →
      Rank.D (s:ℂ)*g^2 + Rank.E (s:ℂ)*g + Rank.F (s:ℂ) = 0 → False) ∧
    (r = 2/3 → 15*(s:ℂ)^2-7*s-14 = 0 → 45*(s:ℂ)^2-25*s-26 = 0 → False) ∧
    (r = 7/16 → (16*(s:ℂ)-9)*(16*s+3) = 0 → 592*(s:ℂ)^2+1040*s-2577 = 0 → False)

theorem low_rank (r g : ℂ) : LowRank r g :=
  fun _ hs => ⟨fun _ _ => Rank.full_rank hs,fun _ => Rank.thirds,fun _ => Rank.sixteenths⟩

/-- Necessary determinant conditions at Z²t. At zero spin the third
column is omitted and Q,M suffice. -/
structure FirstDet (r g : ℂ) : Prop where
  half : r = 1/2 → (6:ℂ) = 0
  thirds : r = 2/3 → (308/9:ℂ) = 0
  sixteenths : r = 7/16 → (3848229/8388608:ℂ) = 0
  zero : r = 1 → g = 0 → (2:ℂ) = 0
  full : r = 1 → g ≠ 0 → 3*g*(g+1)*(2*g-1) = 0

theorem FirstDet.roots (hs : Speed r g) (h : FirstDet r g) :
    r = 1 ∧ (g = -1 ∨ g = 1/2) := by
  cases hs with
  | half hr _ => exact absurd (h.half hr) (by norm_num)
  | thirds hr _ => exact absurd (h.thirds hr) (by norm_num)
  | sixteenths hr _ => exact absurd (h.sixteenths hr) (by norm_num)
  | full hr =>
    have hn : g ≠ 0 := fun hg => two_ne_zero (h.zero hr hg)
    refine ⟨hr,?_⟩
    have he := h.full hr hn
    rw [mul_assoc (3*g)] at he
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (by norm_num) hn)) with e|e
    · left; linear_combination e
    right; linear_combination e/2

/-- Necessary determinant conditions at Z³t for the second pair alone. -/
structure SecondDet (r T : ℂ) : Prop where
  thirds : r = 2/3 → -58*T = 0
  sixteenths : r = 7/16 → -3749745*T/131072 = 0
  full : r = 1 → -4*T*(2*T^2-1)*(3*T^2+2) = 0

theorem SecondDet.roots {T : ℂ} (hs : Speed r (T^2)) (h : SecondDet r T) :
    (r = 1/2 ∧ T = 0) ∨ (r = 1 ∧ (T = 0 ∨ T^2 = 1/2 ∨ T^2 = -2/3)) := by
  cases hs with
  | half hr hg => exact .inl ⟨hr,(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hg⟩
  | thirds hr hg =>
    have he : T = 0 := by linear_combination -h.thirds hr/58
    rw [he] at hg
    norm_num at hg
  | sixteenths hr hg =>
    have he : T = 0 := by linear_combination (-131072/3749745)*h.sixteenths hr
    rw [he] at hg
    norm_num at hg
  | full hr =>
    refine .inr ⟨hr,?_⟩
    have he := h.full hr
    simp only [mul_eq_zero] at he
    rcases he with ((e|e)|e)|e
    · norm_num at e
    · exact .inl e
    · right; left; linear_combination e/2
    right; right; linear_combination e/3

end
end QS.ClockExclusion
