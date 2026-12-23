module

public import QS.Lib.ParticularPlaceProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Profile shifts shared across the pole comparisons. H is j₂/n and C stands
for c₃₀−c₁₂. We include H even in the finite-spin comparisons. -/

@[expose] public section

namespace QS.PressurePlace.Pole

variable {E d H C g r y : ℂ}

noncomputable section

def Hcoef (p : PressureProfiles) := (p.j₂ : ℂ) / p.n
def Ccoef (p : PressureProfiles) := (p.b 3 0 : ℂ) - p.b 1 2

def Full (E d H C : ℂ) := E = -1 / 2 ∧ H = -d / 2 ∧ C = 1 / 6
def Half (E C : ℂ) := E = 0 ∧ C = 1 / 12

def FastProfile (E d H C : ℂ) :=
  d = 12 * E + 7 ∧ C = -H / 5 - d ^ 2 / 120 - d / 10 + 13 / 40

def TiltProfile (E d H C y : ℂ) :=
  d = 8 + 80 * y ∧
    ((y = -1 / 9 ∧ C = H / 3 + (324 * E ^ 2 + 234 * E + 79) / 162) ∨
     (y = 5 / 583 ∧ C = H / 3 + (4078668 * E ^ 2 - 6817602 * E + 7244253) / 2039334))

def SpinProfile (E d H C r g : ℂ) :=
  H = 0 ∧ g ≠ 0 ∧
    ((r = -1 ∧ E = -1 / 2 - 3 * g ∧ C = (58 * g ^ 2 + 8 * g + 1) / 6 ∧
      (d + 9 * g) * (2 * g - 1) + g = 0) ∨
     (r = -2 / 3 ∧ E = 3 / 2 ∧ C = 7 / 2 ∧ g = -1))

theorem Full.fast (h : Full E d H C) (hf : FastProfile E d H C) : False := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, he⟩ := hf
  norm_num at he

theorem Full.tilt (h : Full E d H C) (ht : TiltProfile E d H C y) : False := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, (⟨rfl, he⟩ | ⟨rfl, he⟩)⟩ := ht <;> norm_num at he

theorem SpinProfile.bounded (h : SpinProfile E d H C r g)
    (hb : Full E d H C ∨ Half E C) : False := by
  rcases h with ⟨-, hn, (⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩)⟩
  · rcases hb with ⟨he, -⟩ | ⟨he, hc⟩
    · exact hn (by linear_combination -he / 3)
    rw [show g = -1 / 6 by linear_combination -he / 3] at hc
    norm_num at hc
  · rcases hb with ⟨he, -⟩ | ⟨he, -⟩ <;> norm_num at he

theorem SpinProfile.unique {r' g' : ℂ} (h : SpinProfile E d H C r g)
    (h' : SpinProfile E d H C r' g') : r' = r ∧ g' = g := by
  have different (g : ℂ) (he : (-1 : ℂ) / 2 - 3 * g = 3 / 2)
      (hc : (58 * g ^ 2 + 8 * g + 1) / 6 = 7 / 2) : False := by
    rw [show g = -2 / 3 by linear_combination -he / 3] at hc
    norm_num at hc
  rcases h.2.2 with ⟨rfl, he, hc, -⟩ | ⟨rfl, he, hc, rfl⟩ <;>
    rcases h'.2.2 with ⟨rfl, he', hc', -⟩ | ⟨rfl, he', hc', rfl⟩
  · exact ⟨rfl, by linear_combination (he' - he) / 3⟩
  · exact (different g (he.symm.trans he') (hc.symm.trans hc')).elim
  · exact (different g' (he'.symm.trans he) (hc'.symm.trans hc)).elim
  · exact ⟨rfl, rfl⟩

end

end QS.PressurePlace.Pole
