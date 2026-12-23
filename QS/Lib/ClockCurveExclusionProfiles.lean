module

public import QS.Lib.ClockCurveExclusionFull
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compare the profile constants before matching any higher jet. All polynomial comparisons are
in characteristic zero. -/

@[expose] public section

namespace QS.ClockCurve.Curve

noncomputable section

variable (u : Curve)

def Signature (δ c₀ : ℂ) :=
  u.B = 0 ∧ u.C₂₁ = 0 ∧ u.Δ = δ ∧ u.C₀ = c₀

def SmallType := u.Signature 0 (1/12) ∨ u.Signature (3/2) (7/2) ∨ u.Signature (-1/2) (1/6)

/-- The ordinary table before the order-three test on the divergent
linear row. The last three entries are the three possibilities for a
linear tilt. -/
def OrdinaryTable :=
  u.B = 0 ∧ u.C₂₁ = 0 ∧
  ((u.d₀ = 12*u.Δ + 7 ∧ u.C₀ = -u.d₀^2/120 - u.d₀/10 + 13/40) ∨
   (u.d₀ = -8/9 ∧ u.C₀ = (324*u.Δ^2 + 234*u.Δ + 79)/162) ∨
   (u.d₀ = 8 + 400/583 ∧ u.C₀ = (4078668*u.Δ^2 - 6817602*u.Δ + 7244253)/2039334) ∨
   (u.d₀ = 177/4 ∧ u.C₀ = (173712*u.Δ^2 - 1834833*u.Δ + 10436082)/86856))

theorem SmallType.no_ordinary {u : Curve} (h : u.SmallType) (ht : u.OrdinaryTable) : False := by
  rcases h with ⟨_, _, hδ, hc⟩ | ⟨_, _, hδ, hc⟩ | ⟨_, _, hδ, hc⟩ <;>
    rcases ht.2.2 with ⟨hd, hh⟩ | ⟨hd, hh⟩ | ⟨hd, hh⟩ | ⟨hd, hh⟩ <;>
    norm_num [hd,hδ,hc] at hh

theorem SmallType.no_full {u : Curve} (h : u.SmallType) {r L : ℂ} (hf : u.Coeff r L) : False := by
  have hq := hf.profile
  have hn := hf.ng
  rcases h with ⟨hh, h₂, hδ, hc⟩ | ⟨hh, h₂, hδ, hc⟩ | ⟨hh, h₂, hδ, hc⟩ <;>
    norm_num [g, hh, h₂, hδ, hc] at hq; norm_num [g, hh, h₂, hδ] at hn

def fast := u.d₀ = 12*u.Δ + 7 ∧ u.C₀ = -u.d₀^2/120 - u.d₀/10 + 13/40
def linear := u.d₀ = 8 + 400/583 ∧ u.C₀ = (4078668*u.Δ^2 - 6817602*u.Δ + 7244253)/2039334

def fastEq (x : ℂ) := 1228*x^2 - 172*x - 3
def linearEq (x : ℂ) := 8497225*x^2 + 14984849*x + 5666416

variable {u} {r L : ℂ}

theorem fast_eq (h : u.Coeff r L) (hB : u.B = 0) (hC : u.C₂₁ = 0)
    (he : u.fast) : fastEq u.g = 0 := by
  have h₁ := u.Δ_eq
  rw [hB, mul_zero, sub_zero] at h₁
  have h₂ := h.profile
  rw [hC, mul_zero, sub_zero, he.2, he.1, h₁] at h₂
  unfold fastEq
  linear_combination -10 * h₂

theorem linear_eq (h : u.Coeff r L) (hB : u.B = 0) (hC : u.C₂₁ = 0)
    (he : u.linear) : linearEq u.g = 0 := by
  have h₁ := u.Δ_eq
  rw [hB, mul_zero, sub_zero] at h₁
  have h₂ := h.profile
  rw [hC, mul_zero, sub_zero, he.2, h₁] at h₂
  unfold linearEq
  linear_combination (339889/2) * h₂

theorem disjoint (x : ℂ) (h : fastEq x = 0) (h' : linearEq x = 0) : False := by
  unfold fastEq at h
  unfold linearEq at h'
  have he : x = -(8497225*3+1228*5666416)/(8497225*172+1228*14984849) := by
    linear_combination (1228*h' - 8497225*h)/(8497225*172+1228*14984849)
  rw [he] at h
  norm_num at h

theorem fast_det (h : u.Coeff r L) (hB : u.B = 0) (hC : u.C₂₁ = 0)
    (he : u.fast) : u.present 2 2 := by
  apply h.second_ne.mp
  intro ht
  have hq := fast_eq h hB hC he
  have h₁ := u.Δ_eq
  rw [hB, mul_zero, sub_zero] at h₁
  rw [second, u.D₀_eq, hB, he.1, h₁] at ht
  unfold fastEq at hq
  have hh : u.g = 1390/27552 := by linear_combination (1228*ht + 54*hq)/27552
  rw [hh] at hq
  norm_num at hq

theorem linear_det (h : u.Coeff r L) (hB : u.B = 0) (hC : u.C₂₁ = 0)
    (he : u.linear) : u.present 2 2 := by
  apply h.second_ne.mp
  intro ht
  have hq := linear_eq h hB hC he
  have h₁ := u.Δ_eq
  rw [hB, mul_zero, sub_zero] at h₁
  rw [second, u.D₀_eq, hB, he.1, h₁] at ht
  unfold linearEq at hq
  have hh : u.g = -(18*5666416+8497225*(8+400/583))/(18*14984849-8497225*(8+800/583)) := by
    linear_combination (18*hq-8497225*ht)/(18*14984849-8497225*(8+800/583))
  rw [hh] at hq
  norm_num at hq

end

end QS.ClockCurve.Curve
