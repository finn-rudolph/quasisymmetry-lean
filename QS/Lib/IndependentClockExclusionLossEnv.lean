module

public import QS.Lib.IndependentClockExclusionLossTerms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Recover the normalized jets and both transported modes over any
coefficient ring receiving the first valuation ring. The inverse scalar
rates used here are all in ℂ, even when the target is a series ring. -/

@[expose] public section

namespace QS.ClockExclusion.Harmonic

open Cert PressurePlace PressurePlace.Face

noncomputable section

variable {K : Type*} [CommRing K] (ι : ℂ →+* K) (j n : ℂ) (z : ℕ → K)

def grow (a b : K) := ι ((2*j*n)⁻¹)*(a-ι j*b)
def opposite (a b : K) := ι ((2*j*n)⁻¹)*(a+ι j*b)

theorem invert (hj : j ≠ 0) (hn : n ≠ 0) (a b : K) :
    ι j*ι n*(grow ι j n a b+opposite ι j n a b) = a ∧
    ι n*((-1)*grow ι j n a b+opposite ι j n a b) = b := by
  have he : 2*ι j*ι n*ι ((2*j*n)⁻¹) = 1 := by
    rw [← map_ofNat ι 2,← map_mul,← map_mul,← map_mul,
      mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hj) hn),map_one]
  unfold grow opposite
  constructor
  · linear_combination a*he
  linear_combination b*he

def view : ℕ → K
  | 0 => ι j
  | 2 => ι n
  | 3 => ι n⁻¹
  | 4 => ι ((j*n)⁻¹)*z 4
  | 5 => ι ((j*n)⁻¹)*z 5
  | 6 => ι ((j*n)⁻¹)^2*z 6
  | 7 => ι ((j*n)⁻¹)^3*z 7
  | 8 => ι ((j*n)⁻¹)^4*z 8
  | 9 => ι ((j*n)⁻¹)^5*z 9
  | 10 => ι ((j*n)⁻¹)^6*z 10
  | 11 => ι ((j*n)⁻¹)^7*z 11
  | 13 => ι ((j*n)⁻¹)*z 13
  | 14 => ι ((j*n)⁻¹)^2*z 14
  | 15 => ι ((j*n)⁻¹)^3*z 15
  | 16 => ι ((j*n)⁻¹)^4*z 16
  | 17 => ι ((j*n)⁻¹)^5*z 17
  | 18 => ι ((j*n)⁻¹)^6*z 18
  | 19 => grow ι j n (z 19) (z 20)
  | 20 => opposite ι j n (z 19) (z 20)
  | 21 => grow ι j (n^2) (z 21) (z 22)
  | 22 => opposite ι j (n^2) (z 21) (z 22)
  | i => z i

theorem inputs_view (hj : j ≠ 0) (hn : n ≠ 0)
    (h₀ : z 0 = 1) (h₁ : z 1 = 1) (h₂ : z 2 = ι n) (h₃ : z 3 = ι n⁻¹) :
    inputs (view ι j n z) = z := by
  have hr : ι j*ι n*ι ((j*n)⁻¹) = 1 := by
    rw [← map_mul,← map_mul,mul_inv_cancel₀ (mul_ne_zero hj hn),map_one]
  have hr' (i : ℕ) : (ι j*ι n)^i*ι ((j*n)⁻¹)^i = 1 := by rw [← mul_pow,hr,one_pow]
  obtain ⟨ha,hb⟩ := invert ι j n hj hn (z 19) (z 20)
  obtain ⟨hc,hd⟩ := invert ι j (n^2) hj (pow_ne_zero _ hn) (z 21) (z 22)
  rw [map_pow] at hc hd
  funext i
  rcases le_or_gt 23 i with hi|hi
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    rfl
  interval_cases i <;>
    simp only [inputs,model,rate,Harmonic.j,Harmonic.n,Edge.prod,Edge.sum,Formula.val,
      val_power,view,Int.cast_one,Int.cast_neg,h₀,h₁,h₂,h₃,ha,hb,hd] <;>
    first | rw [← mul_assoc,hr,one_mul] | rw [← mul_assoc,hr',one_mul] |
      simpa only [sq,mul_assoc] using hc

end
end QS.ClockExclusion.Harmonic
