module

public import QS.Lib.IndependentClockExclusionSource
public import QS.Lib.IndependentClockExclusionLogTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! In both dimensions only the shifted pressure coefficient r = d₀−3j b₁₁ is needed. At rate two
adding 8j b₁₁ Q/5 to N restores the same comparison even without setting b₁₁ to zero. All log
coefficients may live in an arbitrary extension field of ℂ. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

variable {T r w : ℂ}

def FirstAtOne (T r : ℂ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K) (m : K),
    Responds (ι T) (firstCol (ι T)) ∧ Responds (ι T) (freeCol (ι T) (ι r) m)

def SecondAtOne (T : ℂ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K),
    Responds (ι T) (secondCol (ι T))

def OppositeAtTwo (w : ℂ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K) (x : K),
    AtTwo x 0 ∧ (x = 0 → ∃ y, AtTwo y (ι w))

theorem FirstAtOne.test (h : FirstAtOne T r) (ht : T ≠ 0) :
    T^2 = -1 ∧ r = 26/3 := by
  obtain ⟨K,_,_,ι,m,h₁,h₀⟩ := h
  have hn : ι T ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr ht
  have hh := first_det h₁
  rw [mul_assoc (3*(ι T)^2)] at hh
  have he := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
  have hg : ι T^2 = -1 := by
    rcases mul_eq_zero.mp he with he|he
    · exact eq_neg_of_add_eq_zero_left he
    exact (free_half h₀ (by linear_combination he/2)).elim
  exact ⟨ι.injective (by rw [map_pow,map_neg,map_one,hg]),
    ι.injective (by rw [map_div₀,map_ofNat,map_ofNat,free_minus h₀ hg])⟩

theorem SecondAtOne.test (h : SecondAtOne T) : T = 0 := by
  obtain ⟨K,_,_,ι,he⟩ := h
  exact ι.injective (by rw [map_zero,second_drop he])

theorem OppositeAtTwo.test (h : OppositeAtTwo w) : w = 0 := by
  obtain ⟨K,_,_,ι,x,hx,hy⟩ := h
  obtain ⟨y,he⟩ := hy hx.vanish.1
  exact ι.injective (by rw [map_zero,he.vanish.2])

end
end QS.ClockExclusion.Corner
