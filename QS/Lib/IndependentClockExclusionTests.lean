module

public import QS.Lib.IndependentClockExclusionShort
import Mathlib.Tactic.NormNum

/-! Apply the rate-one source tests. Each comparison is made
over an extension field, and allows an arbitrary finite polynomial
in log t. -/

@[expose] public section

namespace QS.ClockExclusion.Corner

noncomputable section

structure FirstTest (R T r : ℂ) : Prop where
  half : R = 1/2 → T^2 = 0 → zeroFirst true
  thirds : R = 2/3 → T^2 = -1 →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K), thirdsFirst (ι T)
  last : R = 7/16 → T^2 = 1/32 →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K), lastFirst (ι T)
  zero : R = 1 → T = 0 → zeroFirst false
  full : R = 1 → T ≠ 0 → FirstAtOne T r

structure SecondTest (R T : ℂ) : Prop where
  thirds : R = 2/3 → T^2 = -1 →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K), thirdsSecond (ι T)
  last : R = 7/16 → T^2 = 1/32 →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K), lastSecond (ι T)
  full : R = 1 → T ≠ 0 → SecondAtOne T

variable {R T r : ℂ}

theorem FirstTest.endpoints (h : FirstTest R T r) (hs : Speed R (T^2)) :
    R = 1 ∧ T^2 = -1 ∧ r = 26/3 := by
  cases hs with
  | half hr hg => exact (h.half hr hg).absurd.elim
  | thirds hr hg =>
    obtain ⟨K,_,_,ι,hh⟩ := h.thirds hr hg
    exact (hh.absurd (by rw [← map_pow,hg,map_neg,map_one])).elim
  | sixteenths hr hg =>
    obtain ⟨K,_,_,ι,hh⟩ := h.last hr hg
    exact (hh.absurd (by rw [← map_pow,hg,map_div₀,map_one,map_ofNat])).elim
  | full hr =>
    have hn : T ≠ 0 := fun he => (h.zero hr he).absurd
    exact ⟨hr,(h.full hr hn).test hn⟩

theorem SecondTest.endpoints (h : SecondTest R T) (hs : Speed R (T^2)) :
    (R = 1/2 ∨ R = 1) ∧ T = 0 := by
  cases hs with
  | half hr hg => exact ⟨.inl hr,(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hg⟩
  | thirds hr hg =>
    obtain ⟨K,_,_,ι,hh⟩ := h.thirds hr hg
    exact (hh.absurd (by rw [← map_pow,hg,map_neg,map_one])).elim
  | sixteenths hr hg =>
    obtain ⟨K,_,_,ι,hh⟩ := h.last hr hg
    exact (hh.absurd (by rw [← map_pow,hg,map_div₀,map_one,map_ofNat])).elim
  | full hr => exact ⟨.inr hr,Classical.byContradiction fun hn => hn (h.full hr hn).test⟩

end
end QS.ClockExclusion.Corner
