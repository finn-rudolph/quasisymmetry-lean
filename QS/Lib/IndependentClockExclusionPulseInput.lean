module

public import QS.Lib.IndependentClockExclusionPulseRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The third curl pivot makes the first spin coefficient a scalar.
The remaining free speed and spin entries are not assumed scalar. -/

public section

namespace QS.ClockExclusion.Series.Pulse

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

omit [CharZero K] in
theorem inverse_mem {a b : K} {I : Subfield K} (h : a*b = 1) (ha : a ∈ I) : b ∈ I := by
  have he : b = a⁻¹ := by
    have hn := left_ne_zero_of_mul_eq_one h
    apply mul_left_cancel₀ hn
    rw [h,mul_inv_cancel₀ hn]
  rw [he]
  exact I.inv_mem ha

theorem inputs (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) (hj : y 29 = 0)
    (ι : ℂ →+* K) (κ n A a : ℂ)
    (hk : y 0 = ι κ) (hn : y 2 = ι n) (hx : x₁ y = ι A) (ha : E y = ι a)
    (hp : ∀ i, 25 ≤ i → i < 39 → ∃ z : ℂ, y i = ι z) :
    ∀ i, fixed i → y i ∈ ι.fieldRange := by
  have h₀ : y 0 ∈ ι.fieldRange := ⟨_,hk.symm⟩
  have h₂ : y 2 ∈ ι.fieldRange := ⟨_,hn.symm⟩
  intro i hi
  rcases hi with hl|⟨hl,hr⟩|rfl
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact h₀
    · exact inverse_mem h.k h₀
    · exact h₂
    exact inverse_mem h.n h₂
  · by_cases he : i = 39
    · subst i
      exact ⟨A,hx.symm⟩
    obtain ⟨z,hz⟩ := hp i hl (by omega)
    exact ⟨z,hz.symm⟩
  have hs := Cubic.spin_relation h r hb hd hj
  obtain ⟨b,hb'⟩ := hp 25 (by decide) (by decide)
  obtain ⟨c,hc⟩ := hp 30 (by decide) (by decide)
  refine ⟨(-304*a^2+78*a+30*b+40*c+151)/(10*n),?_⟩
  simp only [map_div₀,map_add,map_mul,map_neg,map_pow,map_ofNat,← hn,← ha,← hb',← hc]
  have hne := mul_ne_zero (show (10:K) ≠ 0 by norm_num) (left_ne_zero_of_mul_eq_one h.n)
  apply (div_eq_iff hne).mpr
  linear_combination -hs

end QS.ClockExclusion.Series.Pulse
