module

public import QS.Lib.IndependentClockSupportMinors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the rank tests along the coefficient inclusion. The shifted pressure need not be in
its range. -/

@[expose] public section

namespace QS.ClockExclusion.Support.Core

noncomputable section

variable {K : Type} [Field K] [CharZero K] {ι : ℂ →+* K}
  {R T : ℂ} {s : ℚ} {r u v : K}

omit [CharZero K] in
theorem cast_ne (ι : ℂ →+* K) {s t : ℚ} (h : s ≠ t) :
    ι (s:ℂ) ≠ ι (t:ℂ) := ι.injective.ne (by exact_mod_cast h)

private theorem full_below {s : ℚ} {g : ℂ} (hs : s < 1) (hne : s ≠ 3/5)
    (hq : 12*g^2 + Rank.B (s:ℂ)*g + Rank.C (s:ℂ) = 0)
    (hm : Rank.D (s:ℂ)*g^2 + Rank.E (s:ℂ)*g + Rank.F (s:ℂ) = 0) : False := by
  have hh : Rank.factor s ≠ 0 := by
    unfold Rank.factor
    have hp : 0 < 4*s^2-8*s+7 := by nlinarith [sq_nonneg (s-1)]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero _ ?_)) ?_) (pow_ne_zero _ ?_)) ?_) hp.ne' <;>
      intro h <;> apply hne <;> linarith
  have he := Rank.full hq hm
  unfold Rank.factor at hh he
  exact hh (by exact_mod_cast he)

theorem Kernel.below (h : Kernel (ι R) (ι T) (ι (s:ℂ)) r u v)
    (sp : Speed R (T^2)) (rank : LowRank R (T^2))
    (hs : s < 1) (hn : u ≠ 0 ∨ v ≠ 0) :
    (R = 1 ∧ T = 0 ∧ s = 0) ∨ (R = 1/2 ∧ T = 0 ∧ s = 1/2) ∨
    (R = 1 ∧ T ≠ 0 ∧ s = 3/5) := by
  obtain ⟨hq,hm⟩ := h.minors hn
  have h3 : ι (s:ℂ)-3 ≠ 0 := sub_ne_zero.mpr (by
    rw [map_ratCast]; exact_mod_cast (show s ≠ 3 by linarith))
  rw [← map_pow] at hq hm
  cases sp with
  | full hR =>
    rw [hR,map_one,qc_full] at hq
    have hq' := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) h3)
    by_cases hz : T = 0
    · left
      refine ⟨hR,hz,?_⟩
      simp only [hz,zero_pow (by decide : 2 ≠ 0),map_zero,mul_zero,zero_add,Rank.C] at hq'
      have h1 : ι (s:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by
        simpa using cast_ne ι (show s ≠ 1 by linarith))
      have he : ι (s:ℂ) = 0 := by
        apply mul_right_cancel₀ h1
        linear_combination hq'
      exact_mod_cast ι.injective (he.trans (map_zero ι).symm)
    specialize hm (ι.injective.ne hz |>.trans_eq (map_zero _))
    rw [hR,map_one,qm_full] at hm
    have hm' := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) h3)
    refine .inr (.inr ⟨hR,hz,?_⟩)
    by_contra ht
    have hf := if hlow : s < 3/5 then (rank s hlow).1 hR (pow_ne_zero _ hz)
      else full_below (g := T^2) hs ht
    apply hf
    · apply ι.injective
      simpa only [Rank.B,Rank.C,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using hq'
    apply ι.injective
    simpa only [Rank.D,Rank.E,Rank.F,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero]
      using hm'
  | half hR hg =>
    rw [hR,map_div₀,map_one,map_ofNat,hg,map_zero,qc_half] at hq
    have hh := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) h3)
    have he := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hh
    refine .inr (.inl ⟨hR,(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hg,?_⟩)
    have hs' : (s:ℂ) = 1/2 := by
      apply ι.injective
      rw [map_div₀,map_one,map_ofNat]
      linear_combination he/2
    have heq : (s:ℂ) = ((1/2:ℚ):ℂ) := by push_cast; exact hs'
    exact_mod_cast heq
  | thirds hR hg =>
    have ht : ι T ≠ 0 := by
      intro hz
      have hh := congrArg ι hg
      rw [map_pow,hz,map_neg,map_one] at hh
      norm_num at hh
    specialize hm ht
    rw [hR,map_div₀,map_ofNat,map_ofNat,hg,map_neg,map_one,qc_thirds] at hq
    rw [hR,map_div₀,map_ofNat,map_ofNat,hg,map_neg,map_one,qm_thirds] at hm
    exfalso
    have hf := if hlow : s < 3/5 then (rank s hlow).2.1 hR else Rank.thirds (s := (s:ℂ))
    apply hf
    · apply ι.injective
      simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using
        (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) h3)
    apply ι.injective
    simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using
      (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) h3)
  | sixteenths hR hg =>
    have ht : ι T ≠ 0 := by
      intro hz
      have hh := congrArg ι hg
      rw [map_pow,hz,map_div₀,map_one,map_ofNat] at hh
      norm_num at hh
    specialize hm ht
    simp only [hR,hg,map_div₀,map_one,map_ofNat,qc_last,qm_last] at hq hm
    exfalso
    have hf := if hlow : s < 3/5 then (rank s hlow).2.2 hR else Rank.sixteenths (s := (s:ℂ))
    apply hf
    · apply ι.injective
      simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using
        (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) h3)
    apply ι.injective
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using
      (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) h3)

end
end QS.ClockExclusion.Support.Core
