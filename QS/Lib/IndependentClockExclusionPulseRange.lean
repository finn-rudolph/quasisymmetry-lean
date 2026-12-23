module

public import QS.Lib.IndependentClockExclusionPulseSound

/-! Reading a checked support statement in an arbitrary subfield.
The support allows the leading constants, the first tilt, the first
spin and all the scalar profiles. -/

public section

namespace QS.ClockExclusion.Series.Pulse

open ActiveClock Cert Packed

variable {K : Type*} [Field K] {y : ℕ → K} {I : Subfield K}

theorem only_fixed {p : Packed} (ht : onlyScalars p = true)
    (hf : ∀ i, fixed i → y i ∈ I) : val y p ∈ I := by
  have he := (Bool.and_eq_true_iff.mp ht).2
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_range] at he
  suffices ∀ q : CPoly, (∀ e ∈ q, e.1 = 0 ∨ e.2 < 256^42 ∧
      ∀ i < 42, digit e.2 i = 0 ∨ fixed i) → eval y q ∈ I from this _ he
  intro q
  induction q with
  | nil => intro _;rw [eval_nil]; exact I.zero_mem
  | cons e q ih =>
    intro hq
    rw [eval_cons]
    apply I.add_mem _ (ih fun e he => hq e (List.mem_cons_of_mem _ he))
    rcases hq e List.mem_cons_self with hz|⟨hb,hu⟩
    · rw [hz,Int.cast_zero,zero_mul]
      exact I.zero_mem
    apply I.mul_mem (I.intCast_mem _)
    rw [mono_eq_prod y (le_refl _)]
    apply I.prod_mem
    intro i _
    by_cases hi : i < 42
    · rcases hu i hi with hd|hd
      · rw [hd,pow_zero]
        exact I.one_mem
      exact I.pow_mem (hf i hd) _
    have ha : e.2 < 256^i := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [digit,Nat.div_eq_of_lt ha,Nat.zero_mod,pow_zero]
    exact I.one_mem

theorem original {p : Packed} (ht : onlyScalars (normal p) = true)
    (h : Kinematics y) (hs : 2*y 39^2+y 2^2 = 0)
    (hc : ∀ c ∈ transported ++ Cubic.lastInputs, Gives y c.2 (y c.1))
    (hf : ∀ i, fixed i → y i ∈ I) : val y p ∈ I := by
  have he := only_fixed ht hf
  rw [normal_val h hs hc _ (Bool.and_eq_true_iff.mp ht).1] at he
  have hn := pow_ne_zero 8 (left_ne_zero_of_mul_eq_one h.n)
  have hk := pow_ne_zero 8 (left_ne_zero_of_mul_eq_one h.k)
  have hd := I.mul_mem (I.pow_mem (hf 0 (.inl (by decide))) 8)
    (I.pow_mem (hf 2 (.inl (by decide))) 8)
  have hh := I.div_mem he hd
  rwa [mul_comm,mul_div_cancel_right₀ _ (mul_ne_zero hk hn)] at hh

end QS.ClockExclusion.Series.Pulse
