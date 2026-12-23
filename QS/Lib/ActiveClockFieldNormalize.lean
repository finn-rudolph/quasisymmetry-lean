module

public import QS.Lib.ActiveClockFieldRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Passage from a pole of the Laurent orbit to an abstract radial chart. -/

public section

namespace QS.ActiveClock.Polar

open RowLift MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {e : K}
    {δ : Derivation ℤ K K} {o : K → ℚ}

namespace Scale

variable [CharZero K] (p : Scale x δ o e) (ha : e * x 40 = 1)
include p ha

theorem radial {u : controlled p.order (e • δ)}
    {z : ℕ → controlled p.order (e • δ)}
    (hu : u.val = e) (hz : ∀ i ∈ allowed, (z i).val = scaled e x i) :
    Radial z u (controlledD p.order (e • δ)) := by
  have hf (i : ℕ) (hi : i ∈ fixedState) : (z i).val = x i := by
    have hall : ∀ j ∈ fixedState, j ∈ allowed ∧ grade j = 0 := by decide +kernel
    rw [hz _ (hall i hi).1, scaled, (hall i hi).2, pow_zero, one_mul]
  have hw : (z 41).val = e * x 41 := by
    rw [hz 41 (by decide), scaled, show grade 41 = 1 from rfl, pow_one]
  have hl : (z 44).val = e * x 44 := by
    rw [hz 44 (by decide), scaled, show grade 44 = 1 from rfl, pow_one]
  have hs : (z 42).val = e ^ 2 * x 42 := hz 42 (by decide)
  have h₀ (a : controlled p.order (e • δ)) :
      (controlledD p.order (e • δ) a).val = e * δ a.val := rfl
  have ht : (2 : controlled p.order (e • δ)).val = 2 := coe_number _ 2
  refine ⟨lift_chart hu hz p.h ha, fun h => p.ne (hu.symm.trans (congrArg Subtype.val h)),
    ?_, controlled_local p.order _, controlled_nat p.order _ p.ints, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [controlled_unit, hu]
    exact not_not.mpr (Or.inr p.pos)
  · apply Subtype.ext
    simp only [h₀, Subring.coe_mul, sub_eq_add_neg, Subring.coe_neg, Subring.coe_add, ht, hu, hl, p.h.de ha]
  · apply Subtype.ext
    simp only [h₀, Subring.coe_mul, sub_eq_add_neg, Subring.coe_neg, Subring.coe_add,
      ht, hu, hl, hw, hs, p.h.dw_scaled ha]
  · apply Subtype.ext
    simp only [h₀, Subring.coe_mul, sub_eq_add_neg, Subring.coe_neg, Subring.coe_add, hw, hf 5 (by decide), hf 12 (by decide),
      p.h.dp_scaled ha]
  · apply Subtype.ext
    simp only [h₀, Subring.coe_mul, Subring.coe_add, hw, hf 5 (by decide), hf 12 (by decide),
      p.h.dy_scaled ha]
  · apply Subtype.ext
    simp only [h₀, Subring.coe_mul, Subring.coe_neg, ht, hf 43 (by decide),
      p.h.dz_scaled ha]
  · refine ⟨-z 0 * z 4 + z 0 * z 5, Subtype.ext ?_⟩
    simp only [h₀, Subring.coe_mul, Subring.coe_neg, Subring.coe_add, hu, hf 0 (by decide),
      hf 4 (by decide), hf 5 (by decide), p.h.model.d_k]
  · refine ⟨z 1 * z 4 - z 1 * z 5, Subtype.ext ?_⟩
    simp only [h₀, Subring.coe_mul, sub_eq_add_neg, Subring.coe_neg, Subring.coe_add, hu, hf 1 (by decide), hf 4 (by decide),
      hf 5 (by decide), p.h.model.d_ki]
  · refine ⟨-z 1 ^ 4 * z 2 ^ 2 + 2 * z 1 ^ 2 * z 2 * z 12 + z 2 ^ 2 + z 4 ^ 2, Subtype.ext ?_⟩
    simp only [h₀, Subring.coe_mul, Subring.coe_neg, Subring.coe_add,
      Subring.coe_pow, ht, hu, hf 1 (by decide), hf 2 (by decide), hf 4 (by decide),
      hf 12 (by decide), p.h.model.d_x]
  · apply Subtype.ext
    rw [h₀, hf 2 (by decide), p.h.model.d_nu, mul_zero]; rfl
  · apply Subtype.ext
    rw [h₀, hf 35 (by decide), p.h.model.d_I2, mul_zero]; rfl

theorem normalize {i : K} (hi : i ^ 2 = -1) (hd : δ i = 0) :
    ∃ (z : ℕ → controlled p.order (e • δ)) (u j : controlled p.order (e • δ)),
      Radial z u (controlledD p.order (e • δ)) ∧ j ^ 2 = -1 ∧
      controlledD p.order (e • δ) j = 0 := by
  obtain ⟨he, hz⟩ := p.control ha
  let z : ℕ → controlled p.order (e • δ) :=
    fun k => if h : k ∈ allowed then ⟨scaled e x k, hz k h⟩ else 0
  have hz' : ∀ k ∈ allowed, (z k).val = scaled e x k := by
    intro k hk
    simp only [z, dite_eq_left hk]
  have hne : i ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  have ho := p.order.pow hne 2
  rw [hi, p.order.neg_one, Nat.cast_ofNat] at ho
  have hd' : (e • δ : Derivation ℤ K K) i = 0 := by
    change e * δ i = 0
    rw [hd, mul_zero]
  have hm : Control (e • δ) o i := .of_const (Or.inr (by linarith)) hd'
  refine ⟨z, ⟨e, he⟩, ⟨i, hm⟩, p.radial ha rfl hz', Subtype.ext ?_, Subtype.ext hd'⟩
  exact hi

end Scale

end QS.ActiveClock.Polar
