module

public import QS.Lib.IndependentClockDimensionWeights
import Mathlib.Tactic.Linarith

/-! Polar estimates at a pole of p with non-isotropic limiting slope
and all parameters, oscillators and tilt bounded. -/

@[expose] public section

namespace QS.IndependentClock.Pole

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {o : K → ℚ} {δ : Derivation ℤ K K} {t : ℚ}

structure Normal (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) : Prop where
  orbit : Orbit x δ
  order : IsOrder o
  ints : ∀ a : ℤ, (a : K) ≠ 0 → o (a : K) = 0
  fixed : ∀ i ∈ fixedState, i ≠ 5 → i ≠ 12 → i ≠ 43 → x i ≠ 0 → o (x i) = 0
  yn : OrdGe o (x 12) (-1)
  pn : x 5 ≠ 0
  pole : o (x 5) = -1
  norm : o (x 5 ^ 2 + x 12 ^ 2) = -2

namespace Normal

variable [CharZero K] (b : Normal x δ o)
include b

omit [CharZero K] in
theorem int_ge (a : ℤ) : OrdGe o (a : K) 0 :=
  or_iff_not_imp_left.mpr fun hn => (b.ints a hn).ge

theorem inverse_norm : o (x 43) = 2 := by
  have h := b.orbit.guard
  have hn := b.orbit.norm_ne
  have h24 : (24 : K) ≠ 0 := by norm_num
  have hz : x 43 ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_mul] at h
    exact zero_ne_one h
  have hc : o 24 = 0 := by simpa using b.ints 24 (by norm_num)
  have he := congrArg o h
  rw [b.order.mul _ _ (mul_ne_zero h24 hz) hn, b.order.mul _ _ h24 hz, b.norm,
    hc, b.order.one] at he
  linarith

theorem first (ha : OrdGe o (x 40) t) (hw : OrdGe o (x 41) t)
    (hh : OrdGe o (x 42) (2 * t)) : Grading x o t ratesState := by
  intro i hi
  simp only [ratesState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl) | hi
  · simpa [grade, extra] using ha
  · simpa [grade, extra] using hw
  · simpa [grade, extra] using hh
  by_cases hp : i = 5
  · subst i
    simpa [grade, extra] using (OrdGe.of_eq b.pole)
  by_cases hy : i = 12
  · subst i
    simpa [grade, extra] using b.yn
  by_cases hz : i = 43
  · subst i
    simpa [grade, extra] using (OrdGe.of_eq b.inverse_norm)
  have h₀ : ∀ j ∈ fixedState, j ≠ 5 → j ≠ 12 → j ≠ 43 →
      grade j = 0 ∧ j ≠ 44 ∧ j ≠ 45 ∧ j ≠ 46 := by decide +kernel
  obtain ⟨hg, h₁, h₂, h₃⟩ := h₀ i hi hp hy hz
  simp only [hg, Nat.cast_zero, zero_mul, extra, hp, hy, hz, h₁, h₂, h₃, ↓reduceIte,
    add_zero, sub_zero]
  exact or_iff_not_imp_left.mpr fun hn => (b.fixed i hi hp hy hz hn).ge

omit [CharZero K] in
theorem pivots (ht : t < -1) (hr : Grading x o t ratesState) :
    Grading x o t pivotState := by
  intro i hi
  simp only [pivotState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · have hh := (initial b.order b.int_ge ht polar_limits.1 pivot_total.1 flow_support.1 hr).bound
    rw [b.orbit.L_val L_ok] at hh
    convert hh using 1
    norm_num [grade, extra]
    ring
  · have hh := (initial b.order b.int_ge ht polar_limits.2 pivot_total.2 flow_support.2.1 hr).bound
    rw [b.orbit.B_val B_ok] at hh
    convert hh using 1
    norm_num [grade, extra]
    ring
  · exact hr _ hi

omit [CharZero K] in
theorem quad (ht : t < -1) (hr : Grading x o t ratesState) : Grading x o t quadState := by
  have hp := b.pivots ht hr
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · have hh := (initial b.order b.int_ge ht flow_support.2.2.2.1 derivative_total
      flow_support.2.2.2.2 hp).bound
    rw [b.orbit.DL_val] at hh
    convert hh using 1
    norm_num [grade, extra]
    ring
  · exact hp _ hi

/-- At a scale strictly above p only the previously checked principal
part of M in the rate grading survives. -/
theorem top (ht : t < -1) (hr : Grading x o t ratesState) :
    Higher o (4 * x 40 ^ 4 + x 42 ^ 2) (4 * t) := by
  have hh := (initial b.order b.int_ge ht principal_check.1 residual_total M_support
    (b.quad ht hr)).finish b.order b.orbit.M_eq
  rw [b.orbit.principal_val, Nat.cast_ofNat, Nat.cast_ofNat] at hh
  by_cases hz : 4 * x 40 ^ 4 + x 42 ^ 2 = 0
  · exact .inl hz
  have h48 : (48 : K) ≠ 0 := by norm_num
  have hki := b.orbit.ki_ne
  have hn := b.orbit.norm_ne
  have h48' : o 48 = 0 := by simpa using b.ints 48 (by norm_num)
  have ht' := hh.resolve_left
    (mul_ne_zero (mul_ne_zero h48 (mul_ne_zero (pow_ne_zero 2 hki) hn)) hz)
  rw [b.order.mul _ _ (mul_ne_zero h48 (mul_ne_zero (pow_ne_zero 2 hki) hn)) hz,
    b.order.mul _ _ h48 (mul_ne_zero (pow_ne_zero _ hki) hn), h48',
    b.order.mul _ _ (pow_ne_zero _ hki) hn, b.norm, b.order.pow hki,
    b.fixed 1 (by decide) (by decide) (by decide) (by decide) hki, mul_zero] at ht'
  exact .inr (by linarith)

theorem H_bound (ht : t ≤ -1) (ha : OrdGe o (x 40) t)
    (hw : OrdGe o (x 41) t) : OrdGe o (x 42) (2 * t) := by
  by_contra hn
  obtain ⟨hh, hh'⟩ := not_or.mp hn
  let u := o (x 42) / 2
  have hu : u < t := by unfold u; linarith
  have htop := b.top (hu.trans_le ht)
    (b.first (ha.mono hu.le) (hw.mono hu.le) (Or.inr (by unfold u; linarith)))
  have hl := b.order.ge_mul (b.int_ge 4) (b.order.ge_pow ha 4)
  norm_num at hl
  have h₁ := htop.sub b.order (Higher.of_ge hl (by linarith))
  rw [add_sub_cancel_left] at h₁
  have h₂ := h₁.resolve_left (pow_ne_zero _ hh)
  rw [b.order.pow hh] at h₂
  unfold u at h₂
  norm_num at h₂
  linarith

end Normal

end QS.IndependentClock.Pole
