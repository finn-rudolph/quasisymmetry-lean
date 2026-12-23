module

public import QS.Lib.ActiveClockFieldSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounds given a simultaneous pole scale for A and W, including the H-dominant test. -/

public section

namespace QS.ActiveClock.Polar

open Cert RowLift Packed MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ} {t : ℚ}

structure AtPole (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) : Prop where
  h : Orbit x δ
  order : IsOrder o
  fixed : ∀ i ∈ fixedState, x i ≠ 0 → o (x i) = 0
  ints : ∀ a : ℤ, (a : K) ≠ 0 → o (a : K) = 0
  norm : o (x 5 ^ 2 + x 12 ^ 2) = 0

@[expose] def Graded (x : ℕ → K) (o : K → ℚ) (t : ℚ) (is : List ℕ) :=
  ∀ i ∈ is, OrdGe o (x i) (grade i * t)

theorem Orbit.norm_ne (h : Orbit x δ) : x 5 ^ 2 + x 12 ^ 2 ≠ 0 :=
  right_ne_zero_of_mul (h.guard ▸ (one_ne_zero : (1 : K) ≠ 0) :
    24 * x 43 * (x 5 ^ 2 + x 12 ^ 2) ≠ 0)

theorem Orbit.ki_ne (h : Orbit x δ) : x 1 ≠ 0 := by
  intro h0
  have he := h.model.guard_k
  rw [h0, mul_zero] at he
  exact zero_ne_one he

theorem Orbit.principal_val (_h : Orbit x δ) :
    val x (piece M 4) = 48 * (x 1 ^ 2 * (x 5 ^ 2 + x 12 ^ 2)) *
      (4 * x 40 ^ 4 + x 42 ^ 2) := by
  have h₄ := ((num x 4).mul (var x 40).square.square).add (var x 42).square
  have hp : Gives x principal ((↑(48 : ℤ)) * (x 1 ^ 2 * ((x 5 ^ 2 + x 12 ^ 2) *
      ((↑(4 : ℤ)) * (x 40 ^ 2) ^ 2 + x 42 ^ 2)))) :=
    (num x 48).mul ((var x 1).square.mul ((G_val x).mul h₄))
  have hc := principal_check.2
  rw [check_eq x hc, hp (by simp only [check, Bool.and_eq_true] at hc; exact hc.1.2)]
  push_cast
  ring

namespace AtPole

variable (p : AtPole x δ o)
include p

theorem int_ge (a : ℤ) : OrdGe o (a : K) 0 :=
  or_iff_not_imp_left.mpr fun hn => (p.ints a hn).ge

theorem constant (i : ℕ) (hi : i ∈ fixedState) : OrdGe o (x i) 0 :=
  or_iff_not_imp_left.mpr fun hn => (p.fixed i hi hn).ge

theorem first (ha : OrdGe o (x 40) t) (hw : OrdGe o (x 41) t)
    (hh : OrdGe o (x 42) (2 * t)) : Graded x o t ratesState := by
  intro i hi
  simp only [ratesState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl) | hi
  · rwa [show grade 40 = 1 from rfl, Nat.cast_one, one_mul]
  · rwa [show grade 41 = 1 from rfl, Nat.cast_one, one_mul]
  · rwa [show grade 42 = 2 from rfl, Nat.cast_ofNat]
  · have hz : grade i = 0 := by
      have hall : ∀ j ∈ fixedState, grade j = 0 := by decide +kernel
      exact hall _ hi
    rw [hz, Nat.cast_zero, zero_mul]
    exact p.constant _ hi

theorem graded_val {q : Packed} {n : ℕ} {is : List ℕ} (ht : t < 0)
    (h₁ : limit q n = true) (h₂ : uses q is = true) (h : Graded x o t is) :
    Initial o (val x q) (val x (piece q n)) (n * t) :=
  val_initial p.order p.int_ge ht h₁ (fun i hi => h i (suppOk_spec h₂ i hi))

theorem pivots (ht : t < 0) (hr : Graded x o t ratesState) : Graded x o t pivotState := by
  intro i hi
  simp only [pivotState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · have hh := (p.graded_val ht polar_limits.1 flow_support.1 hr).bound
    rw [p.h.L_val L_ok] at hh
    rwa [show grade 44 = 1 from rfl]
  · have hh := (p.graded_val ht polar_limits.2 flow_support.2.1 hr).bound
    rw [p.h.B_val B_ok] at hh
    rwa [show grade 45 = 2 from rfl]
  · exact hr _ hi

theorem quad (ht : t < 0) (hr : Graded x o t ratesState) : Graded x o t quadState := by
  have hh := p.pivots ht hr
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · have h' := (p.graded_val ht flow_support.2.2.2.1 flow_support.2.2.2.2 hh).bound
    rw [p.h.DL_val] at h'
    rwa [show grade 46 = 2 from rfl]
  · exact hh _ hi

theorem top_eq [CharZero K] (ht : t < 0) (hr : Graded x o t ratesState) :
    Higher o (4 * x 40 ^ 4 + x 42 ^ 2) (4 * t) := by
  have hh := (p.graded_val ht principal_check.1 M_support (p.quad ht hr)).finish p.order p.h.M_eq
  rw [p.h.principal_val, Nat.cast_ofNat] at hh
  have h48 : (48 : K) ≠ 0 := by norm_num
  have hki := p.h.ki_ne
  have hn := p.h.norm_ne
  apply Higher.cancel p.order (mul_ne_zero h48 (mul_ne_zero (pow_ne_zero 2 hki) hn)) _ hh
  have h48' : o 48 = 0 := by simpa using p.ints 48 (by norm_num)
  rw [p.order.mul _ _ h48 (mul_ne_zero (pow_ne_zero _ hki) hn), h48',
    p.order.mul _ _ (pow_ne_zero _ hki) hn, p.norm, p.order.pow hki,
    p.fixed 1 (by decide) hki, mul_zero, add_zero, add_zero]

theorem H_bound [CharZero K] (ht : t < 0) (ha : OrdGe o (x 40) t)
    (hw : OrdGe o (x 41) t) : OrdGe o (x 42) (2 * t) := by
  by_contra hn
  obtain ⟨hh, hh'⟩ := not_or.mp hn
  let u := o (x 42) / 2
  have hu : u < t := by unfold u; linarith
  have htop := p.top_eq (hu.trans ht)
    (p.first (ha.mono hu.le) (hw.mono hu.le) (Or.inr (by unfold u; linarith)))
  have hl := p.order.ge_mul (p.int_ge 4) (p.order.ge_pow ha 4)
  norm_num at hl
  have h₁ := htop.sub p.order (Higher.of_ge hl (by linarith))
  rw [add_sub_cancel_left] at h₁
  have h₂ := h₁.resolve_left (pow_ne_zero _ hh)
  rw [p.order.pow hh] at h₂
  unfold u at h₂
  norm_num at h₂
  linarith

end AtPole

end QS.ActiveClock.Polar
