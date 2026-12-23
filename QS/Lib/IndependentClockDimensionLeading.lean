module

public import QS.Lib.ActiveClockFieldLogSplit
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A small rational residue calculus. At a pole of curvature, logarithmic
derivatives for k ∂ₖ have rational leading values and can be compared
without constructing a second residue field. -/

@[expose] public section

namespace QS.IndependentClock.AtPole

open ActiveClock ActiveClock.LogOrder MomentField

variable {K : Type*} [Field K] [CharZero K] {o : K → ℚ} {D : Derivation ℤ K K}
  {a b : K} {r s : ℚ}

def Near (o : K → ℚ) (a : K) (r : ℚ) := Higher o (a-(r : K)) 0

structure Horizon (D : Derivation ℤ K K) (o : K → ℚ) : Prop where
  order : IsOrder o
  rat : ∀ q : ℚ, q ≠ 0 → o (q : K) = 0
  exact : ∀ a : K, a ≠ 0 → Higher o (D a + (o a : K)*a) (o a)

noncomputable def expn (o : K → ℚ) (a : K) : ℚ := by
  classical
  exact if a = 0 then 0 else -o a

noncomputable def logD (D : Derivation ℤ K K) (a : K) := D a/a

omit [CharZero K] in
theorem logD_mul (D : Derivation ℤ K K) (a : K) : logD D a*a = D a := by
  unfold logD
  by_cases ha : a = 0
  · simp [ha]
  exact div_mul_cancel₀ _ ha

namespace Near

variable (h : Horizon D o)

omit [CharZero K] in
theorem rat (o : K → ℚ) (q : ℚ) : Near o (q : K) q := by
  unfold Near
  rw [sub_self]; exact .zero _ _

omit [CharZero K] in
theorem num (o : K → ℚ) (n : ℕ) [n.AtLeastTwo] :
    Near o (OfNat.ofNat n : K) (OfNat.ofNat n) := by
  simpa only [Rat.cast_ofNat] using rat o (OfNat.ofNat n)

omit [CharZero K] in
theorem zero (o : K → ℚ) : Near o (0 : K) 0 := by
  simpa only [Rat.cast_zero] using rat o 0

omit [CharZero K] in
theorem one (o : K → ℚ) : Near o (1 : K) 1 := by
  simpa only [Rat.cast_one] using rat o 1

omit [CharZero K] in
theorem small : Near o a 0 ↔ Higher o a 0 := by simp only [Near, Rat.cast_zero, sub_zero]

include h

theorem unique (ha : Near o a r) (hb : Near o a s) : r = s := by
  have ht := Higher.sub hb h.order ha
  rw [sub_sub_sub_cancel_left, ← Rat.cast_sub] at ht
  by_contra hn
  have h₀ := sub_ne_zero.mpr hn
  have h₁ := ht.resolve_left (Rat.cast_ne_zero.mpr h₀)
  rw [h.rat _ h₀] at h₁
  exact lt_irrefl _ h₁

theorem eq_zero (ha : Near o a r) (he : a = 0) : r = 0 :=
  unique h ha (he.symm ▸ zero o)

theorem unit (ha : Near o a r) (hr : r ≠ 0) : a ≠ 0 ∧ o a = 0 := by
  have hn : a ≠ 0 := fun he => hr (ha.eq_zero h he)
  refine ⟨hn, ?_⟩
  rcases (show Higher o (a-(r : K)) 0 from ha) with he | he
  · rw [sub_eq_zero.mp he, h.rat _ hr]
  have hh := h.order.add_exact (Rat.cast_ne_zero.mpr hr : (r : K) ≠ 0)
    (h.rat _ hr) (OrdGe.of_eq (a := a-r) rfl) he
  simpa only [add_sub_cancel] using hh.2

theorem ge (ha : Near o a r) : OrdGe o a 0 := by
  by_cases hr : r = 0
  · rw [hr, small] at ha; exact ha.ge
  exact .of_eq (ha.unit h hr).2

theorem add (ha : Near o a r) (hb : Near o b s) : Near o (a+b) (r+s) := by
  unfold Near
  rw [Rat.cast_add, add_sub_add_comm]
  exact Higher.add ha h.order hb

omit [CharZero K] in
theorem neg (ha : Near o a r) : Near o (-a) (-r) := by
  unfold Near
  rw [Rat.cast_neg, neg_sub_neg, ← neg_sub]
  exact Higher.neg ha h.order

theorem sub (ha : Near o a r) (hb : Near o b s) : Near o (a-b) (r-s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact ha.add h (hb.neg h)

theorem mul (ha : Near o a r) (hb : Near o b s) : Near o (a*b) (r*s) := by
  unfold Near
  rw [Rat.cast_mul, show a*b-(r:K)*s = (a-r)*b+(b-s)*r by ring]
  simpa only [zero_add] using (Higher.mul_ge ha h.order (hb.ge h)).add h.order
    (Higher.mul_ge hb h.order ((rat o r).ge h))

theorem pow (ha : Near o a r) (n : ℕ) : Near o (a^n) (r^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h ha

theorem div (ha : Near o a r) (hb : Near o b s) (hs : s ≠ 0) : Near o (a/b) (r/s) := by
  obtain ⟨hn,ho⟩ := hb.unit h hs
  have ht := ha.sub h (hb.mul h (rat o (r/s)))
  rw [mul_div_cancel₀ _ hs, sub_self, small] at ht
  apply Higher.cancel h.order hn ho
  rwa [mul_sub, mul_div_cancel₀ _ hn]

theorem exp_zero (ha : Near o a r) (hr : r ≠ 0) : expn o a = 0 := by
  obtain ⟨hn,ho⟩ := ha.unit h hr
  simp [expn,hn,ho]

omit h [CharZero K] in
theorem exp_neg (ha : Near o a 0) (hn : a ≠ 0) : expn o a < 0 := by
  rw [small] at ha
  simp [expn,hn,ha.resolve_left hn]

end Near

namespace Horizon

variable (h : Horizon D o)
include h

omit [CharZero K] in
theorem log (a : K) : Near o (logD D a) (expn o a) := by
  by_cases ha : a = 0
  · simp [logD, expn, ha, Near, Higher]
  simp only [Near, logD, expn, ite_eq_right ha, Rat.cast_neg, sub_neg_eq_add]
  rw [show D a/a + (o a : K) = (D a+(o a : K)*a)*a⁻¹ by
    rw [add_mul, mul_inv_cancel_right₀ ha, div_eq_mul_inv]]
  have ht := (h.exact a ha).mul_ge h.order (.of_eq (h.order.inv ha))
  rwa [add_neg_cancel] at ht

omit [CharZero K] in
theorem exp_mul (ha : a ≠ 0) (hb : b ≠ 0) : expn o (a*b) = expn o a + expn o b := by
  simp [expn,ha,hb,mul_ne_zero ha hb,h.order.mul _ _ ha hb,add_comm]

theorem exp_scale (ha : Near o a r) (hr : r ≠ 0) (b : K) : expn o (a*b) = expn o b := by
  by_cases hb : b = 0
  · rw [hb,mul_zero]
  rw [h.exp_mul (ha.unit h hr).1 hb, ha.exp_zero h hr, zero_add]

end Horizon
end QS.IndependentClock.AtPole
