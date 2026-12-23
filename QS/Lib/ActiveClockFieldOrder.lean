module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.CertSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict bounds and comparison of homogeneous parts at a rational-valued order. -/

@[expose] public section

namespace QS.ActiveClock

open MomentField Cert

variable {K : Type*} [Field K] {o : K → ℚ} {a b c x y : K} {r s t : ℚ}

/-- Order strictly greater than the specified threshold, including zero. -/
def Higher (o : K → ℚ) (x : K) (r : ℚ) : Prop := x = 0 ∨ r < o x

namespace Higher

theorem zero (o : K → ℚ) (r : ℚ) : Higher o 0 r := Or.inl rfl

theorem ge (h : Higher o a r) : OrdGe o a r := h.imp_right LT.lt.le

theorem of_ge (h : OrdGe o a s) (hs : r < s) : Higher o a r :=
  h.imp_right (lt_of_lt_of_le hs)

theorem mono (h : Higher o a s) (hs : r ≤ s) : Higher o a r :=
  h.imp_right (lt_of_le_of_lt hs)

theorem add (ha : Higher o a r) (ho : IsOrder o) (hb : Higher o b r) :
    Higher o (a + b) r := by
  by_cases h : a + b = 0
  · exact Or.inl h
  by_cases ha' : a = 0
  · rwa [ha', zero_add]
  by_cases hb' : b = 0
  · rwa [hb', add_zero]
  exact Or.inr ((lt_min (ha.resolve_left ha') (hb.resolve_left hb')).trans_le (ho.add _ _ ha' hb' h))

theorem neg (ha : Higher o a r) (ho : IsOrder o) : Higher o (-a) r := by
  by_cases hz : a = 0
  · rw [hz, neg_zero]; exact zero _ _
  exact Or.inr (by rw [ho.neg hz]; exact ha.resolve_left hz)

theorem sub (ha : Higher o a r) (ho : IsOrder o) (hb : Higher o b r) :
    Higher o (a - b) r := by rw [sub_eq_add_neg]; exact ha.add ho (hb.neg ho)

theorem mul_ge (ha : Higher o a r) (ho : IsOrder o) (hb : OrdGe o b s) :
    Higher o (a * b) (r + s) := by
  by_cases ha' : a = 0
  · exact Or.inl (by rw [ha', zero_mul])
  by_cases hb' : b = 0
  · exact Or.inl (by rw [hb', mul_zero])
  exact Or.inr (by
    rw [ho.mul _ _ ha' hb']
    exact add_lt_add_of_lt_of_le
      (ha.resolve_left ha') (hb.resolve_left hb'))

theorem cancel (ho : IsOrder o) (ha : a ≠ 0) (he : o a = 0) (h : Higher o (a * b) r) :
    Higher o b r := by
  by_cases hz : b = 0
  · exact Or.inl hz
  have h' := h.resolve_left (mul_ne_zero ha hz)
  rw [ho.mul _ _ ha hz, he, zero_add] at h'
  exact Or.inr h'

theorem pow (ha : Higher o a r) (ho : IsOrder o) {n : ℕ} (hn : 0 < n) :
    Higher o (a ^ n) (n * r) := by
  by_cases hz : a = 0
  · exact Or.inl (by rw [hz, zero_pow hn.ne'])
  exact Or.inr (by
    rw [ho.pow hz]
    exact mul_lt_mul_of_pos_left (ha.resolve_left hz)
      (by exact_mod_cast hn))

theorem root (ho : IsOrder o) {n : ℕ} (hn : 0 < n) (h : Higher o (a ^ n) (n * r)) :
    Higher o a r := by
  by_cases hz : a = 0
  · exact Or.inl hz
  have h' := h.resolve_left (pow_ne_zero _ hz)
  rw [ho.pow hz] at h'
  exact Or.inr (lt_of_mul_lt_mul_left h' (by positivity))

end Higher

/-- The second expression agrees with the first at the given order. -/
structure Initial (o : K → ℚ) (x y : K) (r : ℚ) : Prop where
  bound : OrdGe o x r
  err : Higher o (x - y) r

namespace Initial

theorem refl (h : OrdGe o a r) : Initial o a a r :=
  ⟨h, by rw [sub_self]; exact Higher.zero _ _⟩

theorem zero (h : Higher o a r) : Initial o a 0 r :=
  ⟨h.ge, by rwa [sub_zero]⟩

theorem right (h : Initial o a b r) (ho : IsOrder o) : OrdGe o b r := by
  simpa only [sub_sub_cancel] using ho.ge_sub h.bound h.err.ge

theorem add (h : Initial o a b r) (ho : IsOrder o) (h' : Initial o x y r) :
    Initial o (a + x) (b + y) r := by
  refine ⟨ho.ge_add h.bound h'.bound, ?_⟩
  rw [show a + x - (b + y) = (a - b) + (x - y) by ring]
  exact h.err.add ho h'.err

theorem mul (h : Initial o a b r) (ho : IsOrder o) (h' : Initial o x y s) :
    Initial o (a * x) (b * y) (r + s) := by
  refine ⟨ho.ge_mul h.bound h'.bound, ?_⟩
  rw [show a * x - b * y = (a - b) * x + (x - y) * b by ring]
  apply (h.err.mul_ge ho h'.bound).add ho
  rw [add_comm r s]
  exact h'.err.mul_ge ho (h.right ho)

theorem pow (h : Initial o a b r) (ho : IsOrder o) (n : ℕ) :
    Initial o (a ^ n) (b ^ n) (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact refl (OrdGe.of_eq ho.one)
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ho h

theorem finish (h : Initial o a b r) (ho : IsOrder o) (ha : a = 0) : Higher o b r := by
  simpa only [ha, zero_sub, neg_neg] using h.err.neg ho

end Initial

end QS.ActiveClock
