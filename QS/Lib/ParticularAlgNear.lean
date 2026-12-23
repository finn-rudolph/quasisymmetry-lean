module

public import QS.Lib.ParticularAlgConic
import Mathlib.Tactic.Ring

/-! Residue comparisons over generic curvature. Keep representatives
in the ambient field so no choice of an algebraic closure of the
residue field is required. -/

@[expose] public section

namespace QS.ParticularAlg

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation Germ Γ}
  {k x y a b : Germ} {V : ValuationSubring Germ}

structure Near (v : Valuation Germ Γ) (x a : Germ) : Prop where
  le : v x ≤ 1
  diff : v (x-a) < 1

namespace Near

theorem bound (h : Near v x a) : v a ≤ 1 := by
  simpa only [sub_sub_cancel] using v.map_sub_le h.le h.diff.le

theorem symm (h : Near v x a) : Near v a x := by
  refine ⟨h.bound, ?_⟩
  rw [← neg_sub, v.map_neg]
  exact h.diff

theorem refl (hx : v x ≤ 1) : Near v x x := ⟨hx, by simp⟩

theorem zero (hx : v x < 1) : Near v x 0 := ⟨hx.le, by simpa using hx⟩

theorem trans (h : Near v x y) (g : Near v y a) : Near v x a := by
  refine ⟨h.le, ?_⟩
  simpa only [sub_add_sub_cancel] using v.map_add_lt h.diff g.diff

theorem add (h : Near v x a) (g : Near v y b) : Near v (x+y) (a+b) := by
  refine ⟨v.map_add_le h.le g.le, ?_⟩
  rw [show x+y-(a+b) = (x-a)+(y-b) by ring]
  exact v.map_add_lt h.diff g.diff

theorem neg (h : Near v x a) : Near v (-x) (-a) := by
  refine ⟨by rw [v.map_neg]; exact h.le, ?_⟩
  rw [show -x - -a = -(x-a) by ring, v.map_neg]
  exact h.diff

theorem sub (h : Near v x a) (g : Near v y b) : Near v (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Near v x a) (g : Near v y b) : Near v (x*y) (a*b) := by
  refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_right zero_le g.le).trans h.le, ?_⟩
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  apply v.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le g.le).trans_lt h.diff
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h.bound).trans_lt g.diff

theorem pow (h : Near v x a) (i : ℕ) : Near v (x^i) (a^i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero]; exact refl (by simp)
  | succ i hi => rw [pow_succ, pow_succ]; exact hi.mul h

theorem num (n : ℕ) [n.AtLeastTwo] (v : Valuation Germ Γ) :
    Near v (OfNat.ofNat n) (OfNat.ofNat n) := by
  apply refl
  change v (n : Germ) ≤ 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (by simp)

end Near

namespace Pole

variable (h : Pole k x V)

include h

theorem x_ne : x ≠ 0 := by
  have := h.large
  rintro rfl
  simp at this

theorem inverse : Near V.valuation x⁻¹ 0 := by
  apply Near.zero
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h.large

theorem base (ha : a ∈ alg k) : Near V.valuation a a := by
  apply Near.refl
  by_cases h₀ : a = 0
  · simp [h₀]
  · exact (h.base_unit a ha h₀).le

theorem const (c : ℂ) :
    Near V.valuation (algebraMap ℂ Germ c) (algebraMap ℂ Germ c) :=
  h.base (const_mem k c)

theorem eq (ha : a ∈ alg k) (hb : b ∈ alg k) (hh : Near V.valuation a b) : a = b := by
  by_contra hn
  exact (ne_of_lt hh.diff) (h.base_unit _ (sub_mem ha hb) (sub_ne_zero.mpr hn))

end Pole

end

end QS.ParticularAlg
