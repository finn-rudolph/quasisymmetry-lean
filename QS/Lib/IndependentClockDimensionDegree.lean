module

public import QS.Lib.MomentFieldValuationPole
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
import QS.Lib.ActiveClockFieldDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial degree bounds stated directly in an ambient field. The
induction principle also controls differentiation when the coefficients
have polynomial velocities. Use a pole only to separate leading terms. -/

public section

namespace QS.IndependentClock

open MomentField ActiveClock IntermediateField

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

inductive Deg (R : IntermediateField F K) (x : K) : ℕ → K → Prop
  | coeff {a} : a ∈ R → Deg R x 0 a
  | var : Deg R x 1 x
  | add {n a b} : Deg R x n a → Deg R x n b → Deg R x n (a + b)
  | mul {n m a b} : Deg R x n a → Deg R x m b → Deg R x (n+m) (a*b)
  | mono {n m a} : Deg R x n a → n ≤ m → Deg R x m a

namespace Deg

variable {R : IntermediateField F K} {x a b c : K} {n m l : ℕ}

theorem zero : Deg R x n 0 := (coeff (R.zero_mem)).mono (Nat.zero_le _)

theorem const (ha : a ∈ R) : Deg R x n a := (coeff ha).mono (Nat.zero_le _)

theorem mul_coeff (ha : Deg R x n a) (hb : b ∈ R) : Deg R x n (a*b) :=
  ha.mul (.coeff hb)

theorem coeff_mul (ha : Deg R x n a) (hb : b ∈ R) : Deg R x n (b*a) := by
  rw [mul_comm]; exact ha.mul_coeff hb

theorem neg (ha : Deg R x n a) : Deg R x n (-a) := by
  simpa using ha.mul_coeff (R.neg_mem R.one_mem)

theorem sub (ha : Deg R x n a) (hb : Deg R x n b) : Deg R x n (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem pow (ha : Deg R x n a) (m : ℕ) : Deg R x (n*m) (a^m) := by
  induction m with
  | zero => rw [pow_zero]; exact .const (one_mem _)
  | succ m ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul ha

theorem X (R : IntermediateField F K) (x : K) (n : ℕ) : Deg R x n (x^n) := by
  simpa using (var (R := R) (x := x)).pow n

theorem derive (ha : Deg R x n a) {D : Derivation ℤ K K}
    (hc : ∀ z ∈ R, Deg R x m (D z)) (hx : Deg R x (1+m) (D x)) :
    Deg R x (n+m) (D a) := by
  induction ha with
  | coeff h => rw [Nat.zero_add]; exact hc _ h
  | var => exact hx
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Nat.add_assoc]
    exact (h₁.mul ih₂).add (by rw [Nat.add_left_comm]; exact h₂.mul ih₁)
  | mono _ h ih => exact ih.mono (Nat.add_le_add_right h _)

theorem bound (ha : Deg R x n a) {o : K → ℚ} (ho : IsOrder o)
    (hr : ∀ z ∈ R, z ≠ 0 → o z = 0) (hx : o x = -1) : OrdGe o a (-n : ℚ) := by
  induction ha with
  | coeff h =>
    rw [Nat.cast_zero, neg_zero]
    exact or_iff_not_imp_left.mpr fun hn => (hr _ h hn).ge
  | var => rw [Nat.cast_one]; exact .of_eq hx
  | add _ _ ih₁ ih₂ => exact ho.ge_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => rw [Nat.cast_add, neg_add]; exact ho.ge_mul ih₁ ih₂
  | mono _ h ih => exact ih.mono (neg_le_neg (Nat.cast_le.mpr h))

theorem vanish (hx : Transcendental R x) (ha : a ∈ R) (h : Deg R x n (a*x^m))
    (hn : n < m) : a = 0 := by
  obtain ⟨o, ho, hc, hox⟩ := exists_isOrder_pole hx
  have hr : ∀ z ∈ R, z ≠ 0 → o z = 0 :=
    fun z hz hn => hc ⟨z,hz⟩ (fun he => hn (congrArg Subtype.val he))
  have hxn : x ≠ 0 := by
    intro h0
    apply hx
    rw [h0]
    exact algebraic_of_mem (zero_mem _)
  by_contra h₀
  have h' := (h.bound ho hr hox).resolve_left (mul_ne_zero h₀ (pow_ne_zero _ hxn))
  rw [ho.mul _ _ h₀ (pow_ne_zero _ hxn), hr _ ha h₀, ho.pow hxn, hox] at h'
  have hnm : (n : ℚ) < m := Nat.cast_lt.mpr hn
  linarith

theorem top (hx : Transcendental R x) (ha : a ∈ R) (h : Deg R x n b)
    (he : Deg R x n (b - a*x^m)) (hn : n < m) : a = 0 := by
  have t := h.sub he
  rw [sub_sub_cancel] at t
  exact vanish hx ha t hn

theorem compare (hx : Transcendental R x) (ha : a ∈ R) (hb : b ∈ R)
    (he : Deg R x n (c - a*x^m)) (hf : Deg R x n (c - b*x^m)) (hn : n < m) :
    a = b := by
  apply sub_eq_zero.mp
  apply vanish hx (R.sub_mem ha hb) _ hn
  rw [sub_mul, show a*x^m-b*x^m = (c-b*x^m)-(c-a*x^m) by ring]
  exact hf.sub he

/-- Uniqueness of the quadratic representation. -/
theorem quad_zero (hx : Transcendental R x) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (he : a*x^2+b*x+c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have t : a = 0 := by
    have h₁ := ((var (x := x)).coeff_mul hb).add (const hc)
    exact vanish hx ha (by rw [show a*x^2 = -(b*x+c) by linear_combination he]; exact h₁.neg)
      (by decide : 1 < 2)
  have h : b*x+c = 0 := by simpa [t] using he
  have u := vanish hx hb (by rw [pow_one, eq_neg_of_add_eq_zero_left h]; exact coeff (R.neg_mem hc))
    (by decide : 0 < 1)
  exact ⟨t,u,by simpa [u] using h⟩

end Deg
end QS.IndependentClock
