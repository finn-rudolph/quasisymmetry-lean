module

public import QS.Lib.ActiveClockFieldOrder
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Linarith

/-!
# Differential subring of bounded elements with bounded iterated derivatives

This avoids assuming that an ambient order is compatible with the
derivation. In particular the coefficient field in the polar calculation
need not be a differential field.
-/

@[expose] public section

namespace QS.ActiveClock

open MomentField

variable {K : Type*} [Field K] {o : K → ℚ} {D : Derivation ℤ K K} {a b : K} {n : ℕ}

def Control (D : Derivation ℤ K K) (o : K → ℚ) (x : K) : Prop :=
  ∀ i : ℕ, OrdGe o (D^[i] x) 0

def Vanish (D : Derivation ℤ K K) (o : K → ℚ) (x : K) : Prop :=
  ∀ i : ℕ, Higher o (D^[i] x) 0

theorem iter_add (D : Derivation ℤ K K) (n : ℕ) (a b : K) :
    D^[n] (a + b) = D^[n] a + D^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply' D n b]

theorem iter_mul (D : Derivation ℤ K K) (n : ℕ) (a b : K) :
    D^[n + 1] (a * b) = D^[n] (D a * b) + D^[n] (a * D b) := by
  rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iter_add,
    mul_comm b, add_comm]

def Chain (D : Derivation ℤ K K) (o : K → ℚ) (n : ℕ) (a : K) : Prop :=
  ∀ i ≤ n, OrdGe o (D^[i] a) 0

theorem Chain.prev (h : Chain D o (n + 1) a) : Chain D o n a :=
  fun i hi => h i (by omega)

theorem Chain.step (h : Chain D o (n + 1) a) : Chain D o n (D a) :=
  fun i hi => by rw [← Function.iterate_succ_apply]; exact h _ (by omega)

theorem Chain.next (h : OrdGe o a 0) (hd : Chain D o n (D a)) : Chain D o (n + 1) a := by
  rintro (_ | i) hi
  · exact h
  rw [Function.iterate_succ_apply]
  exact hd _ (by omega)

theorem Chain.mul (ha : Chain D o n a) (ho : IsOrder o) (hb : Chain D o n b) :
    Chain D o n (a * b) := by
  induction n generalizing a b with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa only [zero_add] using! ho.ge_mul (ha 0 hi) (hb 0 hi)
  | succ n ih =>
    rintro (_ | i) hi
    · simpa only [zero_add] using! ho.ge_mul (ha 0 hi) (hb 0 hi)
    rw [iter_mul]
    exact ho.ge_add (ih ha.step hb.prev i (by omega)) (ih ha.prev hb.step i (by omega))

namespace Control

theorem bound (h : Control D o a) : OrdGe o a 0 := h 0

theorem step (h : Control D o a) : Control D o (D a) :=
  fun i => by rw [← Function.iterate_succ_apply]; exact h _

theorem chain (h : Control D o a) (n : ℕ) : Chain D o n a := fun i _ => h i

theorem zero (D : Derivation ℤ K K) (o : K → ℚ) : Control D o 0 := by
  intro n
  rw [Function.iterate_fixed (map_zero D)]
  exact OrdGe.zero _

theorem of_const (ha : OrdGe o a 0) (hd : D a = 0) : Control D o a := by
  rintro (_ | i)
  · exact ha
  rw [Function.iterate_succ_apply, hd]
  exact zero D o i

theorem add (h : Control D o a) (ho : IsOrder o) (h' : Control D o b) :
    Control D o (a + b) := by
  intro i
  rw [iter_add]
  exact ho.ge_add (h i) (h' i)

theorem mul (h : Control D o a) (ho : IsOrder o) (h' : Control D o b) :
    Control D o (a * b) := fun i => (h.chain i).mul ho (h'.chain i) i le_rfl

theorem neg (h : Control D o a) (ho : IsOrder o) : Control D o (-a) := by
  have hm : Control D o (-1) :=
    of_const (OrdGe.of_eq ho.neg_one) (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
  simpa only [neg_one_mul] using! hm.mul ho h

theorem inv (h : Control D o a) (ho : IsOrder o) (hi : OrdGe o a⁻¹ 0) :
    Control D o a⁻¹ := by
  have hh (n : ℕ) : Chain D o n a⁻¹ := by
    induction n with
    | zero =>
      intro i hi'
      obtain rfl : i = 0 := by omega
      exact hi
    | succ n ih =>
      apply Chain.next hi
      rw [Derivation.leibniz_inv, neg_smul, smul_eq_mul, sq]
      intro i hi'
      have hn := (Control.neg (Control.of_const (D := D) (OrdGe.of_eq ho.one)
        (Derivation.map_one_eq_zero _)) ho).chain n
      simpa only [neg_one_mul] using! hn.mul ho ((ih.mul ho ih).mul ho (h.step.chain n)) i hi'
  exact fun i => hh i i le_rfl

end Control

noncomputable def controlled (ho : IsOrder o) (D : Derivation ℤ K K) : Subring K where
  carrier := {a | Control D o a}
  one_mem' := Control.of_const (OrdGe.of_eq ho.one) (Derivation.map_one_eq_zero _)
  zero_mem' := Control.zero _ _
  add_mem' ha hb := Control.add ha ho hb
  mul_mem' ha hb := Control.mul ha ho hb
  neg_mem' ha := Control.neg ha ho

namespace Vanish

theorem higher (h : Vanish D o a) : Higher o a 0 := h 0

theorem control (h : Vanish D o a) : Control D o a := fun i => (h i).ge

theorem step (h : Vanish D o a) : Vanish D o (D a) :=
  fun i => by rw [← Function.iterate_succ_apply]; exact h _

theorem add (h : Vanish D o a) (ho : IsOrder o) (h' : Vanish D o b) : Vanish D o (a + b) := by
  intro i
  rw [iter_add]
  exact (h i).add ho (h' i)

theorem mul (h : Vanish D o a) (ho : IsOrder o) (h' : Control D o b) : Vanish D o (a * b) := by
  intro n
  induction n generalizing a b with
  | zero => simpa only [zero_add] using! h.higher.mul_ge ho h'.bound
  | succ n ih =>
    rw [iter_mul]
    exact (ih h.step h').add ho (ih h h'.step)

end Vanish

end QS.ActiveClock
