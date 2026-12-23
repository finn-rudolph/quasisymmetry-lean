module

public import QS.Lib.ActiveClockFieldDeriv
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring

/-! Differentiation with an affine dependence on a single free rate.
Pass from generators to the field, then to its relative algebraic closure
by differentiating a minimal polynomial. -/

@[expose] public section

namespace QS.IndependentClock

open IntermediateField ActiveClock Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {A E : IntermediateField F K} {p u v : K}

def AffineOver (E : IntermediateField F K) (p y : K) : Prop :=
  ∃ a ∈ E, ∃ b ∈ E, y = a * p + b

namespace AffineOver

theorem const (hu : u ∈ E) : AffineOver E p u :=
  ⟨0, E.zero_mem, u, hu, by ring⟩

theorem self (E : IntermediateField F K) (p : K) : AffineOver E p p :=
  ⟨1, E.one_mem, 0, E.zero_mem, by ring⟩

theorem add (hu : AffineOver E p u) (hv : AffineOver E p v) : AffineOver E p (u + v) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  obtain ⟨c, hc, d, hd, rfl⟩ := hv
  exact ⟨_, E.add_mem ha hc, _, E.add_mem hb hd, by ring⟩

theorem mul (hu : AffineOver E p u) (hv : v ∈ E) : AffineOver E p (u * v) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  exact ⟨_, E.mul_mem ha hv, _, E.mul_mem hb hv, by ring⟩

theorem mul_left (hu : AffineOver E p u) (hv : v ∈ E) : AffineOver E p (v * u) :=
  mul_comm u v ▸ hu.mul hv

theorem neg (hu : AffineOver E p u) : AffineOver E p (-u) := by
  simpa using hu.mul (E.neg_mem E.one_mem)

theorem sub (hu : AffineOver E p u) (hv : AffineOver E p v) : AffineOver E p (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

variable {D : K → K} (hD : IsDerivative D)
include hD

theorem adjoin_deriv {S : Set K} (hle : adjoin F S ≤ E)
    (hc : ∀ c : F, D (algebraMap F K c) = 0)
    (hs : ∀ y ∈ S, AffineOver E p (D y)) :
    ∀ y ∈ adjoin F S, AffineOver E p (D y) := by
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem => exact hs _ ‹_›
  | algebraMap => rw [hc]; exact const E.zero_mem
  | add a b _ _ ha hb => rw [hD.add]; exact ha.add hb
  | inv a ha h =>
    rw [hD.inv]
    exact h.neg.mul (pow_mem (E.inv_mem (hle ha)) _)
  | mul a b ha hb ha' hb' =>
    rw [hD.mul]
    exact (ha'.mul (hle hb)).add (hb'.mul_left (hle ha))

theorem aeval_deriv (hd : ∀ y ∈ A, AffineOver E p (D y)) (hu : u ∈ E)
    (q : A[X]) : AffineOver E p (D (aeval u q) - aeval u (derivative q) * D u) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, zero_mul, sub_zero]
    exact hd a a.property
  | add q r hq hr =>
    rw [map_add, hD.add, derivative_add, map_add, add_mul, add_sub_add_comm]
    exact hq.add hr
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add, map_mul,
      map_mul _ (derivative _), aeval_X, hD.mul, add_mul, add_sub_add_right_eq_sub,
      mul_right_comm _ u, ← sub_mul]
    exact ih.mul hu

theorem algebraic_deriv [CharZero F] (hle : A ≤ E)
    (hd : ∀ y ∈ A, AffineOver E p (D y)) (hu : u ∈ E) (halg : IsAlgebraic A u) :
    AffineOver E p (D u) := by
  have hn := (minpoly.irreducible halg.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval A u)
  have hm := aeval_deriv hD hd hu (minpoly A u)
  rw [minpoly.aeval, hD.zero, zero_sub] at hm
  have ht := hm.neg.mul_left (E.inv_mem (ActiveClock.aeval_mem hle hu (derivative (minpoly A u))))
  rwa [neg_neg, inv_mul_cancel_left₀ hn] at ht

end AffineOver

end QS.IndependentClock
