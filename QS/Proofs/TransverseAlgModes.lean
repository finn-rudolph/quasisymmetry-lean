module

public import QS.Proofs.TransverseInvConic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Separation of powers for the leading tilt equations. No expansion in fractional powers or
choice of a square root is needed. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {E : F → F} {i j : ℕ} {a b : F}

/-- Twice the Euler exponent. -/
def Mode (E : F → F) (i : ℕ) (a : F) : Prop := 2 * E a = i * a

theorem Mode.mul (d : IsRealDeriv E) (u : Mode E i a) (v : Mode E j b) :
    Mode E (i+j) (a*b) := by
  unfold Mode at *
  rw [d.mul,Nat.cast_add]
  linear_combination b*u + a*v

theorem Mode.add (d : IsRealDeriv E) (u : Mode E i a) (v : Mode E i b) :
    Mode E i (a+b) := by
  unfold Mode at *
  rw [d.add]
  linear_combination u + v

theorem Mode.sub (d : IsRealDeriv E) (u : Mode E i a) (v : Mode E i b) :
    Mode E i (a-b) := by
  unfold Mode at *
  rw [d.sub]
  linear_combination u - v

theorem Mode.sq (d : IsRealDeriv E) (u : Mode E i a) :
    Mode E (i+i) (a^2) := by simpa [pow_two] using u.mul d u

theorem Mode.scale (d : IsRealDeriv E) (u : Mode E i a) (q : ℚ) :
    Mode E i ((q:F)*a) := by
  have e : E (q:F) = 0 := by simpa using d.const (q:ℝ)
  unfold Mode at *
  rw [d.mul,e]
  linear_combination (q:F)*u

inductive Sum (E : F → F) : List ℕ → F → Prop where
  | nil : Sum E [] 0
  | cons {i : ℕ} {s : List ℕ} {a b : F} :
    Mode E i a → Sum E s b → Sum E (i::s) (a+b)

variable {s : List ℕ}

theorem Sum.shift (d : IsRealDeriv E) (u : Sum E s a) (j : ℕ) :
    Sum E s (2*E a - j*a) := by
  induction u with
  | nil => simpa [d.zero] using (Sum.nil (E := E))
  | @cons i s a b ha _ ih =>
    rw [d.add,mul_add,mul_add,add_sub_add_comm]
    refine Sum.cons ?_ ih
    rw [show 2 * E a = i*a from ha]
    unfold Mode at *
    rw [d.sub,d.mul,d.mul,d.natCast,d.natCast]
    linear_combination ((i:F)-j)*ha

theorem separate (d : IsRealDeriv E) (u : Mode E i a) (v : Sum E s b)
    (miss : i ∉ s) (h : a + b = 0) : a = 0 := by
  induction s generalizing a b with
  | nil => cases v; simpa using h
  | cons j s ih =>
    cases v with | @cons _ _ b c hb hc =>
      simp only [List.mem_cons,not_or] at miss
      have he : (i:F)-j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne miss.1)
      refine (mul_eq_zero.mp (show ((i:F)-j)*a = 0 from ?_)).resolve_left he
      apply ih (a := ((i:F)-j)*a) (b := 2*E c-j*c)
      · unfold Mode at *
        rw [d.mul,d.sub,d.natCast,d.natCast]
        linear_combination ((i:F)-j)*u
      · exact hc.shift d j
      · exact miss.2
      · have t := congrArg E h
        rw [d.add,d.add,d.zero] at t
        unfold Mode at *
        linear_combination 2*t - u - hb - (j:F)*h

end Tilt

end

end QS.RankTransverse.V
