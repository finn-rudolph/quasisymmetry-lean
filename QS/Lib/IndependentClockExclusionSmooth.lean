module

public import QS.Lib.IndependentClockExclusionJetStep
import Mathlib.Tactic.Ring

/-! Finite smoothness at an ordinary pole means boundedness of the
actual derivatives through a prescribed order. For products the new
uncontrolled derivative occurs only in the two outside terms. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField TaylorField LaurentSeries

noncomputable section

abbrev diff (x : Ser) := derivative ℂ x
def nth (n : ℕ) (x : Ser) := diff^[n] x

theorem nth_zero (x : Ser) : nth 0 x = x := rfl
theorem nth_succ (n : ℕ) (x : Ser) : nth (n+1) x = nth n (diff x) := Function.iterate_succ_apply _ _ _
theorem nth_next (n : ℕ) (x : Ser) : nth (n+1) x = diff (nth n x) :=
  Function.iterate_succ_apply' _ _ _

theorem nth_add (x y : Ser) (n : ℕ) : nth n (x+y) = nth n x+nth n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nth_next,ih,nth_next,nth_next]; exact map_add _ _ _

theorem nth_neg (x : Ser) (n : ℕ) : nth n (-x) = -nth n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nth_next,ih,nth_next]; exact map_neg _ _

theorem nth_zero' (n : ℕ) : nth n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nth_next,ih]; exact map_zero _

namespace Site

variable {u : Site} {x y : Ser} {m n : ℕ}

def Smooth (u : Site) (n : ℕ) (x : Ser) := ∀ j ≤ n, OrdGe u.o (nth j x) 0

theorem nth_mem (h : x ∈ u.E) (n : ℕ) : nth n x ∈ u.E := by
  induction n with
  | zero => exact h
  | succ n ih => rw [nth_next]; exact u.regular _ ih

theorem clock_smooth (h : x ∈ u.d.pairClockField u.s) (n : ℕ) : u.Smooth n x := by
  intro j hj
  clear hj
  apply u.bounded
  apply u.overClock
  induction j with
  | zero => exact h
  | succ j ih => rw [nth_next]; exact (clock_deriv u.d u.s).mem _ ih

theorem mul0 (hx : OrdGe u.o x 0) (hy : OrdGe u.o y 0) : OrdGe u.o (x*y) 0 :=
  (u.ho.ge_mul hx hy).mono (by norm_num)

namespace Smooth

theorem base (hx : OrdGe u.o x 0) : u.Smooth 0 x := by
  intro j hj
  rw [show j = 0 by omega]
  exact hx

theorem bound (h : u.Smooth n x) : OrdGe u.o x 0 := h 0 (by omega)
theorem mono (h : u.Smooth n x) (hm : m ≤ n) : u.Smooth m x := fun i hi => h i (hi.trans hm)
theorem prev (h : u.Smooth (n+1) x) : u.Smooth n x := h.mono (by omega)
theorem deriv (h : u.Smooth (n+1) x) : u.Smooth n (diff x) := by
  intro j hj
  rw [← nth_succ]
  exact h _ (by omega)

theorem step (h : u.Smooth n x) (he : OrdGe u.o (nth (n+1) x) 0) :
    u.Smooth (n+1) x := by
  intro j hj
  rcases eq_or_lt_of_le hj with rfl|hl
  · exact he
  exact h _ (by omega)

theorem succ (h : u.Smooth n (diff x)) (hx : OrdGe u.o x 0) : u.Smooth (n+1) x := by
  rintro (_|j) hj
  · exact hx
  rw [nth_succ]
  exact h _ (by omega)

theorem add (hx : u.Smooth n x) (hy : u.Smooth n y) : u.Smooth n (x+y) := by
  intro j hj
  rw [nth_add]
  exact u.ho.ge_add (hx j hj) (hy j hj)

theorem neg (h : u.Smooth n x) : u.Smooth n (-x) := by
  intro j hj
  rw [nth_neg]
  exact u.ho.ge_neg (h j hj)

theorem mul (hx : u.Smooth n x) (hy : u.Smooth n y) : u.Smooth n (x*y) := by
  induction n generalizing x y with
  | zero => exact base (mul0 hx.bound hy.bound)
  | succ n ih =>
    apply succ _ (mul0 hx.bound hy.bound)
    rw [show diff (x*y) = diff x*y + x*diff y from derivative_mul _ _]
    exact (ih hx.deriv hy.prev).add (ih hx.prev hy.deriv)

theorem product_error (hx : u.Smooth n x) (hy : u.Smooth n y) :
    OrdGe u.o (nth (n+1) (x*y)-nth (n+1) x*y-x*nth (n+1) y) 0 := by
  induction n generalizing x y with
  | zero =>
    rw [nth_succ,nth_succ,nth_succ,nth_zero,nth_zero,nth_zero,
      show diff (x*y) = diff x*y + x*diff y from derivative_mul _ _]
    left
    ring
  | succ n ih =>
    rw [nth_succ (n+1),show diff (x*y) = diff x*y + x*diff y from derivative_mul _ _,nth_add,
      nth_succ (n+1),nth_succ (n+1)]
    have ha := u.ho.ge_add (ih hx.deriv hy.prev) (ih hx.prev hy.deriv)
    have hb := u.ho.ge_add (mul0 hx.deriv.bound (hy _ le_rfl)) (mul0 (hx _ le_rfl) hy.deriv.bound)
    convert u.ho.ge_add ha hb using 1
    ring

end Smooth
end Site
end
end QS.ClockExclusion
