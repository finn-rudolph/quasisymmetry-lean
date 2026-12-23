module

public import QS.Lib.IndependentClockDimensionProbe
import Mathlib.Tactic.Ring

/-! Leading coefficients at a second place. For a coefficient to be
usable, all its derivatives of positive order must go to zero. No
hypothesis is imposed on the derivative of an arbitrary bounded element. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open ActiveClock MomentField AtPole

variable {L R : Type*} [Field L] [CharZero L] [CommRing R]
  {o : L → ℚ} {π : R →+* L} {D : Derivation ℤ R R} {x y : R} {r s : ℚ}

structure Boundary (π : R →+* L) (o : L → ℚ) : Prop where
  order : IsOrder o
  rat : ∀ n : ℚ, n ≠ 0 → o (n:L) = 0
  localizes : ∀ z, π z ≠ 0 → IsUnit z

def Jet (π : R →+* L) (D : Derivation ℤ R R) (o : L → ℚ) : ℕ → R → ℚ → Prop
  | 0, x, r => Near o (π x) r
  | n+1, x, r => Near o (π x) r ∧ Jet π D o n (D x) 0

def Test (π : R →+* L) (D : Derivation ℤ R R) (o : L → ℚ) (x : R) (r : ℚ) :=
  ∀ n : ℕ, Jet π D o n x r

namespace Boundary

variable (h : Boundary π o) {n : ℕ}

omit [CharZero L] in
theorem base (hx : Jet π D o n x r) : Near o (π x) r := by
  cases n with
  | zero => exact hx
  | succ => exact hx.1

omit [CharZero L] in
theorem prev (hx : Jet π D o (n+1) x r) : Jet π D o n x r := by
  induction n generalizing x r with
  | zero => exact hx.1
  | succ n ih => exact ⟨hx.1,ih hx.2⟩

include h

theorem exact (hx : Near o (π x) r) (hr : r ≠ 0) : π x ≠ 0 ∧ o (π x) = 0 := by
  have hh := h.rat r hr
  have hn : (r:L) ≠ 0 := Rat.cast_ne_zero.mpr hr
  rcases (show Higher o (π x-(r:L)) 0 from hx) with he|he
  · rw [sub_eq_zero.mp he]
    exact ⟨hn,hh⟩
  simpa only [add_sub_cancel] using
    h.order.add_exact hn hh (OrdGe.of_eq (a := π x-r) rfl) he

theorem ge (hx : Near o (π x) r) : OrdGe o (π x) 0 := by
  by_cases hr : r = 0
  · rw [hr,Near.small] at hx; exact hx.ge
  exact .of_eq (h.exact hx hr).2

theorem add (hx : Jet π D o n x r) (hy : Jet π D o n y s) : Jet π D o n (x+y) (r+s) := by
  have hh : Near o (π (x+y)) (r+s) := by
    unfold Near
    rw [map_add,Rat.cast_add,add_sub_add_comm]
    exact Higher.add (base hx) h.order (base hy)
  induction n generalizing x y r s with
  | zero => exact hh
  | succ n ih =>
    refine ⟨hh,?_⟩
    rw [map_add]
    have hx' := hx.2
    have hy' := hy.2
    simpa only [zero_add] using ih hx' hy' (by
      unfold Near
      rw [map_add,Rat.cast_add,add_sub_add_comm]
      exact Higher.add (base hx') h.order (base hy'))

omit [CharZero L] in
theorem neg (hx : Jet π D o n x r) : Jet π D o n (-x) (-r) := by
  have aux {a : R} {c : ℚ} (ha : Near o (π a) c) : Near o (π (-a)) (-c) := by
    unfold Near
    rw [map_neg,Rat.cast_neg,neg_sub_neg,← neg_sub]
    exact Higher.neg ha h.order
  induction n generalizing x r with
  | zero => exact aux hx
  | succ n ih =>
    refine ⟨aux hx.1,?_⟩
    rw [map_neg]
    simpa only [neg_zero] using ih hx.2

theorem mul (hx : Jet π D o n x r) (hy : Jet π D o n y s) : Jet π D o n (x*y) (r*s) := by
  have aux {a b : R} {u v : ℚ} (ha : Near o (π a) u) (hb : Near o (π b) v) :
      Near o (π (a*b)) (u*v) := by
    have hu : OrdGe o (u:L) 0 := by
      by_cases hn : u = 0
      · rw [hn,Rat.cast_zero]; exact .zero _
      exact .of_eq (h.rat u hn)
    unfold Near
    rw [map_mul,Rat.cast_mul,show π a*π b-(u:L)*v = (π a-u)*π b+(π b-v)*u by ring]
    simpa only [zero_add] using (Higher.mul_ge ha h.order (h.ge hb)).add h.order
      (Higher.mul_ge hb h.order hu)
  induction n generalizing x y r s with
  | zero => exact aux hx hy
  | succ n ih =>
    refine ⟨aux hx.1 hy.1,?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simpa only [mul_zero,add_zero] using h.add (ih (prev hx) hy.2) (ih (prev hy) hx.2)

theorem divide (hx : Jet π D o n x r) (hr : r ≠ 0) (hy : Jet π D o n (x*y) 0) :
    Jet π D o n y 0 := by
  have aux {a b : R} (ha : Near o (π a) r) (hb : Near o (π (a*b)) 0) :
      Near o (π b) 0 := by
    obtain ⟨hu,hv⟩ := h.exact ha hr
    rw [Near.small,map_mul] at hb
    exact Near.small.mpr (Higher.cancel h.order hu hv hb)
  induction n generalizing y with
  | zero => exact aux hx hy
  | succ n ih =>
    have h₀ := ih (prev hx) (prev hy)
    refine ⟨base h₀,ih (prev hx) ?_⟩
    have hp := h.add hy.2 (h.neg (h.mul h₀ hx.2))
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_neg_cancel_right,
      mul_zero,neg_zero,zero_add] at hp
    exact hp

omit [CharZero L] h in
theorem fixed (hx : Near o (π x) r) (hd : D x = 0) : Test π D o x r := by
  intro n
  have hn : ∀ i, Jet π D o i 0 0 := by
    intro i
    induction i with
    | zero => rw [Jet,map_zero]; exact Near.zero o
    | succ n ih => rw [Jet,map_zero,map_zero]; exact ⟨.zero _,ih⟩
  cases n with
  | zero => exact hx
  | succ n => rw [Jet,hd]; exact ⟨hx,hn n⟩

theorem probe (D : Derivation ℤ R R) : Probe D (Test π D o) := by
  refine ⟨?_,fixed (by rw [map_zero]; exact Near.zero o) (map_zero D),
    fun hx hy n => h.add (hx n) (hy n),fun hx n => h.neg (hx n),
    fun hx hy n => h.mul (hx n) (hy n),fun hx n => (hx (n+1)).2,?_,?_⟩
  · intro n hn
    exact fixed (by rw [map_ofNat]; exact Near.num _ n) (by exact D.map_natCast n)
  · intro x r hx hr
    exact h.localizes _ (h.exact (base (hx 0)) hr).1
  intro x r hx hr
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (h.localizes _ (h.exact (base (hx 0)) hr).1)
  have he : x*(u*D x) = D x := by rw [← mul_assoc,hu,one_mul]
  refine ⟨u*D x,(mul_comm _ _).trans he,fun n => h.divide (hx n) hr ?_⟩
  rw [he]; exact (hx (n+1)).2

end Boundary
end QS.IndependentClock.Direction
