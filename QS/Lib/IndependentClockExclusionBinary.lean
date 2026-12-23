module

public import QS.Lib.IndependentClockExclusionFastSystem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! A binary form of degree d evolves by d ell times itself plus
2 F times its partial derivative in p. This gives a degree descent
instead of a second large minor and a polynomial gcd computation. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

def Partial (w : Window) (d : ℕ) (y z : Ser) :=
  w.Symbol d y ((d:Ser)*ell w.u.p w.u.h*y+2*F w.u.p w.u.h*z)

def binary (d : ℕ) (q : ℕ → ℂ) (p h : Ser) :=
  ∑ i ∈ Finset.range (d+1), c (q i)*p^i*h^(d-i)

def down (q : ℕ → ℂ) (i : ℕ) := q (i+1)*(i+1:ℕ)

variable {w : Window} {m n : ℕ} {f g y z : Ser}

namespace Partial

theorem zero (w : Window) (n : ℕ) : w.Partial n 0 0 := by
  refine ⟨(Small.zero _ _).weak,?_⟩
  simp only [map_zero,mul_zero,add_zero,sub_zero]
  exact Small.zero _ _

theorem add (h : w.Partial n f g) (k : w.Partial n y z) :
    w.Partial n (f+y) (g+z) := by
  unfold Partial at *
  convert h.add k using 1
  ring

theorem mul (h : w.Partial n f g) (k : w.Partial m y z) :
    w.Partial (n+m) (f*y) (g*y+f*z) := by
  unfold Partial at *
  convert h.mul k using 1
  push_cast
  ring

theorem scalar (h : w.Partial n f g) (z : ℂ) : w.Partial n (c z*f) (c z*g) := by
  unfold Partial at *
  refine ⟨h.bound.scalar (C_mem _ _),?_⟩
  rw [derivative_mul,show derivative ℂ (c z) = 0 from derivative_C z]
  convert h.error.scalar (show c z ∈ w.u.d.pairClockField w.u.s from C_mem _ _) using 1
  ring

theorem sum (s : Finset ℕ) (u v : ℕ → Ser) (h : ∀ i ∈ s, w.Partial n (u i) (v i)) :
    w.Partial n (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero w n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

end Partial

theorem const_one (w : Window) : w.Partial 0 1 0 := by
  refine ⟨by simpa using (Grows.of_clock (w := w) (one_mem _)),?_⟩
  simp only [derivative_one,Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
  exact Small.zero _ _

theorem Good.hpowers (h : w.Good) (m : ℕ) : w.Partial m (w.u.h^m) 0 := by
  induction m with
  | zero => rw [pow_zero]; exact const_one w
  | succ m ih =>
    have he : w.Partial 1 w.u.h 0 := by
      unfold Partial
      convert h.hSymbol using 1
      unfold ell F H
      push_cast
      ring
    simpa only [pow_succ,zero_mul,mul_zero,add_zero] using ih.mul he

theorem Good.ppowers (h : w.Good) (n : ℕ) :
    w.Partial n (w.u.p^n) ((n:Ser)*w.u.p^(n-1)) := by
  cases n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact const_one w
  | succ n =>
    unfold Partial
    convert h.pSymbol.power n using 1
    rw [Nat.succ_sub_one]
    unfold ell F P
    push_cast
    ring

theorem Good.binary (h : w.Good) (n : ℕ) (q : ℕ → ℂ) :
    w.Partial (n+1) (Window.binary (n+1) q w.u.p w.u.h)
      (Window.binary n (down q) w.u.p w.u.h) := by
  let v (i : ℕ) := c (q i)*((i:Ser)*w.u.p^(i-1))*w.u.h^(n+1-i)
  have he : (∑ i ∈ Finset.range (n+1+1), v i) = Window.binary n (down q) w.u.p w.u.h := by
    rw [Finset.sum_range_succ',show v 0 = 0 by simp [v],add_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v,down,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,map_mul,map_natCast]
    ring
  rw [← he]
  apply Partial.sum
  intro i hi
  have e : i+(n+1-i) = n+1 := by simp at hi; omega
  have ht := ((h.ppowers i).scalar (q i)).mul (h.hpowers (n+1-i))
  rw [e,mul_zero,add_zero] at ht
  exact ht

end
end QS.ClockExclusion.Window
