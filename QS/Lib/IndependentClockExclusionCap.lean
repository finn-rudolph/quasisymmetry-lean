module

public import QS.Lib.IndependentClockExclusionCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite jet calculus at high spin. Use the better of the two *targets*, allowing the worse
bound at each derivative. At step L the two allowed growths are A + i s and B + i m - L.
Either all factors can use their first growth, or at least one factor gains L relative to the
original m-growth. This replaces expansion by positive jet order. -/

@[expose] public section

namespace QS.ClockExclusion

open LaurentSeries MomentField TaylorField ActiveClock

noncomputable section

structure Window where
  u : Site
  s : ℚ
  m : ℚ
  pos : 0 < s
  le : s ≤ m
  twice : m ≤ 2*s

namespace Window

def bound (w : Window) (L A B : ℚ) (n : ℕ) :=
  min (-A-n*w.s) (-B-n*w.m+L)

structure Cap (w : Window) (L : ℚ) (n : ℕ) (y : Ser) (A B : ℚ) : Prop where
  order : A ≤ B
  atJet : ∀ i ≤ n, OrdGe w.u.o ((derivative ℂ)^[i] y) (w.bound L A B i)

namespace Cap

variable {w : Window} {L A B C D : ℚ} {n : ℕ} {y z : Ser}

theorem lower (h : w.Cap L (n+1) y A B) : w.Cap L n y A B :=
  ⟨h.order,fun i hi => h.atJet i (Nat.le_succ_of_le hi)⟩

theorem step (h : w.Cap L (n+1) y A B) :
    w.Cap L n (derivative ℂ y) (A+w.s) (B+w.m) := by
  refine ⟨add_le_add h.order w.le,fun i hi => ?_⟩
  have hh := h.atJet (i+1) (by omega)
  rw [Function.iterate_succ_apply] at hh
  convert hh using 1
  unfold bound
  push_cast
  congr 1 <;> ring

theorem zero (h : A ≤ B) (hy : OrdGe w.u.o y (-A)) : w.Cap L 0 y A B := by
  refine ⟨h,?_⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact hy.mono (by simp [bound])

theorem succ (h : w.Cap L 0 y A B)
    (hd : w.Cap L n (derivative ℂ y) (A+w.s) (B+w.m)) : w.Cap L (n+1) y A B := by
  refine ⟨h.order,?_⟩
  rintro (_ | i) hi
  · exact h.atJet 0 le_rfl
  rw [Function.iterate_succ_apply]
  convert hd.atJet i (by omega) using 1
  unfold bound
  push_cast
  congr 1 <;> ring

theorem initial (h : w.Cap L n y A B) : w.Cap L 0 y A B :=
  ⟨h.order,fun i hi => h.atJet i (hi.trans (Nat.zero_le n))⟩

theorem mono (h : w.Cap L n y A B) (ha : A ≤ C) (hb : B ≤ D) (hc : C ≤ D) :
    w.Cap L n y C D := by
  refine ⟨hc,fun i hi => (h.atJet i hi).mono ?_⟩
  exact min_le_min (by linarith) (by linarith)

theorem improve (h : w.Cap L n y A B) {e : ℚ} (ha : A ≤ C) (hb : B+e ≤ D) (hc : C ≤ D) :
    w.Cap (L+e) n y C D := by
  refine ⟨hc,fun i hi => (h.atJet i hi).mono ?_⟩
  exact min_le_min (by linarith) (by linarith)

theorem add (h : w.Cap L n y A B) (g : w.Cap L n z A B) :
    w.Cap L n (y+z) A B := by
  refine ⟨h.order,fun i hi => ?_⟩
  have hh : (derivative ℂ)^[i] (y+z) = (derivative ℂ)^[i] y + (derivative ℂ)^[i] z := by
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply',ih,map_add]
  rw [hh]
  exact w.u.ho.ge_add (h.atJet i hi) (g.atJet i hi)

theorem neg (h : w.Cap L n y A B) : w.Cap L n (-y) A B := by
  refine ⟨h.order,fun i hi => ?_⟩
  have hh : (derivative ℂ)^[i] (-y) = -(derivative ℂ)^[i] y := by
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply',ih,map_neg]
  rw [hh]
  exact w.u.ho.ge_neg (h.atJet i hi)

theorem sub (h : w.Cap L n y A B) (g : w.Cap L n z A B) :
    w.Cap L n (y-z) A B := by rw [sub_eq_add_neg]; exact h.add g.neg

theorem mul₀ (hl : 0 ≤ L) (h : w.Cap L 0 y A B) (g : w.Cap L 0 z C D) :
    w.Cap L 0 (y*z) (A+C) (B+D) := by
  refine ⟨add_le_add h.order g.order,?_⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  refine (w.u.ho.ge_mul (h.atJet 0 le_rfl) (g.atJet 0 le_rfl)).mono ?_
  simp only [bound,Nat.cast_zero,zero_mul,sub_zero]
  simp only [min_def]
  split_ifs <;> linarith [h.order,g.order]

theorem mul (hl : 0 ≤ L) (h : w.Cap L n y A B) (g : w.Cap L n z C D) :
    w.Cap L n (y*z) (A+C) (B+D) := by
  induction n generalizing y z A B C D with
  | zero => exact mul₀ hl h g
  | succ n ih =>
    apply succ (mul₀ hl h.initial g.initial)
    rw [derivative_mul]
    apply add
    · convert ih h.step g.lower using 1 <;> ring
    convert ih h.lower g.step using 1 <;> ring

theorem one (w : Window) (L : ℚ) (n : ℕ) : w.Cap L n 1 0 0 := by
  refine ⟨le_rfl,?_⟩
  rintro (_|i) _
  · exact (OrdGe.of_eq w.u.ho.one).mono (by simp [bound])
  rw [Function.iterate_succ_apply,derivative_one]
  have he : (derivative ℂ)^[i] (0:Ser) = 0 := Function.iterate_fixed (map_zero (derivative ℂ)) i
  rw [he]
  exact .zero _

theorem pow (hl : 0 ≤ L) (h : w.Cap L n y A B) (i : ℕ) :
    w.Cap L n (y^i) (i*A) (i*B) := by
  induction i with
  | zero => simpa using one w L n
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact mul hl ih h

theorem of_clock (w : Window) (L : ℚ) (n : ℕ)
    (hy : y ∈ w.u.d.pairClockField w.u.s) : w.Cap L n y 0 0 := by
  refine ⟨le_rfl,fun i _ => ?_⟩
  have hm (j : ℕ) : (derivative ℂ)^[j] y ∈ w.u.d.pairClockField w.u.s := by
    induction j with
    | zero => exact hy
    | succ j ih => rw [Function.iterate_succ_apply']; exact (clock_deriv _ _).mem _ ih
  exact (w.u.bounded (w.u.overClock (hm i))).mono
    (min_le_of_left_le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) i) w.pos.le]))

theorem scalar (hl : 0 ≤ L) (hc : z ∈ w.u.d.pairClockField w.u.s)
    (h : w.Cap L n y A B) : w.Cap L n (z*y) A B := by
  simpa only [zero_add] using mul hl (of_clock w L n hc) h

theorem times (hl : 0 ≤ L) (h : w.Cap L n y A B)
    (g : w.Cap L n z C D) {P Q : ℚ} (ha : A+C ≤ P) (hb : B+D ≤ Q) (hp : P ≤ Q) :
    w.Cap L n (y*z) P Q := (mul hl h g).mono ha hb hp

end Cap
end Window
end
end QS.ClockExclusion
