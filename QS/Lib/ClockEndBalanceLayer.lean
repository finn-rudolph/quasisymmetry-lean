module

public import QS.Lib.ClockEndBalanceGridDeriv
public import QS.Lib.ClockEndBalanceWeight
import Mathlib.Tactic.Ring

/-! Adapt the Slice monomial argument to a free weight function and
a window discarding 1/k. No row has to be regenerated. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Layer

open ActiveClock Slice Cert

noncomputable section

def term (p : ℕ → Pair) (g : ℕ → ℤ) (d : ℤ) (a : ℤ × ℕ) :=
  if Cap.total g a.2 39 = d then (Pair.numP a.1).mul (mon p a.2 39) else Pair.zero

def reduce (p : ℕ → Pair) (g : ℕ → ℤ) (d : ℤ) : CPoly → Pair
  | [] => Pair.zero
  | a :: l => (term p g d a).add (reduce p g d l)

structure Input {u : Curve} (w : Window u) (X : ℕ → ℂ)
    (p : ℕ → Pair) (g : ℕ → ℤ) (y : ℕ → Ser) : Prop where
  pole : w.base.o u.k < 0
  keep : w.keep = false
  coeff : ∀ i < 39, w.rel (scale u (g i) (y i)) (Packed.val X (p i).hi) (Packed.val X (p i).lo)

namespace Input

variable {u : Curve} {w : Window u} {X : ℕ → ℂ} {p : ℕ → Pair} {g : ℕ → ℤ} {y : ℕ → Ser}
variable (h : Input w X p g y)
include h

theorem bounded {m : ℕ} (hm : m < 256^39) :
    ∃ a b, w.rel (scale u (Cap.total g m 39) (mono y m)) a b := by
  rw [mono_short y hm]
  suffices hh : ∀ n ≤ 39, ∃ a b, w.rel (scale u (Cap.total g m n)
      (∏ i ∈ Finset.range n, y i ^ digit m i)) a b from hh 39 le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨1,0,?_⟩
    simpa only [scale,Cap.total,neg_zero,zpow_zero,mul_one,Finset.range_zero,Finset.prod_empty,
      map_one] using w.const 1
  | succ n ih =>
    intro hn
    obtain ⟨_,_,ha⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨_,_,hb⟩ := Window.pow h.pole (h.coeff n hn) (digit m n)
    rw [Cap.total,Finset.prod_range_succ,Slice.product]
    exact ⟨_,_,w.mul h.pole ha hb⟩

theorem coeffs {m : ℕ} (hm : m < 256^39) :
    Pair.Fits w X (mon p m 39) (scale u (Cap.total g m 39) (mono y m)) := by
  rw [mono_short y hm]
  suffices hh : ∀ n ≤ 39, Pair.Fits w X (mon p m n) (scale u (Cap.total g m n)
      (∏ i ∈ Finset.range n, y i ^ digit m i)) from hh 39 le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [mon,scale,Cap.total,neg_zero,zpow_zero,mul_one,Finset.range_zero,
      Finset.prod_empty,Int.cast_one] using Pair.fits_num w X 1
  | succ n ih =>
    intro hn
    specialize ih (Nat.le_of_succ_le hn)
    rw [mon,Cap.total,Finset.prod_range_succ]
    split
    · rename_i he
      have he' : digit m n = 0 := by simpa only [Nat.beq_eq] using he
      rw [he',pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
      exact ih
    · rw [Slice.product,scale_pow]
      have hc : Pair.Fits w X (p n) (scale u (g n) (y n)) := fun _ => h.coeff n hn
      exact ih.mul h.pole (hc.pow h.pole _)

theorem one {d : ℤ} {a : ℤ × ℕ} (ha : Cap.bound g d a = true) :
    Pair.Fits w X (term p g d a) (scale u d ((a.1:Ser)*mono y a.2)) := by
  obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
  have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
  have hh := of_decide_eq_true hd
  unfold term
  split
  · rename_i he
    rw [← he]
    simpa only [scale,mul_assoc] using
      (Pair.fits_num w X a.1).mul h.pole (h.coeffs hm')
  intro _
  obtain ⟨a₀,b₀,hz⟩ := h.bounded hm'
  have ht := w.mul h.pole (w.const (a.1:ℂ)) hz
  rw [map_intCast,scale,← mul_assoc,← scale] at ht
  by_cases he : Cap.total g a.2 39 + 1 = d
  · rw [← he,next]
    have hj := w.step h.pole ht
    rw [h.keep,ite_eq_right (by decide)] at hj
    exact hj
  exact drop h.pole ht (by omega)

theorem row {d : ℤ} {l : CPoly} (hl : l.all (Cap.bound g d) = true) :
    Pair.Fits w X (reduce p g d l) (scale u d (eval y l)) := by
  induction l with
  | nil =>
    rw [reduce,eval_nil,scale,zero_mul]
    exact Pair.fits_zero _ _
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hl
    rw [reduce,eval_cons,scale,add_mul]
    exact (h.one ha).add (ih hb)

end Input

end

end QS.ClockCurve.Curve.Layer
