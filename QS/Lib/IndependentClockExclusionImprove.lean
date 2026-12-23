module

public import QS.Lib.IndependentClockExclusionWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Triangular improvement of the two derivative bounds, assuming
the strict inequalities for the Q and M remainders. The induction on
jet length takes place *inside* the induction on the order gain. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock LaurentSeries MomentField

noncomputable section

namespace Site

variable (u : Site)

def qMain := 16*u.h^2 - 16*(u.p*u.h) - 4*(u.x*(u.p+u.h)) - 12*u.W
def mMain := 312*u.h^2 - 296*(u.p*u.h) + 32*u.p^2 - 21*u.x^2 -
    82*(u.x*u.p) - 88*(u.x*u.h) - 186*u.W
def eQ := 8*derivative ℂ u.h + u.qMain
def eM := -8*derivative ℂ u.p + 124*derivative ℂ u.h + u.mMain

end Site

namespace Window

variable {w : Window} {n : ℕ} {L : ℚ}

def All (w : Window) (L : ℚ) := ∀ n, w.State L n

def saving (w : Window) := min 1 (w.m/2)

theorem saving_pos (w : Window) : 0 < w.saving :=
  lt_min (by norm_num) (by linarith [w.le,w.pos])

theorem zcap {y : Ser} {A B : ℚ} (hb : A ≤ B)
    (h : ∀ i : ℕ, OrdGe w.u.o ((derivative ℂ)^[i] y) (-B-i*w.m)) :
    w.Cap 0 n y A B := by
  refine ⟨hb,fun i _ => (h i).mono (min_le_of_right_le ?_)⟩
  linarith

theorem start_cap (h : w.Good) {y : Ser} (hm : y ∈ w.u.E) (hy : OrdGe w.u.o y (-w.m)) :
    w.Cap 0 n y w.s w.m := by
  apply zcap w.le
  have aux (i : ℕ) : (derivative ℂ)^[i] y ∈ w.u.E ∧
      OrdGe w.u.o ((derivative ℂ)^[i] y) (-w.m-i*w.m) := by
    induction i with
    | zero => simpa using And.intro hm hy
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨w.u.regular _ ih.1,(h.fast.loss _ ih.1 _ ih.2).mono (by push_cast; linarith)⟩
  exact fun i => (aux i).2

theorem Good.start (h : w.Good) : w.All 0 := by
  intro n
  induction n with
  | zero => exact h.base 0
  | succ n ih =>
    exact h.advance le_rfl ih (start_cap h w.u.pm h.fast.shifted)
      (start_cap h (div_mem (w.u.regular _ w.u.ym) w.u.ym)
        (h.h.mono (neg_le_neg w.le)))

def Quad (w : Window) (L : ℚ) (n : ℕ) (f : Ser) := w.Cap L n f (w.s+w.s) (w.m+w.m)

theorem State.main (hl : 0 ≤ L) (h : w.State L n) :
    w.Quad L n w.u.qMain ∧ w.Quad L n w.u.mMain := by
  have hh := Cap.mul hl h.h h.h
  have hx := Cap.mul hl h.x h.x
  have hp := Cap.mul hl h.p h.p
  rw [← sq] at hh hx hp
  have hph := Cap.mul hl h.p h.h
  have hw := h.W hl
  constructor
  · exact (((Cap.scalar hl (ofNat_mem _ 16) hh).sub
      (Cap.scalar hl (ofNat_mem _ 16) hph)).sub
      (Cap.scalar hl (ofNat_mem _ 4) (Cap.mul hl h.x (h.p.add h.h)))).sub
      (Cap.scalar hl (ofNat_mem _ 12) hw)
  exact ((((((Cap.scalar hl (ofNat_mem _ 312) hh).sub
    (Cap.scalar hl (ofNat_mem _ 296) hph)).add
    (Cap.scalar hl (ofNat_mem _ 32) hp)).sub
    (Cap.scalar hl (ofNat_mem _ 21) hx)).sub
    (Cap.scalar hl (ofNat_mem _ 82) (Cap.mul hl h.x h.p))).sub
    (Cap.scalar hl (ofNat_mem _ 88) (Cap.mul hl h.x h.h))).sub
    (Cap.scalar hl (ofNat_mem _ 186) hw)

theorem Good.advance_rows (hg : w.Good) (hl : 0 ≤ L) (h : w.State L n)
    (hq : w.Quad L n w.u.eQ) (hm : w.Quad L n w.u.eM) : w.State L (n+1) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨hq',hm'⟩ := h.main hl
  have hs : (8:Ser)⁻¹ ∈ w.u.d.pairClockField w.u.s := inv_mem (ofNat_mem _ 8)
  have hd : w.Quad L n (derivative ℂ w.u.h) := by
    unfold Quad at *
    convert Cap.scalar hl hs (hq.sub hq') using 1
    unfold Site.eQ
    rw [add_sub_cancel_right,inv_mul_cancel_left₀ (by norm_num : (8:Ser) ≠ 0)]
  apply hg.advance hl h _ ((hg.base L).h.succ hd)
  apply (hg.base L).p.succ
  unfold Quad at *
  convert Cap.scalar hl hs ((hm'.add (Cap.scalar hl (ofNat_mem _ 124) hd)).sub hm) using 1
  unfold Site.eM
  ring

def Improvement (w : Window) :=
  ∀ L, 0 ≤ L → w.All L → ∀ n,
    w.Quad (L+w.saving) n w.u.eQ ∧ w.Quad (L+w.saving) n w.u.eM

theorem Good.gain (hg : w.Good) (hi : w.Improvement) (j : ℕ) :
    w.All (j*w.saving) := by
  induction j with
  | zero => rw [Nat.cast_zero,zero_mul]; exact hg.start
  | succ j ih =>
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℚ) j) w.saving_pos.le
    rw [Nat.cast_succ,add_mul,one_mul]
    intro n
    induction n with
    | zero => exact hg.base _
    | succ n hn =>
      have ht := hi _ hl ih n
      exact hg.advance_rows (add_nonneg hl w.saving_pos.le) hn ht.1 ht.2

end Window
end
end QS.ClockExclusion
