module

public import QS.Lib.ClockCurveExclusionJetCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coefficient extraction in a weighted packed monomial. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice

open ActiveClock Packed Cert

noncomputable section

structure Input {u : Curve} (w : Window u) (X : ℕ → ℂ)
    (p : ℕ → Pair) (y : ℕ → Ser) : Prop where
  pole : w.base.o u.k < 0
  coeff : ∀ i < 39, w.rel (scale u (weight i) (y i)) (val X (p i).hi) (val X (p i).lo)

variable {u : Curve} {w : Window u} {X : ℕ → ℂ} {p : ℕ → Pair} {y : ℕ → Ser}

theorem mono_short (x : ℕ → Ser) {m : ℕ} (hm : m < 256^39) :
    mono x m = ∏ i ∈ Finset.range 39, x i ^ digit m i := by
  rw [mono_eq_prod x (le_max_right 39 m)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
  intro i _ hi
  have hi' : 39 ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hh : m < 256^i := hm.trans_le (Nat.pow_le_pow_right (by decide) hi')
  simp only [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]

theorem scale_pow (u : Curve) (s : ℤ) (x : Ser) (n : ℕ) :
    scale u (n*s) (x^n) = scale u s x ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,scale,neg_zero,pow_zero,zpow_zero,mul_one,pow_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,product,ih,pow_succ]

namespace Input

variable (h : Input w X p y)
include h

theorem bounded {m : ℕ} (hm : m < 256^39) :
    ∃ a b, w.rel (scale u (degree m 39) (mono y m)) a b := by
  rw [mono_short y hm]
  suffices hh : ∀ n ≤ 39, ∃ a b, w.rel (scale u (degree m n)
      (∏ i ∈ Finset.range n, y i ^ digit m i)) a b from hh 39 le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨1,0,?_⟩
    simpa only [scale,degree,neg_zero,zpow_zero,mul_one,Finset.range_zero,Finset.prod_empty,
      map_one] using w.const 1
  | succ n ih =>
    intro hn
    obtain ⟨_,_,ha⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨_,_,hb⟩ := Window.pow h.pole (h.coeff n hn) (digit m n)
    rw [degree,Finset.prod_range_succ,product]
    exact ⟨_,_,w.mul h.pole ha hb⟩

theorem coeffs {m : ℕ} (hm : m < 256^39) :
    Pair.Fits w X (mon p m 39) (scale u (degree m 39) (mono y m)) := by
  rw [mono_short y hm]
  suffices hh : ∀ n ≤ 39, Pair.Fits w X (mon p m n) (scale u (degree m n)
      (∏ i ∈ Finset.range n, y i ^ digit m i)) from hh 39 le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [mon,scale,degree,neg_zero,zpow_zero,mul_one,Finset.range_zero,
      Finset.prod_empty,Int.cast_one] using Pair.fits_num w X 1
  | succ n ih =>
    intro hn
    specialize ih (Nat.le_of_succ_le hn)
    rw [mon,degree,Finset.prod_range_succ]
    split
    · rename_i he
      have he' : digit m n = 0 := by simpa only [Nat.beq_eq] using he
      rw [he',pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
      exact ih
    · rw [product,scale_pow]
      have hc : Pair.Fits w X (p n) (scale u (weight n) (y n)) := fun _ => h.coeff n hn
      exact ih.mul h.pole (hc.pow h.pole _)

end Input

end

end QS.ClockCurve.Curve.Slice
