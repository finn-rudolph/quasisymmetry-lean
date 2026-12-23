module

public import QS.Lib.ClockEndBalanceParity
public import QS.Lib.ClockEndBalancePlug
import Mathlib.Tactic.Linarith

/-! Read an even row at any order up to twice the spin order and
strictly below the first integral correction. -/

public section

namespace QS.ClockCurve.Curve.Parity

open ActiveClock Slice Cert

variable {u : Curve} {w : EndPlace u} {f : Grid w} {e : Ser} {X : ℕ → ℂ}
  {p : ℕ → Tag} {g : ℕ → ℤ} {y : ℕ → Ser} {Y : ℕ → ℂ} {z : ℕ → Form}
  {d : ℤ} {l : CPoly}

variable (h : Frame f e X) (hs : ∀ i < 39, Fits f e X (p i) (Cap.scaled u g y i))
include h hs

theorem coeffs {m : ℕ} (hm : m < 256^39) :
    Fits f e X (monomial p m 39) (scale u (Cap.total g m 39) (mono y m)) := by
  rw [Cap.scale_mono _ _ _ hm,mono_short _ hm]
  suffices hh : ∀ i ≤ 39, Fits f e X (monomial p m i)
      (∏ j ∈ Finset.range i, Cap.scaled u g y j ^ digit m j) from hh _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    simpa only [monomial,Finset.range_zero,Finset.prod_empty,Int.cast_one] using
      (show Fits f e X (numTag 1) ((1:ℤ):Ser) from Pair.fits_num f.window X 1)
  | succ i ih =>
    intro hi
    specialize ih (Nat.le_of_succ_le hi)
    rw [monomial,Finset.prod_range_succ]
    split
    · rename_i he
      rw [Nat.eq_of_beq_eq_true he,pow_zero,mul_one]
      exact ih
    exact ih.mul ((hs i hi).pow h _) h

omit hs in
theorem drop {r : ℤ} {x : Ser} (hr : r < d) (hx : scale u r x ∈ w.reg) :
    f.Has (scale u d x) 0 0 := by
  have hv : w.small (u.k⁻¹/f.e) := by
    right
    rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
    linarith [h.early]
  have he : ∀ n : ℕ, f.Has (scale u (r+1+n) x) 0 0 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,next]
      apply f.lift
      rw [AtValue,map_zero,sub_zero,mul_div_assoc,mul_comm]
      exact hv.mul hx
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,next]
      exact ih.step
  simpa only [Int.toNat_of_nonneg (show 0 ≤ d-(r+1) by omega),add_sub_cancel] using he (d-(r+1)).toNat

variable (hb : Cap.Slots w g Y z y)
include hb

theorem one {a : ℤ × ℕ} (ha : Cap.bound g d a = true) :
    Pair.Fits f.window X (term p g d a) (scale u d ((a.1:Ser)*mono y a.2)) := by
  obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
  have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
  unfold term
  split
  · rename_i he
    rw [← he]
    simpa only [scale,mul_assoc] using
      (Pair.fits_num f.window X a.1).mul f.pole (coeffs h hs hm').unpack
  rename_i he
  intro _
  change f.Has _ (Packed.val X Pair.zeroP) (Packed.val X Pair.zeroP)
  rw [Pair.val_zero]
  apply drop h ((of_decide_eq_true hd).lt_of_ne he)
  rw [scale,mul_assoc,← scale,Cap.scale_mono _ _ _ hm']
  exact w.reg.mul_mem (intCast_mem _ _) (hb.mono_at hm').regular

theorem row (hl : l.all (Cap.bound g d) = true) :
    Pair.Fits f.window X (reduce p g d l) (scale u d (eval y l)) := by
  induction l with
  | nil =>
    rw [reduce,eval_nil,scale,zero_mul]
    exact Pair.fits_zero _ _
  | cons a l ih =>
    obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hl
    rw [reduce,eval_cons,scale,add_mul]
    exact (one h hs hb ha).add (ih hb')

end QS.ClockCurve.Curve.Parity
