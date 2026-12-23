module

public import QS.Lib.ClockEndBalanceLayer
import Mathlib.Tactic.Linarith

/-! If the fractional part vanishes on all inputs, the same holds
for every polynomial row within the certified weight bound. -/

public section

namespace QS.ClockCurve.Curve.Grid

open ActiveClock Slice Cert

variable {u : Curve} {w : EndPlace u} {f : Grid w} {y : ℕ → Ser} {g : ℕ → ℤ} {l : CPoly}
  {d : ℤ} {x z : Ser}

@[expose] def Flat (f : Grid w) (x : Ser) := ∃ a, f.Has x a 0

theorem flat_const (f : Grid w) (a : ℂ) : f.Flat (c a) := ⟨a,f.const _⟩

theorem Flat.mul (h : f.Flat x) (k : f.Flat z) : f.Flat (x*z) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨_,by simpa only [mul_zero,zero_mul,add_zero] using ha.mul hb⟩

theorem Flat.add (h : f.Flat x) (k : f.Flat z) : f.Flat (x+z) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨_,by simpa only [add_zero] using ha.add hb⟩

theorem Flat.pow (h : f.Flat x) (n : ℕ) : f.Flat (x^n) := by
  induction n with
  | zero => simpa only [map_one,pow_zero] using f.flat_const 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Flat.up {r : ℤ} (h : f.Flat (scale u r x)) (hr : r ≤ d) : f.Flat (scale u d x) := by
  have he (i : ℕ) : f.Flat (scale u (r+i) x) := by
    induction i with
    | zero => simpa only [Nat.cast_zero,add_zero] using h
    | succ j ih =>
      obtain ⟨_,hh⟩ := ih
      rw [Nat.cast_succ,← add_assoc,next]
      exact ⟨0,hh.step⟩
  simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hr),add_sub_cancel] using he (d-r).toNat

theorem polynomial (hs : ∀ i < 39, f.Flat (Cap.scaled u g y i))
    (hb : l.all (Cap.bound g d) = true) : f.Flat (scale u d (eval y l)) := by
  have hm {j : ℕ} (hj : j < 256^39) : f.Flat (scale u (Cap.total g j 39) (mono y j)) := by
    rw [Cap.scale_mono _ _ _ hj,Slice.mono_short _ hj]
    suffices hv : ∀ i ≤ 39, f.Flat (∏ n ∈ Finset.range i, Cap.scaled u g y n ^ digit j n) from
      hv _ le_rfl
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [Finset.range_zero,Finset.prod_empty,map_one] using f.flat_const 1
    | succ i ih =>
      intro hi
      rw [Finset.prod_range_succ]
      exact (ih (by omega)).mul ((hs i hi).pow _)
  induction l with
  | nil =>
    rw [eval_nil,scale,zero_mul]
    simpa only [map_zero] using f.flat_const 0
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hb
    obtain ⟨hj,hd⟩ := Bool.and_eq_true_iff.mp ha
    have hx := (f.flat_const (a.1:ℂ)).mul (hm (j := a.2) (by simpa only [Nat.blt_eq] using hj))
    rw [map_intCast,scale,← mul_assoc,← scale] at hx
    rw [eval_cons,scale,add_mul,← scale,← scale]
    exact (hx.up (of_decide_eq_true hd)).add (ih hb)

end QS.ClockCurve.Curve.Grid
