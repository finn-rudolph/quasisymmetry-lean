module

public import QS.Lib.ClockCurveExclusionWindow
public import QS.Lib.ClockCurveExclusionJetCore
import Mathlib.Tactic.Ring

/-! Kernel-checked arithmetic for the value and first coefficient
of a scaled row. All terms are obtained directly from CPoly. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice

open ActiveClock Packed Cert

noncomputable section

namespace Pair

def Fits {u : Curve} (w : Window u) (X : ℕ → ℂ) (p : Pair) (x : Ser) :=
  p.ok = true → w.rel x (val X p.hi) (val X p.lo)

variable {u : Curve} {w : Window u} {X : ℕ → ℂ} {p q : Pair} {x y : Ser}

theorem val_zero (X : ℕ → ℂ) : val X zeroP = 0 := eval_nil X

theorem fits_num (w : Window u) (X : ℕ → ℂ) (a : ℤ) :
    Fits w X (numP a) (a : Ser) := by
  intro _
  change w.rel (a:Ser) (val X (const a)) (val X zeroP)
  rw [num X a rfl,val_zero,← map_intCast c]
  exact w.const _

theorem fits_zero (w : Window u) (X : ℕ → ℂ) : Fits w X zero 0 := by
  intro _
  change w.rel 0 (val X zeroP) (val X zeroP)
  rw [val_zero]
  simpa only [map_zero] using w.const 0

theorem Fits.add (hp : Fits w X p x) (hq : Fits w X q y) :
    Fits w X (p.add q) (x+y) := by
  intro h
  change (p.hi.ok && q.hi.ok && (p.lo.ok && q.lo.ok)) = true at h
  simp only [Bool.and_eq_true] at h
  have h₁ : p.ok = true := Bool.and_eq_true_iff.mpr ⟨h.1.1,h.2.1⟩
  have h₂ : q.ok = true := Bool.and_eq_true_iff.mpr ⟨h.1.2,h.2.2⟩
  simp only [Pair.add,val,Packed.plus,eval_addP]
  exact w.add (hp h₁) (hq h₂)

theorem Fits.mul (hk : w.base.o u.k < 0) (hp : Fits w X p x) (hq : Fits w X q y) :
    Fits w X (p.mul q) (x*y) := by
  intro h
  have h' := h
  simp only [ok,Pair.mul,Packed.plus,times,Bool.and_eq_true] at h'
  have h₁ : p.ok = true := Bool.and_eq_true_iff.mpr ⟨h'.1.1.1,h'.2.2.1.1⟩
  have h₂ : q.ok = true := Bool.and_eq_true_iff.mpr ⟨h'.1.1.2,h'.2.1.1.2⟩
  have hv (q : Packed) : Gives X q (val X q) := fun _ => rfl
  have H := Bool.and_eq_true_iff.mp h
  change w.rel (x*y) (val X (times p.hi q.hi))
    (val X (Packed.plus (times p.hi q.lo) (times p.lo q.hi)))
  rw [((hv p.hi).mul (hv q.hi)) H.1,
    (((hv p.hi).mul (hv q.lo)).add ((hv p.lo).mul (hv q.hi))) H.2]
  exact w.mul hk (hp h₁) (hq h₂)

theorem Fits.pow (hk : w.base.o u.k < 0) (hp : Fits w X p x) (n : ℕ) :
    Fits w X (p.powP n) (x^n) := by
  induction n with
  | zero => simpa only [powP,pow_zero,Int.cast_one] using fits_num w X 1
  | succ n ih =>
    cases n with
    | zero => simpa only [powP,zero_add,pow_one] using hp
    | succ j =>
      rw [powP,pow_succ x (j+1)]
      exact ih.mul hk hp

end Pair

end

end QS.ClockCurve.Curve.Slice
