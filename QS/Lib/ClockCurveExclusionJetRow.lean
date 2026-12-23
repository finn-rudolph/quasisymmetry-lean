module

public import QS.Lib.ClockCurveExclusionJetMono
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Truncate a packed row at the top two integer layers. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice

open ActiveClock Packed Cert

noncomputable section

variable {u : Curve} {w : Window u} {X : ℕ → ℂ} {p : ℕ → Pair} {y : ℕ → Ser}

theorem drop {x : Ser} {s d : ℤ} {a b : ℂ} (hk : w.base.o u.k < 0)
    (h : w.rel (scale u s x) a b) (hd : s+2 ≤ d) :
    w.rel (scale u d x) 0 0 := by
  have he : ∀ n : ℕ, w.rel (scale u (s+2+n) x) 0 0 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,show s+2 = s+1+1 by ring,next,next]
      simpa only [ite_self] using w.step hk (w.step hk h)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,next]
      simpa only [ite_self] using w.step hk ih
  simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hd),add_sub_cancel] using he (d-(s+2)).toNat

namespace Input

variable (h : Input w X p y)
include h

theorem term_eval {d : ℤ} {a : ℤ × ℕ} (ha : guard d a = true) :
    Pair.Fits w X (term w.keep p d a) (scale u d ((a.1:Ser)*mono y a.2)) := by
  obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
  have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
  have hh := of_decide_eq_true hd
  have he : Pair.Fits w X ((Pair.numP a.1).mul (mon p a.2 39))
      (scale u (degree a.2 39) ((a.1:Ser)*mono y a.2)) := by
    have ht := (Pair.fits_num w X a.1).mul h.pole (h.coeffs hm')
    simpa only [scale,mul_assoc] using ht
  obtain ⟨a₀,b₀,hz⟩ := h.bounded hm'
  have ht := w.mul h.pole (w.const (a.1:ℂ)) hz
  rw [map_intCast,scale,← mul_assoc,← scale] at ht
  unfold term
  dsimp only
  split
  · rename_i heq
    rwa [← heq]
  split
  · rename_i heq
    split
    · rename_i hkeep
      intro hg
      rw [← heq,next]
      have hg' := Bool.and_eq_true_iff.mp hg
      have hi := he (Bool.and_eq_true_iff.mpr ⟨hg'.2,hg'.1⟩)
      have hj := w.step h.pole hi
      rw [ite_eq_left hkeep] at hj
      exact hj
    · rename_i hkeep
      intro _
      rw [← heq,next]
      have hj := w.step h.pole ht
      rw [ite_eq_right hkeep] at hj
      exact hj
  · intro _
    exact drop h.pole ht (by omega)

theorem row {d : ℤ} {l : CPoly} (hl : l.all (guard d) = true) :
    Pair.Fits w X (reduce w.keep p d l) (scale u d (eval y l)) := by
  induction l with
  | nil =>
    rw [reduce,eval_nil,scale,zero_mul]
    exact Pair.fits_zero _ _
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hl
    rw [reduce,eval_cons,scale,add_mul]
    exact (h.term_eval ha).add (ih hb)

theorem both {d : ℤ} {l : CPoly} (hl : verified w.keep p d l = true) (he : eval y l = 0) :
    val X (reduce w.keep p d l).hi = 0 ∧ val X (reduce w.keep p d l).lo = 0 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hl
  have hh := h.row h₁ h₂
  rw [he,scale,zero_mul] at hh
  exact w.coeffs h.pole hh

end Input

end

end QS.ClockCurve.Curve.Slice
