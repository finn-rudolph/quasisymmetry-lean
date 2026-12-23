module

public import QS.Lib.ClockEndBalanceTriple

/-! Extract the second variation directly from a packed row. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Triple

open ActiveClock Cert Packed

noncomputable section

variable {u : Curve} {w : EndPlace u}

structure Inputs (s : Square w) (X : ℕ → ℂ) (p : ℕ → Triple) (y : ℕ → Ser) : Prop where
  hk : w.o u.k = w.o u.z
  hi : s.Has u.k⁻¹ 0 0 0
  coeff : ∀ i < 39, s.Has (scale u (weight i) (y i))
    (val X (p i).top) (val X (p i).mid) (val X (p i).low)

namespace Inputs

variable {s : Square w} {X : ℕ → ℂ} {p : ℕ → Triple} {y : ℕ → Ser} (h : Inputs s X p y)
include h

theorem coeffs {m : ℕ} (hm : m < 256^39) :
    Fits s X (monT p m 39) (scale u (degree m 39) (mono y m)) := by
  rw [mono_short y hm]
  suffices hh : ∀ n ≤ 39, Fits s X (monT p m n) (scale u (degree m n)
      (∏ i ∈ Finset.range n, y i ^ digit m i)) from hh 39 le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [monT,degree,neg_zero,zpow_zero,scale,mul_one,Finset.range_zero,
      Finset.prod_empty,Int.cast_one] using num_fits s X h.hk 1
  | succ n ih =>
    intro hn
    specialize ih (Nat.le_of_succ_le hn)
    rw [monT,degree,Finset.prod_range_succ]
    split
    · rename_i he
      have he' : digit m n = 0 := by simpa only [Nat.beq_eq] using he
      rw [he',pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
      exact ih
    · rw [product,scale_pow]
      have hc : Fits s X (p n) (scale u (weight n) (y n)) := fun _ => h.coeff n hn
      exact ih.mul h.hk (hc.pow h.hk _)

theorem drop {x : Ser} {r d : ℤ} {a b : ℂ} (hx : s.f.Has (scale u r x) a b)
    (hd : r+1 ≤ d) : s.Has (scale u d x) 0 0 0 := by
  have he : ∀ n : ℕ, s.Has (scale u (r+1+n) x) 0 0 0 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,next]
      exact Square.Has.step (s := s) ⟨hx,rfl⟩ h.hk h.hi
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,next]
      exact ih.step h.hk h.hi
  simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hd),add_sub_cancel] using he (d-(r+1)).toNat

theorem term_eval {d : ℤ} {a : ℤ × ℕ} (ha : guard d a = true) :
    Fits s X (termT p d a) (scale u d ((a.1:Ser)*mono y a.2)) := by
  obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
  have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
  have hh := of_decide_eq_true hd
  unfold termT
  split
  · rename_i heq
    rw [← heq]
    simpa only [scale,mul_assoc] using (num_fits s X h.hk a.1).mul h.hk (h.coeffs hm')
  · have hin : Input s.f.window X (fun i => ⟨(p i).top,(p i).mid⟩) y :=
      ⟨s.f.pole,fun i hi => (h.coeff i hi).1⟩
    obtain ⟨a₀,b₀,hz⟩ := hin.bounded hm'
    have ht := s.f.window.mul s.f.pole (s.f.window.const (a.1:ℂ)) hz
    rw [map_intCast,scale,← mul_assoc,← scale] at ht
    intro _
    simp only [zero,Pair.val_zero]
    exact h.drop ht (by omega)

theorem row {d : ℤ} {l : CPoly} (hl : l.all (guard d) = true) :
    Fits s X (reduceT p d l) (scale u d (eval y l)) := by
  induction l with
  | nil =>
    rw [reduceT,eval_nil,scale,zero_mul]
    exact zero_fits s X h.hk
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hl
    rw [reduceT,eval_cons,scale,add_mul]
    exact (h.term_eval ha).add (ih hb)

theorem low {d : ℤ} {l : CPoly} (hl : verifiedT p d l = true) (he : eval y l = 0) :
    val X (reduceT p d l).low = 0 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hl
  have hh := (h.row h₁ h₂).2
  rw [he,scale,zero_mul,map_zero] at hh
  exact hh.symm

end Inputs

end

end QS.ClockCurve.Curve.Slice.Triple
