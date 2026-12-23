module

public import QS.Lib.ClockSpinJet
import Mathlib.Tactic.Ring

/-! Truncate the original packed monomials at second order.
Every product checks the packed digit bounds. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock Packed Cert Slice

noncomputable section

structure Triple where
  a : Packed
  b : Packed
  d : Packed

namespace Triple

def numT (k : ℤ) : Triple := ⟨const k,Pair.zeroP,Pair.zeroP⟩
def zero : Triple := ⟨Pair.zeroP,Pair.zeroP,Pair.zeroP⟩
def add (p q : Triple) : Triple :=
  ⟨Packed.plus p.a q.a,Packed.plus p.b q.b,Packed.plus p.d q.d⟩

def mul (p q : Triple) : Triple :=
  ⟨times p.a q.a,Packed.plus (times p.a q.b) (times p.b q.a),
   Packed.plus (Packed.plus (times p.a q.d) (times p.b q.b)) (times p.d q.a)⟩

def powT (p : Triple) : ℕ → Triple
  | 0 => numT 1
  | 1 => p
  | n+2 => (powT p (n+1)).mul p

def down (p : Triple) : Triple := ⟨⟨[],p.d.ok⟩,p.a,p.b⟩
def shift (p : Triple) : ℕ → Triple
  | 0 => p
  | n+1 => (shift p n).down

def ok (p : Triple) := p.a.ok && p.b.ok && p.d.ok

def mon (p : ℕ → Triple) (m : ℕ) : ℕ → Triple
  | 0 => numT 1
  | n+1 =>
    if Nat.beq (digit m n) 0 then mon p m n
    else (mon p m n).mul ((p n).powT (digit m n))

def term (p : ℕ → Triple) (d : ℤ) (a : ℤ × ℕ) : Triple :=
  ((numT a.1).mul (mon p a.2 39)).shift (d-degree a.2 39).toNat

def row (p : ℕ → Triple) (d : ℤ) : CPoly → Triple
  | [] => zero
  | a :: l => (term p d a).add (row p d l)

def valid (p : ℕ → Triple) (d : ℤ) (l : CPoly) :=
  l.all (guard d) && (row p d l).ok

def Fits {u : Curve} (w : EndPlace u) (X : ℕ → ℂ) (p : Triple) (x : Ser) :=
  p.ok = true → Two w x (val X p.a) (val X p.b) (val X p.d)

variable {u : Curve} {w : EndPlace u} {X : ℕ → ℂ} {p q : Triple} {x y : Ser}

theorem fits_num (w : EndPlace u) (X : ℕ → ℂ) (a : ℤ) :
    Fits w X (numT a) (a : Ser) := by
  intro _
  change Two w (a:Ser) (val X (const a)) (val X Pair.zeroP) (val X Pair.zeroP)
  rw [num X a rfl,Pair.val_zero,← map_intCast c]
  exact Two.const _ _

theorem fits_zero (w : EndPlace u) (X : ℕ → ℂ) : Fits w X zero 0 := by
  intro _
  change Two w 0 (val X Pair.zeroP) (val X Pair.zeroP) (val X Pair.zeroP)
  rw [Pair.val_zero]
  simpa only [map_zero] using Two.const w 0

theorem Fits.add (hp : Fits w X p x) (hq : Fits w X q y) :
    Fits w X (p.add q) (x+y) := by
  intro h
  have ha : p.ok = true ∧ q.ok = true := by
    simp only [ok,Triple.add,Packed.plus,Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1,h.1.2.1⟩,h.2.1⟩,⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩⟩
  simp only [Triple.add,val,Packed.plus,eval_addP]
  exact (hp ha.1).add (hq ha.2)

theorem Fits.mul (hk : w.o u.k < 0) (hp : Fits w X p x) (hq : Fits w X q y) :
    Fits w X (p.mul q) (x*y) := by
  intro h
  have ha : p.ok = true ∧ q.ok = true := by
    simp only [ok,Triple.mul,Packed.plus,times,Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1.1,h.1.2.2.1.1⟩,h.2.2.1.1⟩,⟨⟨h.1.1.1.2,h.1.2.1.1.2⟩,h.2.1.1.1.2⟩⟩
  have hv (q : Packed) : Gives X q (val X q) := fun _ => rfl
  simp only [ok,Bool.and_eq_true] at h
  simp only [Triple.mul]
  rw [((hv p.a).mul (hv q.a)) h.1.1,
    (((hv p.a).mul (hv q.b)).add ((hv p.b).mul (hv q.a))) h.1.2,
    ((((hv p.a).mul (hv q.d)).add ((hv p.b).mul (hv q.b))).add ((hv p.d).mul (hv q.a))) h.2]
  exact (hp ha.1).mul hk (hq ha.2)

theorem Fits.pow (hk : w.o u.k < 0) (hp : Fits w X p x) (n : ℕ) :
    Fits w X (p.powT n) (x^n) := by
  induction n with
  | zero => simpa only [powT,pow_zero,Int.cast_one] using fits_num w X 1
  | succ n ih =>
    cases n with
    | zero => simpa only [powT,zero_add,pow_one] using hp
    | succ j =>
      rw [powT,pow_succ x (j+1)]
      exact ih.mul hk hp

theorem Fits.shift {s : ℤ} (hk : w.o u.k < 0) (hp : Fits w X p (scale u s x)) (n : ℕ) :
    Fits w X (p.shift n) (scale u (s+n) x) := by
  induction n with
  | zero => simpa only [Triple.shift,Nat.cast_zero,add_zero] using hp
  | succ n ih =>
    rw [Triple.shift,Nat.cast_succ,← add_assoc,next]
    intro h
    have hh : (p.shift n).ok = true := by
      simp only [ok,down,Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.2,h.2⟩,h.1.1⟩
    exact (ih hh).step hk

theorem coeffs {m : ℕ} {p : ℕ → Triple} {y : ℕ → Ser}
    (hk : w.o u.k < 0) (h : ∀ i < 39, Fits w X (p i) (scale u (weight i) (y i)))
    (hm : m < 256^39) :
    Fits w X (mon p m 39) (scale u (degree m 39) (mono y m)) := by
  rw [mono_short y hm]
  suffices hh : ∀ n ≤ 39, Fits w X (mon p m n) (scale u (degree m n)
      (∏ i ∈ Finset.range n, y i ^ digit m i)) from hh 39 le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [mon,scale,degree,neg_zero,zpow_zero,one_mul,Finset.range_zero,
      Finset.prod_empty,Int.cast_one] using fits_num w X 1
  | succ n ih =>
    intro hn
    specialize ih (Nat.le_of_succ_le hn)
    rw [mon,degree,Finset.prod_range_succ]
    split
    · rename_i he
      have he' : digit m n = 0 := by simpa only [Nat.beq_eq] using he
      rw [he',pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
      exact ih
    · rw [Slice.product,scale_pow]
      exact ih.mul hk ((h n hn).pow hk _)

theorem at_row {p : ℕ → Triple} {y : ℕ → Ser} {d : ℤ} {l : CPoly}
    (hk : w.o u.k < 0) (h : ∀ i < 39, Fits w X (p i) (scale u (weight i) (y i)))
    (hl : l.all (guard d) = true) :
    Fits w X (row p d l) (scale u d (eval y l)) := by
  induction l with
  | nil =>
    rw [row,eval_nil,scale,zero_mul]
    exact fits_zero _ _
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    have he : Fits w X ((numT a.1).mul (mon p a.2 39))
        (scale u (degree a.2 39) ((a.1:Ser)*mono y a.2)) := by
      simpa only [scale,mul_assoc] using (fits_num w X a.1).mul hk (coeffs hk h hm')
    have ht := he.shift hk (d-degree a.2 39).toNat
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (of_decide_eq_true hd)),add_sub_cancel] at ht
    rw [row,eval_cons,scale,add_mul]
    exact ht.add (ih hb)

theorem last {p : ℕ → Triple} {y : ℕ → Ser} {d : ℤ} {l : CPoly}
    (hk : w.o u.k < 0) (h : ∀ i < 39, Fits w X (p i) (scale u (weight i) (y i)))
    (hl : valid p d l = true) (he : eval y l = 0) :
    val X (row p d l).d = 0 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hl
  have hh := at_row hk h h₁ h₂
  rw [he,scale,zero_mul] at hh
  exact hh.coeff hk

end Triple

end

end QS.ClockCurve.Curve.SpinJet
