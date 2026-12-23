module

public import QS.Lib.ClockEndBalanceSquare
import Mathlib.Tactic.Ring

/-! Packed arithmetic for a quadratic variation. We use the same
weights as Slice. Terms one weight below the top drop out by the
differential equation of the reciprocal curvature. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice

open ActiveClock Cert Packed

noncomputable section

structure Triple where
  top : Packed
  mid : Packed
  low : Packed

namespace Triple

def numT (a : ℤ) : Triple := ⟨const a,Pair.zeroP,Pair.zeroP⟩
def zero : Triple := ⟨Pair.zeroP,Pair.zeroP,Pair.zeroP⟩
def ok (p : Triple) := p.top.ok && p.mid.ok && p.low.ok
def add (p q : Triple) : Triple :=
  ⟨Packed.plus p.top q.top,Packed.plus p.mid q.mid,Packed.plus p.low q.low⟩
def mul (p q : Triple) : Triple :=
  ⟨times p.top q.top,Packed.plus (times p.top q.mid) (times p.mid q.top),
    Packed.plus (Packed.plus (times p.top q.low) (times p.mid q.mid)) (times p.low q.top)⟩
def power (p : Triple) : ℕ → Triple
  | 0 => numT 1
  | 1 => p
  | n+2 => (power p (n+1)).mul p

def monT (p : ℕ → Triple) (m : ℕ) : ℕ → Triple
  | 0 => numT 1
  | n+1 => if Nat.beq (digit m n) 0 then monT p m n
    else (monT p m n).mul ((p n).power (digit m n))

def termT (p : ℕ → Triple) (d : ℤ) (a : ℤ × ℕ) :=
  if degree a.2 39 = d then (numT a.1).mul (monT p a.2 39) else zero

def reduceT (p : ℕ → Triple) (d : ℤ) : CPoly → Triple
  | [] => zero
  | a :: l => (termT p d a).add (reduceT p d l)

def verifiedT (p : ℕ → Triple) (d : ℤ) (l : CPoly) :=
  l.all (guard d) && (reduceT p d l).ok

variable {u : Curve} {w : EndPlace u}

def Fits (s : Square w) (X : ℕ → ℂ) (p : Triple) (x : Ser) :=
  p.ok = true → s.Has x (val X p.top) (val X p.mid) (val X p.low)

variable {s : Square w} {X : ℕ → ℂ} {p q : Triple} {x y : Ser}

theorem num_fits (s : Square w) (X : ℕ → ℂ) (hk : w.o u.k = w.o u.z) (a : ℤ) :
    Fits s X (numT a) a := by
  intro _
  change s.Has (a:Ser) (val X (const a)) (val X Pair.zeroP) (val X Pair.zeroP)
  rw [num X a rfl,Pair.val_zero,← map_intCast c]
  exact s.const hk _

theorem zero_fits (s : Square w) (X : ℕ → ℂ) (hk : w.o u.k = w.o u.z) :
    Fits s X zero 0 := by
  intro _
  change s.Has 0 (val X Pair.zeroP) (val X Pair.zeroP) (val X Pair.zeroP)
  rw [Pair.val_zero]
  simpa only [map_zero] using s.const hk 0

theorem Fits.add (hp : Fits s X p x) (hq : Fits s X q y) : Fits s X (p.add q) (x+y) := by
  intro h
  simp only [ok,Triple.add,Packed.plus,Bool.and_eq_true] at h
  have h₁ : p.ok = true := by
    simp only [ok,Bool.and_eq_true]
    exact ⟨⟨h.1.1.1,h.1.2.1⟩,h.2.1⟩
  have h₂ : q.ok = true := by
    simp only [ok,Bool.and_eq_true]
    exact ⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩
  simp only [Triple.add,val,Packed.plus,eval_addP]
  exact (hp h₁).add (hq h₂)

theorem Fits.mul (hk : w.o u.k = w.o u.z) (hp : Fits s X p x) (hq : Fits s X q y) :
    Fits s X (p.mul q) (x*y) := by
  intro h
  have h' := h
  simp only [ok,Triple.mul,Packed.plus,times,Bool.and_eq_true] at h'
  have h₁ : p.ok = true := by
    simp only [ok,Bool.and_eq_true]
    exact ⟨⟨h'.1.1.1.1,h'.1.2.2.1.1⟩,h'.2.2.1.1⟩
  have h₂ : q.ok = true := by
    simp only [ok,Bool.and_eq_true]
    exact ⟨⟨h'.1.1.1.2,h'.1.2.1.1.2⟩,h'.2.1.1.1.2⟩
  have hv (q : Packed) : Gives X q (val X q) := fun _ => rfl
  have H := Bool.and_eq_true_iff.mp h
  have H' := Bool.and_eq_true_iff.mp H.1
  change s.Has (x*y) (val X (times p.top q.top))
    (val X (Packed.plus (times p.top q.mid) (times p.mid q.top)))
    (val X (Packed.plus (Packed.plus (times p.top q.low) (times p.mid q.mid)) (times p.low q.top)))
  rw [((hv p.top).mul (hv q.top)) H'.1,
    (((hv p.top).mul (hv q.mid)).add ((hv p.mid).mul (hv q.top))) H'.2,
    ((((hv p.top).mul (hv q.low)).add ((hv p.mid).mul (hv q.mid))).add
      ((hv p.low).mul (hv q.top))) H.2]
  exact (hp h₁).mul hk (hq h₂)

theorem Fits.pow (hk : w.o u.k = w.o u.z) (hp : Fits s X p x) (n : ℕ) :
    Fits s X (p.power n) (x^n) := by
  induction n with
  | zero => simpa only [power,pow_zero,Int.cast_one] using num_fits s X hk 1
  | succ n ih =>
    cases n with
    | zero => simpa only [power,zero_add,pow_one] using hp
    | succ j =>
      rw [power,pow_succ x (j+1)]
      exact ih.mul hk hp

end Triple

end

end QS.ClockCurve.Curve.Slice
