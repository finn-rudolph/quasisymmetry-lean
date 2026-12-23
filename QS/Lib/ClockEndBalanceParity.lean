module

public import QS.Lib.ClockEndBalanceGridFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two spin factors at the first even variation

An even variable has a residue and a variation at scale f.e. An
odd one is only known to leading order relative to e. Two odd
factors together have a known variation since e²/f.e has a residue.
This avoids imposing any bound on the next spin coefficient.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Parity

open ActiveClock Slice Packed Cert

noncomputable section

structure Tag where
  odd : Bool
  body : Slice.Pair

def factor := Slice.Lift.asPacked (.v 51)

def Tag.mul (p q : Tag) : Tag :=
  if p.odd && q.odd then
    ⟨false,⟨⟨[],p.body.ok && q.body.ok⟩,times (times p.body.hi q.body.hi) factor⟩⟩
  else ⟨p.odd || q.odd,p.body.mul q.body⟩

def numTag (n : ℤ) : Tag := ⟨false,Pair.numP n⟩

def Tag.pow (p : Tag) : ℕ → Tag
  | 0 => numTag 1
  | 1 => p
  | i+2 => (p.pow (i+1)).mul p

def Tag.unpack (p : Tag) : Slice.Pair :=
  if p.odd then ⟨⟨[],false⟩,Pair.zeroP⟩ else p.body

def monomial (p : ℕ → Tag) (m : ℕ) : ℕ → Tag
  | 0 => numTag 1
  | n+1 =>
    if Nat.beq (digit m n) 0 then monomial p m n
    else (monomial p m n).mul ((p n).pow (digit m n))

def term (p : ℕ → Tag) (g : ℕ → ℤ) (d : ℤ) (a : ℤ × ℕ) :=
  if Cap.total g a.2 39 = d then (Pair.numP a.1).mul (monomial p a.2 39).unpack else Pair.zero

def reduce (p : ℕ → Tag) (g : ℕ → ℤ) (d : ℤ) : CPoly → Slice.Pair
  | [] => Pair.zero
  | a :: l => (term p g d a).add (reduce p g d l)

variable {u : Curve} {w : EndPlace u}

structure Frame (f : Grid w) (e : Ser) (X : ℕ → ℂ) : Prop where
  nz : e ≠ 0
  early : w.o f.e < -w.o u.k
  gain : AtValue w (e^2/f.e) (X 51)

def Fits (f : Grid w) (e : Ser) (X : ℕ → ℂ) (p : Tag) (x : Ser) : Prop :=
  if p.odd then p.body.ok = true → AtValue w (x/e) (val X p.body.hi)
  else Pair.Fits f.window X p.body x

variable {f : Grid w} {e x y : Ser} {X : ℕ → ℂ} {p q : Tag}

theorem Fits.mul (hp : Fits f e X p x) (hq : Fits f e X q y) (h : Frame f e X) :
    Fits f e X (p.mul q) (x*y) := by
  have hv (q : Packed) : Gives X q (val X q) := fun _ => rfl
  have hh {p q : Slice.Pair} (he : (p.mul q).ok = true) :
      p.ok = true ∧ q.ok = true ∧ (times p.hi q.hi).ok = true := by
    have he' := he
    simp only [Pair.ok,Pair.mul,Packed.plus,times,Bool.and_eq_true] at he'
    exact ⟨Bool.and_eq_true_iff.mpr ⟨he'.1.1.1,he'.2.2.1.1⟩,
      Bool.and_eq_true_iff.mpr ⟨he'.1.1.2,he'.2.1.1.2⟩,(Bool.and_eq_true_iff.mp he).1⟩
  cases h₁ : p.odd <;> cases h₂ : q.odd <;>
    simp only [Fits,Tag.mul,h₁,h₂,Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or,
      Bool.false_eq_true,ite_false,ite_true] at hp hq ⊢
  · exact hp.mul f.pole hq
  · intro ho
    obtain ⟨hx,hy,hm⟩ := hh ho
    have he : f.Has x _ _ := hp hx
    change AtValue w _ (val X (times p.body.hi q.body.hi))
    rw [((hv _).mul (hv _)) hm,mul_div_assoc]
    exact he.val.mul (hq hy)
  · intro ho
    obtain ⟨hx,hy,hm⟩ := hh ho
    have he : f.Has y _ _ := hq hy
    change AtValue w _ (val X (times p.body.hi q.body.hi))
    rw [((hv _).mul (hv _)) hm,← div_mul_eq_mul_div]
    exact (hp hx).mul he.val
  · intro ho
    obtain ⟨hab,hm⟩ := Bool.and_eq_true_iff.mp ho
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hab
    change f.Has _ (val X Pair.zeroP) (val X (times (times p.body.hi q.body.hi) factor))
    have hf : Gives X factor (X 51) := Slice.Lift.embed X (.v 51)
    rw [Pair.val_zero,(((hv _).mul (hv _)).mul hf) hm]
    apply f.lift
    convert ((hp hx).mul (hq hy)).mul h.gain using 1
    have hn := h.nz
    field_simp

theorem Fits.pow (hp : Fits f e X p x) (h : Frame f e X) (n : ℕ) :
    Fits f e X (p.pow n) (x^n) := by
  induction n with
  | zero => simpa only [Tag.pow,pow_zero,Int.cast_one] using
      (show Fits f e X (numTag 1) ((1:ℤ):Ser) from Pair.fits_num f.window X 1)
  | succ n ih =>
    cases n with
    | zero => simpa only [Tag.pow,zero_add,pow_one] using hp
    | succ j =>
      rw [Tag.pow,pow_succ x (j+1)]
      exact ih.mul hp h

theorem Fits.unpack (hp : Fits f e X p x) : Pair.Fits f.window X p.unpack x := by
  cases h₁ : p.odd
  · simpa only [Fits,Tag.unpack,h₁,Bool.false_eq_true,ite_false] using hp
  rw [Tag.unpack,if_pos h₁]
  intro he
  contradiction

end

end QS.ClockCurve.Curve.Parity
