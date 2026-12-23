module

public import QS.Lib.ClockUnitPlaceJets
public import QS.Lib.ClockCurveExclusionJetCode
public import QS.Lib.ClockCurveExclusionLiftData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Weight arithmetic for an ordinary place. The three entries record powers
of the derivative scale and the two component scales. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Cert Slice Packed

structure Grade where
  d : ℤ
  p : ℤ
  q : ℤ
  deriving DecidableEq

namespace Grade

def plain (d : ℤ) : Grade := ⟨d,0,0⟩
def add (g h : Grade) : Grade := ⟨g.d+h.d,g.p+h.p,g.q+h.q⟩
def sub (g h : Grade) : Grade := ⟨g.d-h.d,g.p-h.p,g.q-h.q⟩
def times (g : Grade) (n : ℕ) : Grade := ⟨n*g.d,n*g.p,n*g.q⟩

end Grade

/-- Only three independent changes of scale are necessary, also when
the signed component has an intermediate (ramified) pole exponent. -/
structure Scales where
  t : Ser
  p : Ser
  q : Ser
  nt : t ≠ 0
  np : p ≠ 0
  nq : q ≠ 0

namespace Scales

variable (l : Scales)

def atG (g : Grade) := l.t ^ g.d * l.p ^ g.p * l.q ^ g.q

theorem plain (d : ℤ) : l.atG (.plain d) = l.t ^ d := by simp [atG,Grade.plain]

theorem add (g h : Grade) : l.atG (g.add h) = l.atG g * l.atG h := by
  simp only [atG,Grade.add,zpow_add₀ l.nt,zpow_add₀ l.np,zpow_add₀ l.nq]
  ring

theorem times (g : Grade) (n : ℕ) : l.atG (g.times n) = l.atG g ^ n := by
  simp only [atG,Grade.times,zpow_mul',zpow_natCast,mul_pow]

theorem diff (g h : Grade) : l.atG h * l.atG (g.sub h) = l.atG g := by
  rw [← l.add]
  simp [Grade.add,Grade.sub]

end Scales

structure Weights where
  p : Grade
  y : Grade

namespace Weights

def wt (r : Weights) (i : ℕ) : Grade :=
  if i = 4 then r.p else
  if 5 ≤ i ∧ i < 12 then r.p.add (.plain (i-5:ℕ)) else
  if 12 ≤ i ∧ i < 19 then r.y.add (.plain (i-12:ℕ)) else
  if 40 ≤ i then r.y.add (.plain (i-40:ℕ)) else .plain 0

def deg (r : Weights) (m : ℕ) : ℕ → Grade
  | 0 => .plain 0
  | i+1 => if Nat.beq (digit m i) 0 then deg r m i
    else (deg r m i).add ((r.wt i).times (digit m i))

end Weights

/-- A single interpretation handles leading values and both kinds of
first correction. In a fractional correction the weight just below the
maximum does not contribute. -/
structure Window where
  l : Scales
  allow : Grade → Bool
  keep : Bool
  rel : Ser → ℂ → ℂ → Prop
  fixed : ∀ a, rel (c a) a 0
  add : ∀ {x y a b d e}, rel x a b → rel y d e → rel (x+y) (a+d) (b+e)
  mul : ∀ {x y a b d e}, rel x a b → rel y d e → rel (x*y) (a*d) (a*e+b*d)
  unique : ∀ {a b}, rel 0 a b → a = 0 ∧ b = 0
  lower : ∀ {x a b g}, rel x a b → allow g = true → g ≠ Grade.plain 0 →
    rel (x*l.atG g) 0 (if keep = true ∧ g = Grade.plain 1 then a else 0)

def Fits (w : Window) (X : ℕ → ℂ) (p : Pair) (x : Ser) : Prop :=
  p.ok = true → w.rel x (val X p.hi) (val X p.lo)

variable {w : Window} {X : ℕ → ℂ} {p q : Pair}

namespace Fits

theorem num (w : Window) (X : ℕ → ℂ) (a : ℤ) :
    Fits w X (Pair.numP a) (a : Ser) := by
  intro _
  change w.rel (a:Ser) (val X (const a)) (val X Pair.zeroP)
  rw [Packed.num X a rfl,Pair.val_zero,← map_intCast c]
  exact w.fixed _

theorem zero (w : Window) (X : ℕ → ℂ) : Fits w X Pair.zero 0 := by
  intro _
  change w.rel 0 (val X Pair.zeroP) (val X Pair.zeroP)
  rw [Pair.val_zero]
  simpa only [map_zero] using w.fixed 0

theorem add (hp : Fits w X p x) (hq : Fits w X q y) : Fits w X (p.add q) (x+y) := by
  intro h
  change (p.hi.ok && q.hi.ok && (p.lo.ok && q.lo.ok)) = true at h
  simp only [Bool.and_eq_true] at h
  have h₁ : p.ok = true := Bool.and_eq_true_iff.mpr ⟨h.1.1,h.2.1⟩
  have h₂ : q.ok = true := Bool.and_eq_true_iff.mpr ⟨h.1.2,h.2.2⟩
  simp only [Pair.add,val,Packed.plus,eval_addP]
  exact w.add (hp h₁) (hq h₂)

theorem mul (hp : Fits w X p x) (hq : Fits w X q y) : Fits w X (p.mul q) (x*y) := by
  intro h
  have h' := h
  simp only [Pair.ok,Pair.mul,Packed.plus,Packed.times,Bool.and_eq_true] at h'
  have h₁ : p.ok = true := Bool.and_eq_true_iff.mpr ⟨h'.1.1.1,h'.2.2.1.1⟩
  have h₂ : q.ok = true := Bool.and_eq_true_iff.mpr ⟨h'.1.1.2,h'.2.1.1.2⟩
  have hv (r : Packed) : Gives X r (val X r) := fun _ => rfl
  have H := Bool.and_eq_true_iff.mp h
  change w.rel (x*y) (val X (Packed.times p.hi q.hi))
    (val X (Packed.plus (Packed.times p.hi q.lo) (Packed.times p.lo q.hi)))
  rw [((hv p.hi).mul (hv q.hi)) H.1,
    (((hv p.hi).mul (hv q.lo)).add ((hv p.lo).mul (hv q.hi))) H.2]
  exact w.mul (hp h₁) (hq h₂)

theorem pow (hp : Fits w X p x) (n : ℕ) : Fits w X (p.powP n) (x^n) := by
  induction n with
  | zero => simpa only [Pair.powP,pow_zero,Int.cast_one] using num w X 1
  | succ n ih =>
    cases n with
    | zero => simpa only [Pair.powP,zero_add,pow_one] using hp
    | succ j =>
      rw [Pair.powP,pow_succ x (j+1)]
      exact ih.mul hp

end Fits

def test (f : Grade → Bool) (R : Weights) (d : Grade) (a : ℤ × ℕ) : Bool :=
  Nat.blt a.2 (256^47) && f (d.sub (R.deg a.2 47))

def part (keep : Bool) (P : ℕ → Pair) (R : Weights) (d : Grade) (a : ℤ × ℕ) : Pair :=
  let g := d.sub (R.deg a.2 47)
  if g = Grade.plain 0 then (Pair.numP a.1).mul (mon P a.2 47)
  else if keep = true ∧ g = Grade.plain 1 then ((Pair.numP a.1).mul (mon P a.2 47)).down
  else Pair.zero

def readRow (keep : Bool) (P : ℕ → Pair) (R : Weights) (d : Grade) : CPoly → Pair
  | [] => Pair.zero
  | a :: l => (part keep P R d a).add (readRow keep P R d l)

def Input (w : Window) (X : ℕ → ℂ) (P : ℕ → Pair) (R : Weights) (Y : ℕ → Ser) :=
  ∀ i < 47, w.rel (Y i * w.l.atG (R.wt i)) (val X (P i).hi) (val X (P i).lo)

private theorem short (x : ℕ → Ser) {m : ℕ} (hm : m < 256^47) :
    mono x m = ∏ i ∈ Finset.range 47, x i ^ digit m i := by
  rw [mono_eq_prod x (le_max_right 47 m)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
  intro i _ hi
  have hi' : 47 ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hh : m < 256^i := hm.trans_le (Nat.pow_le_pow_right (by decide) hi')
  simp only [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]

namespace Input

variable {P : ℕ → Pair} {R : Weights} {Y : ℕ → Ser} {d : Grade}
  (h : Input w X P R Y)
include h

theorem monomial {m : ℕ} (hm : m < 256^47) : Fits w X (mon P m 47)
    (mono Y m * w.l.atG (R.deg m 47)) ∧ ∃ a b, w.rel (mono Y m * w.l.atG (R.deg m 47)) a b := by
  rw [short Y hm]
  suffices hh : ∀ n ≤ 47, Fits w X (mon P m n)
      ((∏ i ∈ Finset.range n, Y i ^ digit m i) * w.l.atG (R.deg m n)) ∧
      ∃ a b, w.rel ((∏ i ∈ Finset.range n, Y i ^ digit m i) * w.l.atG (R.deg m n)) a b
      from hh _ le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Finset.range_zero,Finset.prod_empty,Weights.deg,Scales.plain,zpow_zero,mul_one,mon]
    exact ⟨by simpa only [Int.cast_one] using Fits.num w X 1,1,0,
      by simpa only [map_one] using w.fixed 1⟩
  | succ i ih =>
    intro hi
    rw [Finset.prod_range_succ,Weights.deg,mon]
    split
    · rename_i he
      simp only [Nat.eq_of_beq_eq_true he,pow_zero,mul_one]
      exact ih (Nat.le_of_succ_le hi)
    obtain ⟨hf,a,b,hab⟩ := ih (Nat.le_of_succ_le hi)
    have hg : Fits w X (P i) (Y i * w.l.atG (R.wt i)) := fun _ => h i hi
    have hex (n : ℕ) : ∃ a b, w.rel ((Y i * w.l.atG (R.wt i))^n) a b := by
      induction n with
      | zero => rw [pow_zero]; exact ⟨1,0,by simpa only [map_one] using w.fixed 1⟩
      | succ n ih =>
        obtain ⟨_,_,hh⟩ := ih
        rw [pow_succ]
        exact ⟨_,_,w.mul hh (h i hi)⟩
    obtain ⟨_,_,hz⟩ := hex (digit m i)
    rw [w.l.add,w.l.times,mul_mul_mul_comm,← mul_pow]
    exact ⟨hf.mul (hg.pow _),_,_,w.mul hab hz⟩

theorem term {a : ℤ × ℕ} (ht : test w.allow R d a = true) :
    Fits w X (part w.keep P R d a) ((a.1 : Ser)*mono Y a.2*w.l.atG d) := by
  obtain ⟨hm,hg⟩ := Bool.and_eq_true_iff.mp ht
  have hm' : a.2 < 256^47 := by simpa only [Nat.blt_eq] using hm
  obtain ⟨hf,b,e,hb⟩ := h.monomial hm'
  have hu := (Fits.num w X a.1).mul hf
  have hv := w.mul (w.fixed (a.1:ℂ)) hb
  rw [map_intCast] at hv
  let g := d.sub (R.deg a.2 47)
  have he : (a.1:Ser)*mono Y a.2*w.l.atG d =
      ((a.1:Ser)*(mono Y a.2*w.l.atG (R.deg a.2 47)))*w.l.atG g := by
    simp only [g,mul_assoc,w.l.diff]
  rw [he,part]
  split
  · rename_i h₀
    rw [show g = .plain 0 from h₀,w.l.plain,zpow_zero,mul_one]
    exact hu
  next h₀ =>
    split
    · rename_i h₁
      intro hk
      have hh := Bool.and_eq_true_iff.mp hk
      have hl := w.lower (hu (Bool.and_eq_true_iff.mpr ⟨hh.2,hh.1⟩)) hg h₀
      rw [ite_eq_left h₁] at hl
      exact hl
    · rename_i h₁
      intro _
      have hl := w.lower hv hg h₀
      rw [ite_eq_right h₁] at hl
      exact hl

theorem row {l : CPoly} (ht : l.all (test w.allow R d) = true) :
    Fits w X (readRow w.keep P R d l) (eval Y l * w.l.atG d) := by
  induction l with
  | nil =>
    rw [readRow,eval_nil,zero_mul]
    exact Fits.zero _ _
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    rw [readRow,eval_cons,add_mul]
    exact (h.term ha).add (ih hb)

end Input

end

end QS.ClockCurve.Curve.UnitPlace
