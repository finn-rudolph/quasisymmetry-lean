module

public import QS.Lib.ClockEndBalanceIntegerLift
public import QS.Lib.ActiveClockFieldRewrite
public import QS.Lib.ClockDiskInputScale
import Mathlib.Tactic.Ring

/-!
# Integer jets of a scaled disk row

Each input is represented by its coefficients as checked polynomials.
Truncation comes from the requested coefficient, so a monomial carrying
a power of the chart parameter needs fewer input coefficients. This
works also for the bounded chart after taking out the common factor h.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.IntegerJet

open ActiveClock Packed Cert PressurePlace.DiskWeight LaurentSeries

noncomputable section

abbrev Coeffs := ℕ → Packed

/-- All the arithmetic guards are retained in each requested coefficient. -/
structure Fits {u : Curve} {w : EndPlace u} {m d : ℕ} (J : IntegerJet w m d)
    (X : ℕ → ℂ) (p : Coeffs) (x : Ser) : Prop where
  good : J.Good x
  get : ∀ j ≤ d, Gives X (p j) (J.coeff j x)

namespace Coeffs

def zeroP : Packed := raw []

def scalar (a : Packed) : Coeffs
  | 0 => a
  | _+1 => zeroP

def zero : Coeffs := fun _ => zeroP

def add (p q : Coeffs) : Coeffs := fun j => Packed.plus (p j) (q j)

def byConst (a : Packed) (q : Coeffs) : Coeffs := fun j => times a (q j)

def conv (p q : Coeffs) (j : ℕ) : ℕ → Packed
  | 0 => zeroP
  | i+1 => Packed.plus (conv p q j i) (times (p i) (q (j-i)))

def mul (p q : Coeffs) : Coeffs := fun j => conv p q j (j+1)

def power (p : Coeffs) : ℕ → Coeffs
  | 0 => scalar (const 1)
  | 1 => p
  | j+2 => mul (power p (j+1)) p

/-- D = P (−m H ∂/∂H) at H = 1/k^m. -/
def deriv (m : ℕ) (speed p : Coeffs) : Coeffs :=
  mul (fun i => if i = 0 then zeroP else times (const (-(m:ℤ)*i)) (p i)) speed

/-- Move a known power outside the coefficient multiplication. -/
def shift (r : ℕ) (p : Coeffs) : Coeffs :=
  fun j => if r ≤ j then p (j-r) else zeroP

def mon (p : ℕ → Coeffs) (q : ℕ) : ℕ → Coeffs
  | 0 => scalar (const 1)
  | i+1 =>
    if Nat.beq (digit q i) 0 then mon p q i
    else mul (mon p q i) (power (p i) (digit q i))

def term (p : ℕ → Coeffs) (r : ℕ → ℕ) (b : ℕ) (a : ℤ × ℕ) : Coeffs :=
  shift (r a.2) (byConst (const a.1) (mon p a.2 b))

def row (p : ℕ → Coeffs) (r : ℕ → ℕ) (b : ℕ) (l : CPoly) : Coeffs :=
  fun j => collect (l.map fun a => term p r b a j)

def within (b : ℕ) (l : CPoly) := l.all fun a => Nat.blt a.2 (256^b)

variable {u : Curve} {w : EndPlace u} {m d : ℕ} {J : IntegerJet w m d}
  {X : ℕ → ℂ} {p q : Coeffs} {x y : Ser}

theorem nil_gives (X : ℕ → ℂ) : Gives X zeroP 0 := fun _ => eval_nil X

theorem scalar_fits (J : IntegerJet w m d) {a : Packed} {v : ℂ} (ha : Gives X a v) :
    Fits J X (scalar a) (c v) := by
  refine ⟨J.fixed v,fun j _ => ?_⟩
  rw [J.constant]
  cases j with
  | zero => exact ha
  | succ j => exact nil_gives X

theorem zero_fits (J : IntegerJet w m d) (X : ℕ → ℂ) : Fits J X zero 0 := by
  refine ⟨by simpa using J.fixed 0,fun j _ => ?_⟩
  rw [J.high (Higher.zero _ _)]
  exact nil_gives X

theorem conv_gives {a b : ℕ → ℂ} {j : ℕ}
    (hp : ∀ i ≤ j, Gives X (p i) (a i)) (hq : ∀ i ≤ j, Gives X (q i) (b i)) :
    Gives X (mul p q j) (∑ i ∈ Finset.range (j+1), a i * b (j-i)) := by
  suffices hh : ∀ k ≤ j+1, Gives X (conv p q j k) (∑ i ∈ Finset.range k, a i * b (j-i)) from
    hh _ le_rfl
  intro k
  induction k with
  | zero => intro _; rw [Finset.range_zero, Finset.sum_empty]; exact nil_gives X
  | succ k ih =>
    intro hk
    rw [conv,Finset.sum_range_succ]
    exact (ih (by omega)).add ((hp k (by omega)).mul (hq _ (by omega)))

end Coeffs

namespace Fits

open Coeffs

variable {u : Curve} {w : EndPlace u} {m d : ℕ} {J : IntegerJet w m d}
  {X : ℕ → ℂ} {p q : Coeffs} {x y : Ser}

theorem add (hp : Fits J X p x) (hq : Fits J X q y) : Fits J X (Coeffs.add p q) (x+y) :=
  ⟨hp.good.add hq.good,fun j hj => by rw [J.add]; exact (hp.get j hj).add (hq.get j hj)⟩

theorem mul (hp : Fits J X p x) (hq : Fits J X q y) : Fits J X (Coeffs.mul p q) (x*y) := by
  refine ⟨hp.good.mul hq.good,fun j hj => ?_⟩
  rw [J.product hj hp.good hq.good]
  exact conv_gives (a := fun i => J.coeff i x) (b := fun i => J.coeff i y)
    (fun i hi => hp.get i (hi.trans hj)) (fun i hi => hq.get i (hi.trans hj))

theorem byConst {a : Packed} {v : ℂ} (hp : Fits J X p x) (ha : Gives X a v) :
    Fits J X (Coeffs.byConst a p) (c v*x) :=
  ⟨(J.fixed _).mul hp.good,fun j hj => by rw [J.mul_c]; exact ha.mul (hp.get j hj)⟩

theorem one (J : IntegerJet w m d) (X : ℕ → ℂ) : Fits J X (scalar (const 1)) 1 := by
  simpa only [Int.cast_one,map_one] using scalar_fits J (num X 1)

theorem power (hp : Fits J X p x) (n : ℕ) : Fits J X (Coeffs.power p n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one J X
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; exact hp
    | succ k => rw [pow_succ]; exact ih.mul hp

theorem deriv (hp : Fits J X p x) (he : x ∈ u.E) (hq : Fits J X q u.P) :
    Fits J X (Coeffs.deriv m q p) (derivative ℂ x) := by
  refine ⟨hp.good.D he hq.good,fun j hj => ?_⟩
  rw [J.coeff_D hj hp.good he hq.good]
  refine conv_gives (a := fun i => -(m:ℂ)*i*J.coeff i x) (b := fun i => J.coeff i u.P)
    (fun i hi => ?_) (fun i hi => hq.get i (hi.trans hj))
  split
  · subst i; simp only [Nat.cast_zero,mul_zero,zero_mul]; exact nil_gives X
  simpa only [Int.cast_mul,Int.cast_neg,Int.cast_natCast] using
    (num X (-(m:ℤ)*i)).mul (hp.get i (hi.trans hj))

theorem shift (hp : Fits J X p x) (r : ℕ) : Fits J X (Coeffs.shift r p) (J.H^r*x) := by
  refine ⟨(J.good_H.pow r).mul hp.good,fun j hj => ?_⟩
  rw [J.product hj (J.good_H.pow r) hp.good]
  simp only [J.pow_coeff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_range,
    Nat.lt_succ_iff]
  unfold Coeffs.shift
  split
  · exact hp.get _ (by omega)
  · exact nil_gives X

end Fits

end

end QS.ClockCurve.Curve.IntegerJet
