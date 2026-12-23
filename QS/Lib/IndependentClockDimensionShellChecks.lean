module

public import QS.Lib.IndependentClockDimensionShellGrade
public import QS.Lib.IndependentClockDimensionChecks

/-! Compute the top terms from the original rows. The norm guard is needed once on L and DL, twice
on B and three times on Z M. Every coefficient comparison uses the packed evaluator. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar Pole.Formula Term

noncomputable section

def p := v 5
def lab := v 44
def radial := add [times x (plus p a),mul [c 4,p,a]]
def angular := add [mul [c (-5),sq x,t],mul [c (-5),sq x,b],mul [c (-9),x,p,b],
  mul [c (-13),x,t,a],mul [c (-12),x,a,b],mul [c (-5),x,s],mul [c (-20),p,a,b],
  mul [c (-4),p,s],mul [c 4,t,sq b]]
def tangent := add [times (sq x) (plus p a),mul [x,p,a],mul [c (-1),x,t,b],
  mul [c (-2),x,sq a],times x lab,mul [c (-4),p,sq a],mul [c 4,p,lab],mul [c (-4),t,a,b]]

def offset (i : ℕ) (f : Term) := plus (times (c 2) (v i)) (times (c (-1)) f)

def verify (q : Packed) (k d : ℕ) (is : List ℕ) (f : Term) :=
  ((List.range (k+1)).all fun j => (lower q j).ok) &&
    Shell.test (lower q k) d is && Packed.check (leading (lower q k) d) (pack f)

structure Verified (q : Packed) (k d : ℕ) (is : List ℕ) (f : Term) : Prop where
  ok : ∀ j ≤ k, (lower q j).ok = true
  test : Shell.test (lower q k) d is = true
  check : Packed.check (leading (lower q k) d) (pack f) = true

theorem verified {q : Packed} {k d : ℕ} {is : List ℕ} {f : Term}
    (h : verify q k d is f = true) : Verified q k d is f := by
  simp only [verify,Bool.and_eq_true] at h
  exact ⟨fun j hj => List.all_eq_true.mp h.1.1 _ (List.mem_range.mpr (by omega)),h.1.2,h.2⟩

theorem radial_ok : Verified L 1 2 ratesState (times (c 12) radial) :=
  verified (by decide +kernel)

theorem angular_ok : Verified B 2 3 ratesState (times (c 288) angular) :=
  verified (by decide +kernel)

theorem tangent_ok : Verified DL 1 3 pivotState (times (c 12) tangent) :=
  verified (by decide +kernel)

def scalar := Packed.times M (Packed.v 43)

def cubic := mul [c (-45),sq x,x,plus p a]
def quadratic := times (sq x) (add [times (c 32) (sq p),mul [c (-98),p,a],
  times (c (-42)) (sq t),mul [c (-26),t,b],times (c 20) (sq a),times (c (-14)) (sq b)])
def mixed := times x (add [mul [c 40,sq p,p],mul [c 72,sq p,a],mul [c (-40),p,sq t],
  mul [c (-156),p,t,b],mul [c (-80),p,sq a],mul [c (-20),p,sq b],mul [c (-52),sq t,a],
  mul [c 12,t,a,b],mul [c (-24),t,s],mul [c (-32),sq a,a],mul [c (-32),a,sq b],
  mul [c (-8),b,s]])
def base := add [times (c (-64)) (sq (sq p)),mul [c 176,sq p,p,a],mul [c 64,sq p,sq t],
  mul [c (-144),sq p,t,b],mul [c (-16),sq p,sq b],mul [c (-112),p,sq t,a],
  mul [c (-208),p,t,a,b],mul [c (-128),p,t,s],mul [c (-8),p,sq a,a],mul [c 8,p,a,sq b],
  mul [c (-8),p,b,s],mul [c 16,sq t,t,b],mul [c 128,sq t,sq a],mul [c 32,sq t,sq b],
  mul [c 88,t,sq a,b],mul [c 56,t,a,s],mul [c 8,t,sq b,b],times (c 32) (sq (sq a)),
  times (c 8) (sq s)]

def quartic := add [cubic,quadratic,mixed,base]

def factorL := add [
  times (c 6912) (plus (times (c 2) lab) radial),times (c (-51840)) (sq x),
  mul [c (-9216),x,p],mul [c 20736,x,a],times (c 69120) (sq p),
  mul [c (-193536),p,a],times (c 428544) (sq t),mul [c 110592,t,b],
  times (c (-41472)) (sq a),times (c 13824) (sq b),
  mul [c 6912,a,plus x (times (c 4) p)]]

def reduced := times (sq (v 1)) (add [times (c 3456) quartic,times factorL (offset 44 radial),
  mul [c 13824,b,offset 45 angular],mul [c 13824,a,offset 46 tangent]])

end
end QS.IndependentClock.Shell
