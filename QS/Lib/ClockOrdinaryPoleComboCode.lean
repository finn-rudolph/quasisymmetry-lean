module

public import QS.Lib.ClockOrdinaryPoleSignedCode
import Mathlib.Tactic.Ring

/-! With X=b and q scaled by k²/P, use N − 4(b−2)M on
the leading terms. This eliminates the free first harmonic. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Signed.Combo

open Form
open Code (b d)
open Slice.Lift (asPacked embed)

def a := Form.plus (num 2) (times (num (-1)) b)
def p := slot b a
def m := top (-2,5,1) p (num 1) (signedRow Code.lowM)
def n := top (0,6,1) p (num 1) (signedRow jet_N_0)
def lhs := Form.plus n (prod [num 4,a,m])

def g := prod [num 2,Form.plus (num 1) b,Code.Y]
def b4 := sq (sq b)
def b5 := times b4 b

def rhs := sum [
  times Code.d (sum [times (num (-2040)) b5,times (num (-4386)) b4,times (num (-1424)) (cube b),
    times (num 592) (sq b)]),
  times g (sum [times (num (-85488)) b5,times (num (-64248)) b4,times (num 24992) (cube b),
    times (num (-1088)) (sq b),times (num (-6400)) b,num 6144]),
  times (num 7680) b5,times (num 25320) b4,times (num 22184) (cube b),
  times (num 3712) (sq b),times (num 704) b,num 1536]

def checks := valid Code.lowM (-2,5,1) && valid jet_N_0 (0,6,1) &&
  Packed.check ((asPacked lhs).plus (asPacked lhs)) ((asPacked rhs).plus (asPacked rhs))

theorem eq (Z : ℕ → ℂ) (hc : checks = true) : lhs.val Z = rhs.val Z := by
  have ha := embed Z lhs
  have hb := embed Z rhs
  have hh := (ha.add ha).checked (hb.add hb) (Bool.and_eq_true_iff.mp hc).2
  rw [← two_mul,← two_mul] at hh
  exact mul_left_cancel₀ two_ne_zero hh

end Signed.Combo
end

end QS.ClockCurve.Curve.OrdinaryPole
