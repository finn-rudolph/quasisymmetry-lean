module

public import QS.Lib.ClockOrdinaryPoleSigned
import Mathlib.Tactic.Ring

/-! Read the two signed equations directly. K = k²/(P T) here,
and S is q/T. In the first comparison K=0, S=1. In the second K=1. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Signed

open Slice.Lift (asPacked embed)
open UnitPlace (goodRow useRow)

def slot (x a : Form) (i : ℕ) :=
  if i < 2 then Form.num 1 else if i < 4 then Form.v i else if i = 4 then x else
  if i < 12 then Form.times (Form.plus (Form.num 1) x) (Code.jump Code.b Code.b (i-5)) else
  if i < 19 then Form.times Code.Y (Code.jump a Code.b (i-12)) else
  if i < 40 then Form.v i else Form.times Code.Y (Code.jump a Code.b (i-40))

def signedRow (l : CPoly) := (useRow true l).terms

def valid (l : CPoly) (d : Degree) :=
  goodRow true l && (signedRow l).all (guard d)

def check (l : CPoly) (d : Degree) (x a r goal : Form) :=
  let v := asPacked (top d (slot x a) r (signedRow l))
  let w := asPacked goal
  valid l d && Packed.check (v.plus v) (w.plus w)

namespace Row

open Form
open Code (b a)

def x := Code.X
def s := Code.Y
def k := Code.R
def j := v 39
def p := Form.plus (num 1) x

def q := sum [
  times k (sum [prod [num 2,b,p],times Code.d (sq x),prod [num (-6),x,p]]),
  prod [num (-4),s,p,sum [times (num (-2)) (sq a),prod [num (-6),a,b],prod [num 5,a,x],
    times (num 4) a,times (num (-4)) (sq b),prod [num 5,b,x],times (num 4) b,
    times (num 2) (sq x),times (num 2) x]]]

def col := sum [
  prod [num (-6),j,p,k,sum [times (num (-2)) (sq b),prod [num 9,b,x],times (num 10) b,
    prod [num 3,Code.d,sq x],times (num (-14)) (sq x),times (num (-6)) x,num 8]],
  prod [num 12,j,s,p,sum [times (num (-2)) (cube a),prod [num (-8),sq a,b],
    prod [num (-17),sq a,x],times (num (-12)) (sq a),prod [num (-2),a,sq b],
    prod [num (-37),a,b,x],prod [num (-32),a,b],prod [num 21,a,sq x],prod [num 42,a,x],
    times (num 16) a,times (num 12) (cube b),prod [num 6,sq b,x],times (num (-4)) (sq b),
    prod [num 45,b,sq x],prod [num 56,b,x],times (num 16) b,times (num 18) (cube x),
    times (num 26) (sq x),times (num 8) x]]]

def checks := check jet_Q2_0 (0,3,1) x a k q && check jet_C_0 (0,4,1) x a k col

end Row

variable {v : Place} {s : Frame} {X : ℕ → ℂ} {p a r f : Form}
  {l : CPoly} {u : Curve} {j : ℂ} {d : Degree}

theorem Input.checked
    (h : Input v s (UnitPlace.values u j (UnitPlace.component u j)) X (slot p a) r)
    (hj : j^2 = -1) (hc : check l d p a r f = true) (he : eval (jetVars u.d u.s) l = 0) :
    f.val X = 0 := by
  obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp hg
  have hh := h.face hg
  have hv := UnitPlace.valid (u := u) (j := j) (fun _ => hj) hb he
  change eval (UnitPlace.values u j (UnitPlace.component u j)) (signedRow l) = 0 at hv
  have ht := ((embed X _).add (embed X _)).checked ((embed X _).add (embed X _)) hc
  rw [← two_mul,← two_mul] at ht
  rw [hv,zero_div,mul_left_cancel₀ two_ne_zero ht] at hh
  exact hh.eq (Near.zero.mpr (Or.inl rfl))

end Signed
end

end QS.ClockCurve.Curve.OrdinaryPole
