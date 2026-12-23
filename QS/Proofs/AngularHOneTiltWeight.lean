module

public import QS.Proofs.AngularHOneBands
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! The x-dependent part of the fourth magnetic weight.
Slot 19 vanishes at the particular solution. The factor coming from
the positive curvature square becomes Y(1-t²) in the signed chart. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Bands

open Cert RowLift PressurePlace Formula MTest

noncomputable section

def crossMap : ℕ → Formula
  | 5 => c 1
  | 19 => Face.zeroF
  | i => x i

def cross := Face.substitute crossMap 39 (upper 2 MTest.tilt)
def crossK := factor 0 1 cross.poly

def tiltExpr : Formula :=
  let X := x 4
  let L := x 6
  let T := sq (x 12)
  let U := mul (x 12) (x 13)
  let P := x 7
  let e := add (sc 4 (x 25)) (add (sc (-2) (x 27)) (x 37))
  let a := add (sc 106 (sq X)) (add (sc (-60) X) (c (-108)))
  let b := add (sc (-42) (mul X L)) (add (sc 100 L) (sc (-30) P))
  let g := add (sc 372 (mul X T)) (add (sc (-1236) T) (sc (-84) U))
  let d := add (sc (-26) (sq X)) (sc (-12) X)
  let f := add (sc 6 (mul X L)) (sc 72 L)
  let h := add (sc (-192) (mul X T)) (sc 72 U)
  add (add a (add b g)) (mul e (add d (add f h)))

def crossOK :=
  (upper 2 MTest.tilt).all (fun t => decide (t.2 < 256^39)) && cross.safe && tiltExpr.safe &&
    noCarry (orAll (x 0).poly) (orAll crossK) &&
    decide (cross.poly = addP tiltExpr.poly (mulP (x 0).poly crossK))

theorem cross_ok : crossOK = true := by decide +kernel

theorem onCross {A : Type} [CommRing A] (a : ℕ → A) (h5 : a 5 = 1) (h19 : a 19 = 0) :
    eval a (upper 2 MTest.tilt) = tiltExpr.val a + a 0*eval a crossK := by
  have h := cross_ok
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : (fun i => (crossMap i).val a) = a := by
    funext i
    unfold crossMap
    split
    · simp [val,h5]
    · simp [Face.zeroF,val,h19]
    rfl
  have ht := Face.val_substitute a crossMap h.1.1.1.1
  rw [e] at ht
  change cross.val a = _ at ht
  rw [← ht,← Formula.eval_poly a h.1.1.1.2,h.2,eval_addP,eval_mulP _ _ _ h.1.2,
    Formula.eval_poly _ h.1.1.2,Formula.eval_poly _ (e := x 0) (by decide)]
  rfl

end
end QS.ParticularAlg.Fast.Branch.Bands
