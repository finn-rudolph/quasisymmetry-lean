module

public import QS.Proofs.AngularHOneBands
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Specialize normalized Q, C and inverse-curvature M weights to
p=1, p'=-2, p''=8, T=v, T'=-2v, T''=8v with v²=-1.
Polynomial division by 1+v² takes just two quotient terms here. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Bands

open Cert RowLift PressurePlace Formula

noncomputable section

def tiltMap : ℕ → Formula
  | 5 => c 1
  | 6 => c (-2)
  | 7 => c 8
  | 13 => MTest.sc (-2) (x 12)
  | 14 => MTest.sc 8 (x 12)
  | i => x i

def norm := add (c 1) (MTest.sq (x 12))
def res := add (MTest.sq (x 35)) (MTest.sc 3 (mul (x 12) (x 26)))
def qr := MTest.sc 4 (mul (x 4) res)
def sr := MTest.sc (-60) (mul (MTest.sub (mul (x 12) (MTest.sq (x 35))) (MTest.sc 3 (x 26)))
  (add (MTest.sq (x 4)) (MTest.sc (-2) (x 4))))
def mr := mul (mul (x 4) res) (add (MTest.sc 180 (MTest.sq (x 4)))
  (add (MTest.sc (-232) (x 4)) (c 288)))

def quot (p : CPoly) :=
  let v := MTest.factor 12 2 p
  addP v (negP (MTest.factor 12 2 v))

def residual (p : CPoly) (r : Formula) :=
  let v := Face.substitute tiltMap 39 p
  p.all (fun t => decide (t.2 < 256^39)) && v.safe && r.safe &&
    noCarry (orAll norm.poly) (orAll (quot v.poly)) &&
    decide (v.poly = addP r.poly (mulP norm.poly (quot v.poly)))

theorem q_res : residual (upper 1 q) qr = true := by decide +kernel
theorem spin_res : residual (upper 2 spin) sr = true := by decide +kernel
theorem inv_res : residual (upper 3 MTest.inv) mr = true := by decide +kernel

theorem onTilt {A : Type} [CommRing A] (a : ℕ → A) {p : CPoly} {r : Formula}
    (h : residual p r = true) (hv : a 12 ^ 2 = -1) :
    eval (fun i => (tiltMap i).val a) p = r.val a := by
  simp only [residual,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← Face.val_substitute a tiltMap h.1.1.1.1,← Formula.eval_poly a h.1.1.1.2]
  have e : eval a norm.poly = 0 := by
    rw [Formula.eval_poly a (e := norm) (by decide +kernel)]
    simp only [norm,MTest.sq,val,Int.cast_one,← pow_two,hv,add_neg_cancel]
  let v := Face.substitute tiltMap 39 p
  calc
    eval a v.poly = eval a (addP r.poly (mulP norm.poly (quot v.poly))) := congrArg (eval a) h.2
    _ = _ := by
      rw [eval_addP,eval_mulP _ _ _ h.1.2,e,zero_mul,add_zero,Formula.eval_poly _ h.1.1.2]

end
end QS.ParticularAlg.Fast.Branch.Bands
