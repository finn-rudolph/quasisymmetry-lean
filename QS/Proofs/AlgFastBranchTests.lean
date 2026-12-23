module

public import QS.Proofs.AlgFastBranchFilter
import QS.Lib.CertSum

/-! Finite checks only. Remove the required leading terms, including
the highest derivative pivots. The remainder is second order at F.
The unaltered angular input includes the correction for free profiles. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Tests

open Cert RowLift Symbols Symbols.Form

noncomputable section

def weight : ℕ → ℕ
  | 0 | 4 | 5 | 12 => 1
  | 6 | 13 => 2
  | 7 | 14 => 3
  | 8 | 15 => 4
  | _ => 0

def vanish : ℕ → ℕ
  | 1 | 4 | 12 | 13 | 14 => 1
  | _ => 0

def Q : Form :=
  let k := v 0
  let x := v 4
  let p := v 5
  let w := v 6
  let t := v 12
  add (add (mul k.sq (sub (scale 2 w) (scale 6 (mul x p))))
    (add (scale (-4) (mul (mul x p) (add p.sq w)))
      (add (scale (-16) (mul p.sq w)) (scale 8 w.sq))))
    (scale 8 (add (mul p (v 7)) (mul t (v 14))))

def C : Form :=
  let k := v 0
  let p := v 5
  let w := v 6
  let u := v 7
  let t := v 12
  let r := v 13
  let s := v 14
  let profile := add (scale 12 (v 35)) (mul (v 3) (add (scale 12 (v 27)) (scale 6 (v 37))))
  let pivot := scale 24 (sub (mul t (v 8)) (mul p (v 15)))
  let kpart := mul k.sq (add (scale 48 (mul t (add p.sq w)))
    (sub (scale 12 (mul p r)) (scale 6 s)))
  let tpart := mul t (add (scale (-192) (mul p.sq w))
    (scale 144 (add w.sq (mul p u))))
  let rpart := mul r (add (scale (-48) (mul p w)) (scale 24 u))
  let spart := mul s (add (scale (-48) p.sq) (scale (-24) w))
  let last := mul profile (add (mul k.sq w) (add (scale (-8) (mul p.sq w))
    (scale 4 (add w.sq (mul p u)))))
  add (add (add pivot kpart) tpart) (add (add rpart spart) last)

def qRest := addP jet_Q2_0 (negP Q.poly)
def cRest := addP angularRow (negP C.poly)

def qSlots : List ℕ := [0,1,2,3,4,5,6,12,13,19,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38]
def cSlots : List ℕ := 7 :: 14 :: qSlots

theorem q_ok : Q.ok = true := by decide +kernel
theorem q_fits : Filtered.fits weight vanish 4 2 qRest = true := by decide +kernel
theorem q_slots : suppOk qSlots 39 (orAll qRest) = true := by decide +kernel

theorem c_ok : C.ok = true := by decide +kernel
theorem c_fits : Filtered.fits weight vanish 5 2 cRest = true := by decide +kernel
theorem c_slots : suppOk cSlots 39 (orAll cRest) = true := by decide +kernel

variable {A : Type} [CommRing A]

theorem split_q (x : ℕ → A) (h : eval x jet_Q2_0 = 0) : eval x qRest = -Form.value x Q := by
  rw [qRest,eval_addP,eval_negP,Form.sound Q x q_ok,h,zero_add]

theorem split_c (x : ℕ → A) (h : eval x angularRow = 0) : eval x cRest = -Form.value x C := by
  rw [cRest,eval_addP,eval_negP,Form.sound C x c_ok,h,zero_add]

end

end QS.ParticularAlg.Fast.Branch.Tests
