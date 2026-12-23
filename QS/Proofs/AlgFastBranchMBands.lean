module

public import QS.Proofs.AlgFastBranchMTests
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Polar factorization in the two leading bands. The two
constituents of the fifth band share the same norm factor,
even before solving the radial row. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.MTest

open Cert RowLift PressurePlace Formula

noncomputable section

def sub (p q : Formula) := add p (mul (c (-1)) q)
def sq (p : Formula) := mul p p
def sc (n : ℤ) (p : Formula) := mul (c n) p

def polarMap : ℕ → Formula
  | 5 => c 1
  | 6 => sub (x 5) (mul (x 6) (x 12))
  | 7 => sub (x 7) (mul (x 8) (x 12))
  | 8 => sub (x 13) (mul (x 14) (x 12))
  | 13 => add (mul (x 5) (x 12)) (x 6)
  | 14 => add (mul (x 7) (x 12)) (x 8)
  | 15 => add (mul (x 13) (x 12)) (x 14)
  | i => x i

def sixth : Formula :=
  let a := x 5
  let b := x 6
  let f := x 7
  let h := x 8
  let v := x 12
  let r := x 13
  let o := x 14
  let z := x 4
  let A := add (sc (-336) (mul a (add (sq a) (sq b))))
    (add (mul (sq a) (add (sc (-144) (sq z)) (add (sc (-464) z) (c 1200))))
      (mul (sq b) (add (sc (-144) (sq z)) (add (sc 40 z) (c 144)))))
  let B := add (mul a (add (add (mul f (add (sc 72 z) (c (-672)))) (sc 48 r))
      (add (sc (-180) (mul z (sq z))) (add (sc (-308) (sq z)) (add (sc 568 z) (c 576))))))
    (mul b (add (mul h (add (sc 72 z) (c 48))) (sc 48 o)))
  let C := add (sc 48 (add (sq f) (sq h)))
    (mul f (add (sc (-180) (sq z)) (add (sc (-32) z) (c 240))))
  let D := add (sc (-180) (mul z (sq z))) (add (sc 196 (sq z)) (add (sc 120 z) (c (-384))))
  let U := add (sc 2256 (sq a)) (add (mul a (add (sc (-1056) z) (c (-3648))))
    (add (sc 1680 (sq b)) (add (sc 1488 f)
      (add (sc (-252) (sq z)) (add (sc (-984) z) (c 384))))))
  let V := add (mul b (add (sc 336 (add (sq a) (sq b)))
      (add (mul a (add (sc 504 z) (c (-480)))) (add (sc 384 f)
      (add (sc (-36) (sq z)) (add (sc (-1128) z) (c (-864))))))))
    (mul h (add (sc 336 a) (add (sc (-144) z) (c (-768)))))
  add (add (add A B) (add C D)) (mul v (add V (mul v (add U (sc 96 (mul b v))))))

def fiveExpr (ell : Formula) : Formula :=
  let a := x 5
  let b := x 6
  let f := x 7
  let h := x 8
  let v := x 12
  let z := x 4
  let profile := mul (x 3) (add (sc 192 (x 27)) (sc 96 (x 37)))
  let A := mul profile (add (sc 2 (add (sq a) (add (sq b) f)))
    (add (sc (-1) (mul a z)) (add (sc (-4) a) (sc (-1) z))))
  let B := add (sc 1632 (sq a)) (add (sc 1440 (sq b))
    (add (mul a (add (sc (-1344) z) (c (-4032)))) (add (sc 1344 f)
      (add (sc (-624) (sq z)) (add (sc (-1392) z) (c 768))))))
  let C := add (mul b (add (sc 192 (add a (sq v))) (add (sc (-48) (sq z))
    (add (sc (-240) z) (c (-192)))))) (mul h (add (sc (-48) z) (c (-288))))
  let D := add (mul b (add (add (sc (-504) a) (sc 24 f))
    (add (sc (-2136) (sq v)) (add (sc (-1092) (sq z)) (add (sc 2248 z) (c 336))))))
    (mul h (add (sc (-24) a) (add (sc (-432) z) (c 1344))))
  let E := add (add (sc (-2792) (sq a)) (sc (-2288) (sq b)))
    (add (mul a (add (sc (-584) z) (c 11320))) (add (sc (-1520) f)
    (add (sc 204 (sq z)) (add (sc 6448 z) (add (c (-5448)) (sc (-2232) (sq v)))))))
  add (add (mul v A) (mul (x 35) (add (mul v B) C)))
    (mul (mul ell (x 2)) (add D (mul v E)))

def fifth := fiveExpr (sq (x 1))

def withNorm (p : Formula) := mul (add (c 1) (sq (x 12))) p

def bandOK (n : ℕ) (q : Formula) :=
  Face.check polarMap 39 (band n) (withNorm q)

theorem five_ok : bandOK 5 fifth = true := by decide +kernel
theorem six_ok : bandOK 6 sixth = true := by decide +kernel

end

end QS.ParticularAlg.Fast.Branch.MTest
