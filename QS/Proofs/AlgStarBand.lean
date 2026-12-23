module

public import QS.Proofs.AlgStarM
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Recover the mixed correction omitted when xY vanishes.
MTest.tilt is the coefficient after removing one factor of X.
Only its weight-three component survives on c=ℓ=0. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open Cert Symbols Symbols.Form

noncomputable section

def top := Weight.top Tests.weight 3 MTest.tilt
def rest := addP MTest.tilt (negP top)

def hForm : Form :=
  let d := Symbols.profile
  let B := sub (Form.v 25) (Form.v 27)
  add (add (scale 48 (mul (Form.v 3) (Form.v 32))) (add (scale 13 d.sq) (scale 72 (mul d B))))
    (add (sub (scale 288 B.sq) (add (scale 53 d) (scale 144 B)))
      (add (scale 144 (sub (sub (Form.v 30) (Form.v 28)) (Form.v 26).sq)) (num 58)))

/-- Four times the leading mixed band, with j₂ at slot 32. -/
def mixedBand : Form :=
  let d := Symbols.profile
  let x := Form.v 4
  let p := Form.v 5
  let t := Form.v 12
  let P := add (mul (add (num 54) (scale 26 d)) (mul x.sq p))
    (mul (sub (scale 12 d) (num 84)) (mul x p.sq))
  let Q := add (mul (sub (num (-30)) (scale 6 d)) (mul x (Form.v 6)))
    (mul (sub (scale 192 d) (num 12)) (mul x t.sq))
  let L := add (scale (-108) (mul p.sq p)) (mul (sub (num 244) (scale 72 d)) (mul p (Form.v 6)))
  let G := add (add (scale (-1236) (mul p t.sq)) (scale (-30) (Form.v 7)))
    (mul (sub (num 60) (scale 72 d)) (mul t (Form.v 13)))
  let H := sub (add (add (scale (-3) d.sq) (scale 75 d)) (scale 3 hForm)) (num 102)
  add (scale 4 (add (add P Q) (add L G)))
    (mul (add (mul H x) (mul (sub (num 48) (scale 72 d)) p)) (Form.v 0).sq)

/-- Terms killed by the zero first mode and the reciprocal frequency law. -/
def discarded : Form :=
  let x := Form.v 4
  let b := Form.v 3
  let n := mul (Form.v 2) b
  let A := add (scale 2 (mul (mul x (Form.v 5)) (Form.v 12)))
    (add (mul x (Form.v 13)) (sub (scale 4 (mul (Form.v 5) (Form.v 13))) (scale 2 (Form.v 14))))
  let B := mul (mul (sub n (num 1)) (add (scale 3 n) (num 4))) (mul (mul (Form.v 0).sq x) (Form.v 32))
  mul b (add (scale 24 (mul (Form.v 19) A)) (scale 48 B))

theorem low_ok : MTest.ok 2 rest = true := by decide +kernel
theorem hom : MTest.homogeneous 3 top = true := by decide +kernel
theorem bound : top.all (fun e => decide (e.2 < 256^39)) = true := by decide +kernel
theorem band_ok : (add mixedBand discarded).checks (mulP [(4,0)] top) = true := by decide +kernel

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
