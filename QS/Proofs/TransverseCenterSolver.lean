module

public import QS.Proofs.AlgStarField
public import QS.Lib.AlgStarJet

/-! A direct six-slot calculation for the right secondary site. The trial state has indeterminates
X,Y,V,d,h in that order. Here Y and V are the normalized second and sixth slots. Use the
series operations in `AlgStarJet`. No table of intermediate coefficients is needed. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.Cert QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries

noncomputable section

/-- Clear all denominators by scaling the rate-one parameter. -/
def γ : ℕ := 6720

def variableAt (i : ℕ) : CPoly := [(1,Nat.pow 256 i)]

def factor (n : ℕ) : CPoly := [(Int.ofNat (Nat.pow γ n), Nat.div n 2)]

def start : ℕ → QS.PressurePlace.SeriesJet.Jet
  | 0 => const 0
  | 1 | 2 => const 1
  | 3 => const 3
  | 4 => const (-6)
  | 5 => const (-4)
  | 6 => fun n => Value.raw (bif Nat.beq n 0 then variableAt 3 else [])
  | _ => fun n => Value.raw (bif Nat.beq n 0 then variableAt 4 else [])

def times (z : ℤ) := shiftP z 0

def divide (k : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r =>
    (Int.ediv t.1 (Int.ofNat k),t.2) :: r) p

def first (i : ℕ) : CPoly :=
  let X := factor 2
  let Y := mulP X (variableAt 1)
  let A := addP (divide 4 Y) (negP X)
  let B := addP (times 6 X) (times (-11) (divide 4 Y))
  let S := addP (times 9 Y) (times (-21) X)
  args X [] A B S Y [] [] i

abbrev Family := ℕ → QS.PressurePlace.SeriesJet.Jet

/-- Solve first x,t, then a,y, then b,s. At n=6 use V in place
of the angular equation. Only n=4,6,8,10,12 use this formula. -/
def solve (old : Family) (n i : ℕ) : CPoly :=
  let src := fun j => divide 32 (SeriesJet.subst old (velocity j) n).poly
  let slow := Nat.sub n 2
  let fast := Nat.sub n 6
  let X := divide slow (src 0)
  let T := bif Nat.beq n 6 then mulP (factor 6) (variableAt 2)
    else bif Nat.blt n 6 then [] else divide fast (src 1)
  let A := divide (Nat.mul slow (Nat.add n 2)) (addP (times (Int.ofNat n) (src 2))
    (addP (divide 2 (src 5)) (times (Int.neg (Int.ofNat (Nat.mul 2 slow))) X)))
  let Y := divide n (addP (src 5) (times 8 (addP X A)))
  let U := addP (src 3) (addP (times 9 T) (times (-3) A))
  let Z := addP (src 4) (addP (times 2 X) (addP (times (-15) T)
    (addP (times 11 A) (negP (divide 2 Y)))))
  let B := divide (Nat.mul slow slow) (addP (times (Int.ofNat (Nat.add n 1)) U) Z)
  let S := addP (times (Int.sub (Int.ofNat n) (Int.ofNat 5)) B) (negP U)
  args X T A B S Y [] [] i

def extend (old : Family) (n : ℕ) : Family := fun i m =>
  bif Nat.beq m n then Value.raw (bif Nat.beq n 2 then first i else solve old n i) else old i m

def expand : ℕ → Family :=
  Nat.rec start fun k old => extend old (Nat.mul 2 (Nat.succ k))

def state := expand 6
def modelM := SeriesJet.subst state rForm
def modelN := SeriesJet.subst state nForm
def rate := SeriesJet.subst state mRate

def all (p : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun i r => r && p i)

def fields (n : ℕ) : Bool :=
  all (fun i => (SeriesJet.subst state (velocity i) n).equal
    (scale 32 (SeriesJet.euler (state i)) n)) 6

def test (f : Formula) (n : ℕ) : Value :=
  (Value.raw (factor n)).mul (Value.raw f.poly)

def right3 : Formula :=
  let y := Formula.x 1
  let d := Formula.x 3
  let l := Formula.add (sc 64 y) (Formula.c (-116))
  Formula.add (Formula.mul l d) (Formula.add (Formula.c (-1191))
    (Formula.mul y (Formula.add (Formula.c 1984)
      (Formula.mul y (Formula.add (Formula.c (-1100)) (sc 204 y))))))

section Targets

open Formula

def line (z : ℤ) (p : Formula) := Formula.add (c z) (Formula.mul (x 1) p)

def right4 : Formula :=
  let v := x 2
  let d := x 3
  let a := line 96612 (line (-198583) (line 151772 (line (-50996) (c 6324))))
  let b := line (-1152) (c 576)
  let e := line 7576 (line (-6756) (c 1360))
  Formula.add a (Formula.add (Formula.mul b v)
    (Formula.mul d (Formula.add e (sc (-128) d))))

def right5 : Formula :=
  let v := x 2
  let d := x 3
  let a := line 6562644 (line (-15895987) (line 15233084
    (line (-7192100) (line 1668412 (c (-152328))))))
  let b := line (-108288) (line 83520 (c (-10368)))
  let e := line 294856 (line (-311964) (line 87480 (c (-6032))))
  let g := line (-23776) (c 8576)
  Formula.add a (Formula.add (Formula.mul b v) (Formula.mul d
    (Formula.add (Formula.add e (sc 14976 v)) (Formula.mul g d))))

def right6 : Formula :=
  let v := x 2
  let d := x 3
  let a := line 11705157612 (line (-30628963353) (line 32379638108
    (line (-17369504080) (line 4852434724 (line (-637806624) (c 27121968))))))
  let b := line (-289474560) (line 165261312 (line 68921856 (c (-35527680))))
  let w := line 136811520 (c (-54180864))
  let e := line (-1041787452) (line 2451962256
    (line (-2069424544) (line 721723856 (c (-87814320)))))
  let g := line (-139730960) (line 97970128 (c (-16041728)))
  Formula.add a (Formula.add (Formula.mul b v) (Formula.mul d
    (Formula.add (Formula.add e (Formula.mul w v))
      (Formula.mul d (Formula.add g (sc 802816 d))))))

end Targets

def weighted (z : ℤ) (a : Value) := (Value.const z).mul a

/-- Subtract the corrected M slot. The term in [2]rate times [10]M
retains the undetermined resonant value of the pressure. -/
def last := (modelN 12).add ((weighted (-8) (modelM 12)).add
  (weighted 4 ((rate 2).mul (modelM 10))))

def coord (j k : ℕ) := (Value.raw (factor j)).mul (Value.raw (variableAt k))

def anchors : Bool :=
  (state 0 2).equal (Value.raw (factor 2)) &&
  (state 5 2).equal (coord 2 1) && (state 1 6).equal (coord 6 2) &&
  (modelM 2).equal (Value.const 0)

def outputs : Bool :=
  (modelM 6).equal (weighted 4 (test right3 6)) &&
  (weighted 3 (modelN 8)).equal (weighted 32 (test right4 8)) &&
  (weighted 3 (modelN 10)).equal (weighted 4 (test right5 10)) &&
  (weighted 360 last).equal (test right6 12)

def check := all fields 13 && anchors && outputs

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
