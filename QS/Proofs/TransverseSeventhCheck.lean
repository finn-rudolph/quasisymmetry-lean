module

public import QS.Proofs.TransverseCenterBridge
import QS.Lib.CertSum

/-! The finite comparison for the signed p chart for `TransverseKernelRigidity` and
`ParticularAlgebraicity`. Read the corrected V row at 360 times its original scale. Its first
two variables are K and r. In the pressure polynomial they stand for k and 1/k. Only even
powers of k occur. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Seventh

open Cert PressurePlace PressurePlace.Face PressurePlace.Formula
open ParticularAlg.Fast.Branch.Signed.NRow

noncomputable section

/-- At c = ℓ = 0 the only nonzero multipliers in the projected sums occur
at weight seven, with no inverse curvature and either K or a jet pair. -/
def top (pair : Bool) (m : ℕ) :=
  Nat.beq (degree m) 7 && Nat.beq (digit m 1) 0 && (pair || Nat.blt 0 (digit m 0))

/-- The two oscillator coordinates are 1. Keep b₂₀, c₃₀, c₂₁. In the
paired row slot 19 is the sign, in the ordinary row it is zero.
We restore curvature as K to the half exponent separately. -/
def pilot (pair : Bool) : ℕ → Formula
  | 0 | 1 | 2 | 3 => c 1
  | 19 => if pair then x 19 else zeroF
  | i => if i < 19 ∨ i = 25 ∨ i = 28 ∨ i = 29 then x i else zeroF

def project (pair : Bool) (m : ℕ) : Formula :=
  mul (power (x 0) (digit m 0 / 2)) (substituteM (pilot pair) m 48)

def image (pair : Bool) (p : CPoly) : CPoly :=
  sumAll ((p.filter (fun t => top pair t.2)).map (fun e =>
    shiftP e.1 0 (project pair e.2).poly))

def supported (pair : Bool) (p : CPoly) : Bool :=
  p.all fun e => !top pair e.2 || (Nat.blt e.2 (256^48) && (project pair e.2).safe)

def cart := image false ordinary
def iso := image true paired

/-- Subtract the ordinary projected terms first. The remaining terms of
weight above five with no K have to be collected after the change of jets. -/
def difference (p : CPoly) := addP p (negP cart)
def regular (p : CPoly) := (difference p).filter (fun t => !high t.2)
def special (p : CPoly) := (difference p).filter (fun t => high t.2)
def error (p : CPoly) := addP (both (special p)) (negP iso)

/-- V uses K, so one additional degree for every factor of slot zero.
The upper bounds are strict on the differences. -/
def lowerWeights (p : CPoly) : Bool :=
  (regular p).all (fun t =>
    bif Nat.beq (digit t.2 0) 0 then Nat.ble (degree t.2) 5
    else Nat.ble (degree t.2 + digit t.2 0) 6) &&
  checkSign (special p) && bothCheck (special p) &&
  (error p).all (fun t => Nat.beq (digit t.2 0) 0 && Nat.ble (degree t.2) 6 &&
    Nat.blt 0 (plusCount t.2) && Nat.blt 0 (minusCount t.2))

theorem support : (supported false ordinary && supported true paired) = true := by
  decide +kernel

end
end QS.RankTransverse.V.Fast.Angle.Seventh
