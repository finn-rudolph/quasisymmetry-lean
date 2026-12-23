module

public import QS.Proofs.PlaceZeroSignedFaces
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The C₄₂ check uses the two half-signed variables R and q. In the actual
row, slots 42 and 43 are the seventh derivatives of p and Y. In the
signed chart we store k¹⁵D⁷R and k¹⁰D⁷q in slots 20 and 21, freed
by particularity. This gives them weight zero in the existing chart. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Quartic

open scoped LaurentSeries WithZero
open Cert Rows Face

noncomputable section

open Formula

def plug (σ : ℕ → Formula) : Formula → Formula
  | c z => c z
  | Formula.x i => σ i
  | add a b => add (plug σ a) (plug σ b)
  | mul a b => mul (plug σ a) (plug σ b)

def special (i : ℕ) :=
  if i = 26 ∨ i = 35 ∨ i = 40 ∨ i = 41 then zeroF
  else if i = 37 then add (mul (c 2) (x 27)) (mul (c (-4)) (x 25)) else x i

def lowProject (i : ℕ) := plug (move (-1)) (plug signedVar (special i))

def put7 {E : Type*} (z : ℕ → E) (p Y : E) (i : ℕ) :=
  if i = 42 then p else if i = 43 then Y else z i

def scaled {E : Type*} (z : ℕ → E) (r q : E) (i : ℕ) :=
  if i = 20 then r else if i = 21 then q else z i

def R7 := mul (power (x 1) 15) (x 20)
def Q7 := mul (power (x 1) 10) (x 21)

def project := put7 lowProject (add R7 Q7) (mul (x 19) (add Q7 (mul (c (-1)) R7)))

def validE (P : CPoly) :=
  P.all (fun t => decide (t.2 < 256 ^ 48)) && (substitute project 48 P).safe

def movedE (P : CPoly) := reduce (substitute project 48 P).poly

def weightE := wt (-1) 1 2 1 (-4)
def neutral := wt 0 0 0 0 0
def nominalBase := model (mul (c 4) (x 4)) (x 4) (x 12)
  (mul (c (-2)) jn) (mul (c (-1)) jn) (mul (c 4) jn)

def nominal := scaled nominalBase
  (jetF (mul (c (-2)) jn) (mul (c (-1)) jn) (x 4) 7)
  (jetF (mul (c (-2)) jn) (mul (c 4) jn) (x 12) 7)

def answer (N : ℕ) :=
  mul (mul (c (-21 * (N : ℤ))) (mul (x 4) (power (x 2) 4)))
    (add (mul (c 12984) (mul (x 12) (x 2))) (mul (c 43) (x 19)))

def initialE (N : ℕ) (P : CPoly) :=
  sparseCheck nominal (shiftP 5 0 (top weightE neutral 9 0 P)) (answer N)

def checkE (P : CPoly) : Bool :=
  validE P && good weightE neutral 9 0 (movedE P) && initialE 120 (movedE P)

end

end QS.PressurePlace.SignedZero.Quartic
