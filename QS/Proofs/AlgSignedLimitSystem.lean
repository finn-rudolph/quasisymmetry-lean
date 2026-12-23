module

public import QS.Proofs.AlgSignedLimitJet
public import QS.Proofs.AlgSignedLimitPoly
public import QS.Proofs.AlgSignedLimitClock
import Mathlib.Tactic.Ring

/-! Differential equations remaining after the first specialization.
The forward rate w has the sign of Dp/(pr). Only in the faster chart
is the unmultiplied speed equation needed as well. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

variable {R : Type} [Field R] [Algebra ℂ R]

def radial (E : Derivation ℂ R R) (G : R) := E G / G
def accel (E : Derivation ℂ R R) (G : R) := E (E G) / G
def normed (K G : R) := G/K^2
def direction (K : R) (c : ℂ) := algebraMap ℂ R c/K^2
def Positive (g : R) := ∀ c : ℂ, g = algebraMap ℂ R c → 0 < c.re ∧ c.im = 0

def RowsAt (a b : R) (P S : ℕ → R) (g d Z : R) :=
  C a b (P 1) (P 2) (P 3) (S 1) (S 2) (S 3) g d Z = 0 ∧
  M a b (P 1) (P 2) (P 3) (S 1) (S 2) (S 3) g d Z = 0

def vel (E : Derivation ℂ R R) (a b : R) : Derivation ℂ R R := (a-b) • E

structure Equations (E : Derivation ℂ R R) (a b v w h j g d Z : R) : Prop where
  speed : Q a b w h j g d Z = 0
  rows : RowsAt a b (jets (vel E a b) v w) (jets (vel E a b) v ((a-b)*h-w)) g d Z

def extra (w h j g Z : R) :=
  (4*h*g+2)*w = (8*j-6*h+4)*g-4*Z+6

structure System (K : R) (E : Derivation ℂ R R) (o : R → ℚ)
    (G a b v w : R) (d c : ℂ) : Prop extends Clock K E o where
  nonzero : G ≠ 0
  positive : Positive (normed K G)
  law : Equations E a b v w (radial E G) (accel E G) (normed K G)
    (algebraMap ℂ R d) (direction K c)
  reg : a ≠ b → 4*E G+2*K^2 ≠ 0
  chart :
    (a = 1 ∧ v = w ∧ (1-b)*E b = b*(b-w)) ∨
    (a = 0 ∧ b = 1 ∧ v = 1 ∧
      extra w (radial E G) (accel E G) (normed K G) (direction K c))


end

end QS.ParticularAlg.ConicEnd
