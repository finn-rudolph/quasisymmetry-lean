module

public import QS.Proofs.AlgFastRowsGuard

/-! Comparisons at orders two through four. Each vanishing list
is accumulated only after proving the preceding identities. Slots
39 to 47 are (X₂,Z,U₂,X₃,V₃,R,X₄,V₄,H), with log derivatives
nine places apart. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open Cert ActiveClock Packed RowLift

noncomputable section

def lin (j : ℕ) (a : ℤ) := plus (scale a (v j)) (v (j+9))

def quad (j : ℕ) (a b : ℤ) := plus (scale a (lin j b)) (lin (j+9) b)

def cubic (j : ℕ) (a b c : ℤ) := plus (scale a (quad j b c)) (quad (j+9) b c)

def s0 : List ℕ := [2]
def s1 := s0 ++ trail 48 ++ trail 41
def s2 := s1 ++ trail 58 ++ trail 51
def s3 := s2 ++ trail 61 ++ trail 62 ++ trail 63
def s4 := s3 ++ trail 73
def s5 := s4 ++ trail 49 ++ trail 52 ++ trail 54 ++ trail 64

def deriv1 (zs : List ℕ) (i : ℕ) (q : Packed) := kill zs (dot (kill zs (atRow i q)))
def deriv2 (zs : List ℕ) (i : ℕ) (q : Packed) := kill zs (dot (deriv1 zs i q))

def energy := plus (sq (v 1)) (sq (v 6))

def r2Test := check (kill s0 (atRow 2 rr)) (scale (-1) (plus energy (lin 39 1)))
def c2Test := check (kill s0 (atRow 2 cr)) (scale (4096*24) (cubic 41 1 (-1) (-2)))
def q2Test := check (deriv1 s1 2 qr) (scale (4096*8) (lin 58 1))
def r3Test := check (deriv1 s1 3 rr) (scale (-1) (lin 51 2))
def q3Test := check (deriv2 s2 3 qr) (scale (4096*8) (quad 61 2 1))
def c3Test := check (deriv1 s2 3 cr) (scale (4096*24) (quad 62 2 (-1)))
def r4Test := check (deriv2 s2 4 rr) (scale (-1) (lin 63 3))
def q4Test := check (deriv2 s3 4 qr)
  (scale (4096*8) (plus (scale 6 (sq (v 49))) (quad 64 3 2)))
def q3Once := check (deriv1 (s2 ++ trail 49) 3 qr) (scale (4096*8) (quad 52 2 1))
def r4Once := check (deriv1 (s2 ++ trail 49) 4 rr) (scale (-1) (lin 54 3))

theorem ricChecks : (r2Test && r3Test && r4Test && r4Once) = true := by decide +kernel
theorem qChecks : (q2Test && q3Test && q4Test && q3Once) = true := by decide +kernel
theorem cChecks : (c2Test && c3Test) = true := by decide +kernel

end

end QS.ParticularAlg.Fast.Rows.Code.Low
