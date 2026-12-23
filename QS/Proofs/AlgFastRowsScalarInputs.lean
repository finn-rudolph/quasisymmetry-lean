module

public import QS.Proofs.AlgFastRowsChecks

/-! The residual of each displayed pivot is supported entirely
on the indicated list of scalar parameters. The M equation at
order four avoids any use of the third coefficient of N. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open Cert ActiveClock Packed RowLift

noncomputable section

def supported (ks : List ℕ) (q : Packed) :=
  q.ok && suppOk ks 128 (orAll q.terms)

def profiles : List ℕ := [0,1,3,6,8,25,26,27,28,29,30,31,32,33,34,35,36,37,38]

def spinR := minus (atRow 3 cr) (times (atRow 2 qr) (scale 18 (v 4)))
def spinPivot := scale 4096 (plus (scale (-48) (v 53))
    (times (v 4) (plus (scale 72 (sq (v 1))) (scale 48 (sq (v 6))))))

def spinTest := supported profiles
  (minus ((kill s5 spinR).subst 39 (Packed.neg energy)) spinPivot)

def scalarX := supported (39::profiles)
  (minus (kill s5 (atRow 3 rr)) (scale (-2) (v 42)))

def momentZ := minus (times (atRow 4 mr) (const 2)) (times (atRow 3 qr) (const 3))

def momentTest := supported (4::39::42::profiles)
  (minus (kill s5 momentZ) (scale (4096*480) (times (v 1) (v 40))))

def scalarV := supported (4::39::40::42::profiles)
  (minus (kill s5 (atRow 3 qr)) (scale (4096*16) (v 43)))

def spinH := supported (4::39::40::42::43::53::profiles)
  (minus (kill s5 (atRow 4 cr)) (scale (4096*24) (quad 56 3 1)))

def scalarTests := spinTest && scalarX && momentTest && scalarV && spinH

end

end QS.ParticularAlg.Fast.Rows.Code.Low
