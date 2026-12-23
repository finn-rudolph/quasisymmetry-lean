module

public import QS.Proofs.PlaceSpinLiftInput
public import QS.Data.PlaceSpinLift
public import QS.Data.ClockDiskInputRow42

/-! The projection of 120 C₄₂. Here Q,C,M are already multiplied by 3,24,12. The last two
subtractions with the multipliers in `QS.Data.PlaceSpinLift` remove weights six and five. The
proof of the remaining bound is the closed check in DropVerify. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Drop

open Cert Face Rows PressureInput PressureRowModel PressureQuartic Quartic

noncomputable section

def modes : List ℕ := [19,20,21,22,23,24,40,41]

def trim (P : CPoly) : CPoly :=
  P.filter fun t => modes.all fun j => Nat.beq (digit t.2 j) 0

def cs := consts4 ++ [44,45,46,47]
def next (p : CPoly) := redP (derivD 0 0 rates4 p)

def canDiff (p : CPoly) :=
  compsOk p rates4 0 && RowLift.suppOk (cs ++ rates4.map Prod.fst) 48 (orAll p)

/-- Sum of products with successive derivatives. -/
def linear : List CPoly → CPoly → CPoly
  | [], _ => []
  | a :: as, p => addP (mulP a p) (linear as (next p))

/-- No derivative is taken after the last multiplier. Q⁽⁵⁾ includes
T₇, and the shifted rates are specified only through D T₆. -/
def ready : List CPoly → CPoly → Bool
  | [], _ => true
  | a :: as, p => noCarry (orAll a) (orAll p) && (as.isEmpty || canDiff p) && ready as (next p)

def qs := [multQ0,multQ1,multQ2,multQ3,multQ4,multQ5]
def cc := [multC0,multC1,multC2,multC3]
def ms := [multM0,multM1,multM2]

def lowerRows :=
  addP (addP (linear qs (trim rowQ)) (linear cc (trim rowC))) (linear ms (trim cleanM))

def residual : CPoly :=
  redP (trim row42 ++ negP lowerRows ++ negP (shiftP 2 0 band))

end
end QS.PressurePlace.LiftJet.Spin.Drop
