module

public import QS.Lib.ClockLeadingMatchCode

/-! The two readings of the same adjusted row. At bounded spin keep
the first pair at weight two even when its residue is zero. At fast
spin this pair is absent. The second pair is absent in both cases.
Both cubic pairs have weight four. -/

@[expose] public section

namespace QS.ClockCurve.Curve.LeadingMatch

open ActiveClock Cert RowLift Slice.Lift Cap.Boundary Rates PressurePlace.DiskWeight

noncomputable section

def weights (fast : Bool) : Powers :=
  ⟨if fast then 1 else 0, if fast then 0 else 2, 0, 4, 4, 0⟩

def safe (fast : Bool) (d : ℕ) (p : Packed) :=
  p.ok && p.terms.all fun a =>
    Nat.blt a.2 (256^48) && Nat.ble (mass (weights fast) a.2) (d + digit a.2 1)

/-- The last four strengths have been displaced from their positions in the lower rows.
The two cubic sines have the same polarization on both signs. -/
def src (fast : Bool) (i : ℕ) :=
  let chart := if fast then Chart.fast else Chart.bounded
  if i = 21 ∨ i = 22 then nilSlot else
  if i < 39 then chart.src i else
  if i = 39 then Form.v 48 else
  if i = 40 then arc 3 Rates.U else
  if i = 41 then arc 3 Rates.V else
  if i = 42 then nilSlot else
  if i = 43 then chart.spin 7 else Form.v (i-13)

open Form

def plug (fast : Bool) (d : ℕ) : CPoly → Form
  | [] => nilSlot
  | a :: l =>
    if mass (weights fast) a.2 = d + digit a.2 1 then
      Form.plus (times (num a.1) (Cap.mon (src fast) a.2 48)) (plug fast d l)
    else plug fast d l

/-- Subtract 3is C₄₃ via the full reduced N row. The additional
multiple of M removes the cubic profile. -/
def combine (fast : Bool) :=
  sum [plug fast 4 adjusted.terms,prod [num (-1),Slice.Lift.J,Cap.Boundary.S,plug fast 4 jet_N_0],
    prod [Slice.Lift.n,sum [num (-9),times (num 4) (sq R),prod [num (-8),R,Cap.Boundary.S]],
      plug fast 2 jet_M_0]]

def target := prod [num 24,cube Slice.Lift.n,
  sum [Rates.U,prod [num (-3),Cap.Boundary.S,Rates.U],prod [num 9,Cap.Boundary.S,Rates.V],
    times (num (-9)) Rates.V,times (num (-15)) Cap.Boundary.A]]

def negA : Packed.Rule := ⟨1,[41,42],asPacked (neg Cap.Boundary.A)⟩
def zeroA : Packed.Rule := ⟨1,[42],Packed.raw []⟩
def spin : Packed.Rule := ⟨2,[44,44],asPacked (sum [num 4,prod [num (-9),R,Cap.Boundary.S]])⟩

/-- On the bounded chart reduce S² first. Even a term with S⁷ A
then needs at most one use of S A = −A. On the fast chart the
spin relation can produce S, so reduce S² after that relation. -/
def rules (fast : Bool) :=
  List.replicate 2 (prof (if fast then u₁ else u₀)) ++
  (if fast then List.replicate 3 zeroA ++ List.replicate 3 spin ++ List.replicate 8 Rates.sign
   else List.replicate 8 Rates.sign ++ [negA] ++ List.replicate 5 Stationary.halfA) ++
  elementary ++ elementary

/-- Apply the same valid relations to both sides. In particular A
vanishes on the fast chart, including in the target term −15A. -/
def test (fast : Bool) :=
  safe fast 4 adjusted && safe fast 4 (Packed.raw jet_N_0) && safe fast 2 (Packed.raw jet_M_0) &&
  Packed.check ((Packed.times (Packed.const 1152) (asPacked (combine fast))).rewriteAll (rules fast))
    ((asPacked (times (num 1152) target)).rewriteAll (rules fast))

end

end QS.ClockCurve.Curve.LeadingMatch
