module

public import QS.Lib.ParticularPlaceQThree
public import QS.Lib.PressureQuarticKeyDefs
public import QS.Data.PlaceProjection

/-! Unrestricted quartic row. We keep the terms shared with the degree-three and degree-four pressure
tables and store only the changes in QS.Data.PlaceProjection. All the
checks below and in the following modules compare *full* entries.
These checks do not assume `PilotRegime`.

The variables agree with ParticularPlaceInputs through index 38.
The quartic calculation adds five more slots for the unused fourth strength, two cubic
mode sines and two seventh derivatives. We append the displaced
strengths B₃₁, B₂₂, B₁₃, B₀₄. -/

@[expose] public section

namespace QS.PressurePlace.Quartic

open Cert PressureInput PressureQuartic Rows

noncomputable section

def params : PIns := { fullP with
  b := fun i j =>
    if i + j = 4 then (if j = 0 then var 39 else var (43 + j))
    else fullP.b i j }

def profiles : QIns := { quarticQ with
  P := params
  c4 := addP (shiftP 2 0 (mulP (var 32) (var 35))) (negP (var 38)) }

def inputs : Ins := { quarticIns with
  cs := consts4 ++ [44, 45, 46, 47]
  density := density4O 4 profiles
  longitudinal := longitudinal4O 4 profiles
  radial := radial4O profiles
  angular := angularO 3 params
  speed := speedO 4 params }

def pu3 := addO puxL (some (Change.pux_N, Change.pux_T))
def pv3 := addO pvxL (some (Change.pvx_N, Change.pvx_T))

def euler4 := mulO B (cstO 4 [(1, 0)]) (hcO 4 (addO (shiftUO pu3) (shiftVO pv3)))

def Y : TTab := ⟨fullShape3.N, fullShape3.L, subO fullShape3.T euler4⟩

def xl : TTab :=
  ⟨addO xlYT.N (some (Change.xl0_N, Change.xl0_T)),
    addO xlYT.L (some (Change.xl1_N, Change.xl1_T)),
    addO xlYT.T (some (Change.xl2_N, Change.xl2_T))⟩

def wy (c : ℕ) := addO (comp xl c) (mulO 4 inputs.speed (RO (comp Y c)))

def product (c i : ℕ) := coeffO i (4 - i) (mulO 4 (wy c) (comp xl c))

def productTable (c i : ℕ) := addO (paL c i) (match c, i with
  | 0, 0 => some (Change.pa00_N, Change.pa00_T)
  | 0, 1 => some (Change.pa01_N, Change.pa01_T)
  | 0, 2 => some (Change.pa02_N, Change.pa02_T)
  | 0, 3 => some (Change.pa03_N, Change.pa03_T)
  | 1, 0 => some (Change.pa10_N, Change.pa10_T)
  | 1, 1 => some (Change.pa11_N, Change.pa11_T)
  | 1, 2 => some (Change.pa12_N, Change.pa12_T)
  | 1, 3 => some (Change.pa13_N, Change.pa13_T)
  | 2, 0 => some (Change.pa20_N, Change.pa20_T)
  | 2, 1 => some (Change.pa21_N, Change.pa21_T)
  | 2, 2 => some (Change.pa22_N, Change.pa22_T)
  | 2, 3 => some (Change.pa23_N, Change.pa23_T)
  | _, _ => none)

def longKey (i : ℕ) :=
  mulR B inputs.k2i (subO (addO (addO (productTable 0 i) (productTable 1 i)) (productTable 2 i))
    (coeffO i (4 - i) (mulO 4 inputs.density inputs.longitudinal)))

def long4 := addO a4L (some (Change.a_N, Change.a_T))

def Z : TTab := ⟨addO fullShape3.N long4, Y.L, Y.T⟩

def minor (c : ℕ) : OTab :=
  match c with
  | 0 => subO (mulO 3 (XuO Z).L (XvO Z).T) (mulO 3 (XuO Z).T (XvO Z).L)
  | 1 => subO (mulO 3 (XuO Z).T (XvO Z).N) (mulO 3 (XuO Z).N (XvO Z).T)
  | _ => subO (mulO 3 (XuO Z).N (XvO Z).L) (mulO 3 (XuO Z).L (XvO Z).N)

def minorTable (c : ℕ) := addO (mnL c) (match c with
  | 0 => some (Change.mn0_N, Change.mn0_T)
  | 1 => some (Change.mn1_N, Change.mn1_T)
  | _ => some (Change.mn2_N, Change.mn2_T))

def detKey (i : ℕ) :=
  subO (addO (addO (coeffO i (3 - i) (mulO 3 (minorTable 0) xl.N))
    (coeffO i (3 - i) (mulO 3 (minorTable 1) xl.L)))
    (coeffO i (3 - i) (mulO 3 (minorTable 2) xl.T))) (coeffO i (3 - i) inputs.density)

def jacKey4 (i : ℕ) := mulR B inputs.k (scaleO (4 - i) (detKey i))

def jac4 := addO b4L (some (Change.b_N, Change.b_T))

def hom (a : ℕ) : OTab → Bool
  | none => false
  | some (N, t) => !(Nat.beq N 0) && (keysU a 5).all (fun k =>
      Nat.beq (k.1 + k.2) 4 || isNil (lookT t k.1 k.2))

def F : TTab := ⟨Z.N, subO Z.L jac4, Z.T⟩

def w (c : ℕ) :=
  addO (comp (XlL 4 inputs (ufT 1 F)) c) (mulO 4 inputs.speed (RO (comp (ufT 2 F) c)))

def wn := addO wvNL (some (Change.wn_N, Change.wn_T))
def wl := addO wvLL (some (Change.wl_N, Change.wl_T))
def wt := w 2

def wf : TTab := ⟨wn, wl, wt⟩

def puPart (c : ℕ) := coeffO 0 4 (mulO 4 (comp wf c) (comp (XuO (ufT 1 F)) c))
def pvPart (c : ℕ) := coeffO 1 3 (mulO 4 (comp wf c) (comp (XvO (ufT 1 F)) c))

def puDensity := coeffO 0 4 (mulR 4 inputs.density
    (subO (shiftUO inputs.radial) (shiftVO inputs.angular)))
def pvDensity := coeffO 1 3 (mulR 4 inputs.density
    (addO (shiftVO inputs.radial) (shiftUO inputs.angular)))

def puN := addO puNL (some (Change.pu0_N, Change.pu0_T))
def puL := addO puLL (some (Change.pu1_N, Change.pu1_T))
def puT := addO puTL (some (Change.pu2_N, Change.pu2_T))
def puD := addO puDL (some (Change.puD_N, Change.puD_T))
def pu := addO pu04L (some (Change.pu_N, Change.pu_T))

def pvN := addO pvNL (some (Change.pv0_N, Change.pv0_T))
def pvL := addO pvLL (some (Change.pv1_N, Change.pv1_T))
def pvT := addO pvTL (some (Change.pv2_N, Change.pv2_T))
def pvD := addO pvDL (some (Change.pvD_N, Change.pvD_T))
def pv := addO pv13L (some (Change.pv_N, Change.pv_T))

/-- The unrestricted C₄₃ jet, with integer scale 360. -/
def row : CPoly := addP RowLift.jet_C43_0 Change.row

end

end QS.PressurePlace.Quartic
