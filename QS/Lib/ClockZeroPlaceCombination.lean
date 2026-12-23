module

public import QS.Lib.ClockZeroPlaceSteepCode

/-! Eliminate the unknown profile, spin correction and first cosine
directly on the four leading equations. The multipliers below are the
cofactors after cancelling their common factors. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code

open PressurePlace PressurePlace.Face ClockPhase Formula Cert RowLift

noncomputable section

structure Term where
  row : CPoly
  degree : Vec
  factor : Formula

def Term.ok (W : ℕ → Vec) (rs : List Vec) (t : Term) :=
  bound W rs t.degree t.row && guards (face W t.degree t.row)

def Term.form (W : ℕ → Vec) (m : Model) (t : Term) :=
  mul t.factor (Plug m (face W t.degree t.row))

def combine (W : ℕ → Vec) (m : Model) (ts : List Term) :=
  sum (ts.map (Term.form W m))

def checks (W : ℕ → Vec) (rs : List Vec) (m : Model) (ts : List Term) (f : Formula) :=
  let g := combine W m ts
  ts.all (Term.ok W rs) && g.safe && f.safe &&
    decide (compact g.poly = compact f.poly)

namespace Second

def jn := mul J n
def rate := prod [num 2,P,jn]

def data : Model :=
  ⟨mul (poly P [1,2]) jn,mul (poly P [1,1]) jn,mul jn Q,rate,rate,mul (num (-2)) rate⟩

def rows : List Term :=
  [⟨cut q,(2,0,0),prod [num 2,J,cube n,poly P [131,-4759,15664,-4636]]⟩,
   ⟨cut signedC,(4,0,0),prod [num (-2),J,sq n,poly P [28,-340,-1456]]⟩,
   ⟨cut signedM,(8,0,0),prod [num (-2),J,n,poly P [-16,170]]⟩,
   ⟨cut signedN,(8,0,0),num 1⟩]

def result := prod [num 8640,J,power n 5,power P 4,add P (num 1)]

def verified := Code.checks atSix axis data rows result

end Second

end

end QS.ClockCurve.Curve.ZeroPlace.Code
