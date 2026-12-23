module

public import QS.Lib.IndependentClockExclusionTrim

/-! In the combined face N + 4aPk² M (rows scaled by 360 and 12), all dependence on E, nI₂ and d
outside the invariant G can be collected into one polynomial multiple of the Q face. The
coefficient of R² cancels when the linear case uses G = 4R + T². -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert

noncomputable section

def gForm (linear : Bool) := if linear then norm else y2
def rForm (linear : Bool) := if linear then p2 else zeroF

def qc (A g : Formula) := sum [prod [A,profileD,k2],
    prod [.c (-4),add A unit,k2],prod [.c (-4),add A (.c 4),g]]

def qm (A g r : Formula) :=
  let E := add (x 27) (mul (.c (-1)) (x 25))
  let b := sum [prod [.c (-28),power A 2],mul (.c (-2)) A,
    prod [.c (-1),add (mul (.c 15) A) (.c 12),A,profileD],
    prod [.c (-12),A,add (mul (.c 4) A) (.c 3),E],
    prod [.c 52,A,add A unit,x 2,x 35]]
  sum [prod [.c 2,b,k2],prod [.c 16,A,add (mul (.c 27) A) (.c (-26)),g],mul (.c (-3629)) r]

def ce (A g r : Formula) :=
  let l := sum [mul (.c (-624)) (power A 3),mul (.c (-2232)) (power A 2),
    mul (.c (-2652)) A,.c (-1140)]
  let q := sum [mul (.c (-60)) (power A 3),mul (.c 432) (power A 2),mul (.c 840) A]
  sum [prod [.c 12,power (add A unit) 2,add A (.c 4),power k2 2],
    prod [l,g,k2],mul q (power g 2),
    mul (add (mul (.c 768) k2) (mul (.c (-67812)) g)) r]

def cleanJoint (A : Formula) (linear : Bool) :=
  let g := gForm linear
  let r := rForm linear
  prod [.c 2,power (x 5) 3,
    add (mul (.c 2) (ce A g r)) (mul (qc A g) (qm A g r))]

/-- Slots 0 and 1 are independent while checking polynomials. -/
def inverseTerm := add (mul k2 (power (x 1) 2)) (.c (-1))

def inverseCoefficient (A : Formula) (linear : Bool) :=
  if linear then prod [.c 16,power (x 5) 3,norm,
    add (mul (.c 937) p2) (mul (.c (-951)) y2)]
  else prod [.c (-48),power (x 5) 3,power y2 2,A,
    sum [mul (.c 79) (power A 2),mul (.c 286) A,.c (-48)]]

def joint (A : Formula) (linear : Bool) :=
  add (cleanJoint A linear) (mul inverseTerm (inverseCoefficient A linear))

def scaleM (A : Formula) := prod [.c 4,A,x 5,k2]

def checkSum (σ : ℕ → Formula) (p q : CPoly) (c t : Formula) :=
  let f := add (substitute σ 39 p) (mul c (substitute σ 39 q))
  p.all (fun a => decide (a.2 < 256^39)) && q.all (fun a => decide (a.2 < 256^39)) &&
    f.safe && t.safe && decide (f.poly = t.poly)

def jointTest (v : Vertex) (l r : ℤ) (A : Formula) (linear : Bool) :=
  checkSum (model A unit true) (top v.w point.w l 7 jet_N_0) (top v.w point.w r 4 tailM)
    (scaleM A) (joint A linear)

theorem joint_sub : jointTest base 4 2 alpha false = true := by decide +kernel
theorem joint_linear : jointTest point 7 4 unit true = true := by decide +kernel

end
end QS.ClockExclusion.Edge
