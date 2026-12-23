module

public import QS.Proofs.AlgStarSection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The pressure polynomial on the whole section. Besides the
remainder common to the coordinate axes there is an xY correction.
Here it is written in terms of the two p-chart profiles. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open PressurePlace

noncomputable section

variable {A : Type} [CommRing A]

/-- Four times the coefficient of xY in the correction to mValue.
The second and last lines contain the only additional jet and the
profile combination h, respectively. -/
def correction (x t a b s y d h a' : A) :=
  let L := a-b*t
  let ddp := a'+L*a+a^2+b^2-t*(s+2*a*b)
  4*((54+26*d)*x^2-(84-12*d)*x-(30+6*d)*x*L+(12-192*d)*x*t^2 -
    108+(244-72*d)*L+1236*t^2-30*ddp+(60-72*d)*t*(b-a*t)) +
    ((-3*d^2+75*d+48*h-102)*x+48-72*d)*y*(1-t^2)

-- Compare the full factored R with the three jet rows over an arbitrary ring.
set_option maxHeartbeats 3200000 in
theorem pressure_identity {x t a b s y d a' a'' s' : A}
    (j : Identities x t a b s y d a' a'' s' 0) (h : A) :
    4*mValue x t a b s y a' a'' s' + x*y*correction x t a b s y d h a' =
      3*R x t a b s y d h := by
  obtain ⟨q,g,r⟩ := j
  simp only [qForm,sForm,dQ,mValue,six,four,correction,R,rForm,Formula.val,args] at q g r ⊢
  linear_combination 24*a*r - 8*b*g +
    (48*a^2-72*a*b*t+60*a*x-12*a*y-240*a+24*b^2+288*b*t-3*d*x^2*y+
      18*t^2*y-744*t^2-90*x^2+3*x*y-4*x-18*y+24*a'+120)*q

/-- Conversion from the profile parameters e,k of the corrected M
row in `TransverseKernelRigidity`. Here k is the coefficient of the degree-two correction. -/
theorem transverse_identity (x t a b s y d h e k a' : A)
    (hd : d = 2-e) (hh : 16*h = 13*d^2-53*d+58-48*k) :
    x*correction x t a b s y d h a' =
    4*((106-26*e)*x^3-(60+12*e)*x^2+(6*e-42)*x^2*(a-b*t)-
      (372-192*e)*x^2*t^2-108*x+(100+72*e)*x*(a-b*t)+1236*x*t^2-
      30*x*(a'+(a-b*t)*a+a^2+b^2-t*(s+2*a*b))+(72*e-84)*x*(t*(b-a*t))+
      (x^2*(9*e^2-15*e-36*k+12)+x*(18*e-24))*(y*(1-t^2))) := by
  subst d
  unfold correction
  linear_combination 3*x^2*y*(1-t^2)*hh

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
