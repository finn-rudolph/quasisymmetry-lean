module

public import QS.Lib.IndependentClockExclusionWeight
public import QS.Data.RowLiftJetC
import Mathlib.Tactic.Ring

/-! At high spin, for b > max(1,a), b ≤ 2+2a, keep all terms at weights 2a+2b and 2a+3b. In the
integer normalizations the second expression is 12 Y times the first, with correction −12 Y²
(10 n k⁻² Y² + 5 x² Y + 13 x DY). -/

@[expose] public section

namespace QS.ClockExclusion.Weight

open ActiveClock RowLift

noncomputable section

open Form in
def highQ : Form :=
  sum [prod [num (-4),v 4,v 5,sq (v 12)],prod [num (-4),v 4,v 12,v 13],
    prod [num (-16),v 5,v 12,v 13],prod [num 8,v 12,v 14],times (num 8) (sq (v 13)),
    prod [num (-12),sq (v 1),v 2,cube (v 12)]]

open Form in
def highC : Form :=
  plus (prod [num 12,v 12,highQ])
    (prod [num (-12),sq (v 12),sum [prod [num 10,sq (v 1),v 2,sq (v 12)],
      prod [num 5,sq (v 4),v 12],prod [num 13,v 4,v 13]]])

theorem q_remainder : check 2 jet_Q2_0 highQ = true := by decide +kernel
theorem c_remainder : check 3 jet_C_0 highC = true := by decide +kernel

variable {K : Type*} [Field K]

def q (i n x p y r s : K) :=
  -4*x*p*y^2 - 4*x*y*r - 16*p*y*r + 8*y*s + 8*r^2 - 12*i^2*n*y^3

def diff (i n x y r : K) :=
  -12*y^2*(10*i^2*n*y^2 + 5*x^2*y + 13*x*r)

theorem highQ_val (z : ℕ → K) :
    highQ.val z = q (z 1) (z 2) (z 4) (z 5) (z 12) (z 13) (z 14) := by
  simp only [highQ,Form.val,Form.sum,Form.prod,Form.sq,Form.cube,q]
  push_cast
  ring

theorem highC_val (z : ℕ → K) :
    highC.val z = 12*z 12*highQ.val z + diff (z 1) (z 2) (z 4) (z 12) (z 13) := by
  simp only [highC,Form.val,Form.sum,Form.prod,Form.sq,diff]
  push_cast
  ring

end
end QS.ClockExclusion.Weight
