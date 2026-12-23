module

public import QS.Proofs.TransverseInvConic
public import QS.Proofs.TransverseInvConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The angular equation with prescribed norm, retaining every term of the transverse Q row. The
degenerate coefficient 4 E G + 2 K = 0 yields the forced norm and a separate rotation
equation. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {z : Jet F} {H : F}

def offset (z : Jet F) := z.G + z.K/4
def d (z : Jet F) := 2 - algebraMap ℝ F z.c.e
def area (z : Jet F) := z.p * z.D z.T - z.T * z.D z.p

def low (z : Jet F) :=
  let i := algebraMap ℝ F z.c.I
  let j := algebraMap ℝ F z.c.j
  (-4)*j*z.p*z.r + 4*((i^2-3*z.G)*z.r-d z)*z.T +
    8*z.G*z.r^2 + (d z-2-8*i*z.G)*z.r + 4*i - 2*algebraMap ℝ F z.c.P

def line (z : Jet F) (H : F) :=
  ((algebraMap ℝ F z.c.I)^2-H)*z.p + algebraMap ℝ F z.c.j*z.T

set_option maxHeartbeats 650000 in -- collect the derivatives of the norm in the full Q row
theorem radial (h : Correct z) :
    4*z.D (z.D z.G) - (8*z.p+2*z.X)*z.D z.G -
    4*z.X*z.p*(z.G-(algebraMap ℝ F z.c.I)^2) +
    4*algebraMap ℝ F z.c.j*z.X*z.T - 4*z.r*area z +
    z.K*(d z*z.X^2-6*z.X*z.p+2*z.D z.p) +
    low z + 2*z.r - 4*z.T = 0 := by
  have q := h.Q
  unfold Jet.Q at q
  simp only [area,low,d,Jet.G,h.der.add,h.der.sq,h.der.mul,h.der.ofNat]
  linear_combination 3*q

theorem offset_iff (h : Flow z) (hk : z.D z.K ≠ 0) :
    z.D (offset z) = 0 ↔ 4*z.euler z.G + 2*z.K = 0 := by
  have n : z.p-z.X ≠ 0 := fun e => hk (by rw [h.dK,e,mul_zero])
  have q : z.euler z.G*(z.p-z.X) = z.D z.G := div_mul_cancel₀ _ n
  rw [offset,h.der.add,h.der.div_ofNat,h.dK]
  constructor
  · intro e
    refine (mul_eq_zero.mp (show (4*z.euler z.G+2*z.K)*(z.p-z.X)=0 from ?_)).resolve_right n
    linear_combination 4*e + 4*q
  · intro e
    linear_combination (z.p-z.X)/4*e - q

theorem forced (h : Correct z) (ho : z.D (offset z) = 0) (he : offset z = H) :
    4*z.r*area z = (d z - 3)*z.K*z.X^2 + 4*line z H*z.X + low z := by
  rw [offset,h.der.add,h.der.div_ofNat,h.dK] at ho
  have eq := congrArg z.D ho
  simp only [h.der.zero,h.der.div_ofNat,h.der.add,h.der.mul,h.der.sub,h.der.ofNat,h.dK,h.dX] at eq
  rw [← he]
  unfold line offset
  linear_combination -radial h + 4*eq - (8*z.p+2*z.X)*ho - (2*z.r-4*z.T)*h.unit

theorem real_offset [CharZero LField] {w : Jet (PowerSeries ℝ)} (hw : Germ w)
    (ho : (complexJet w).D (offset (complexJet w)) = 0) :
    ∃ H : ℝ, offset (complexJet w) = algebraMap ℝ LField H := by
  apply real_of_killed _ ho
  have g : (complexJet w).G ∈ realSeries := by
    refine ⟨w.G,?_⟩
    rw [Jet.G,map_add,map_pow,map_pow]
    rfl
  have k : (complexJet w).K ∈ realSeries := ⟨w.K,rfl⟩
  rw [offset,div_eq_mul_inv,show (4:LField)⁻¹ = algebraMap ℝ LField (4:ℝ)⁻¹
    by rw [map_inv₀,map_ofNat]]
  exact realSeries.add_mem g (realSeries.mul_mem k (realSeries.algebraMap_mem _))

end Tilt

end

end QS.RankTransverse.V
