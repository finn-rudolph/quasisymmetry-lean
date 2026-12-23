module

public import QS.Defs.RotationJets
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace QS

/-- Reversing the normal leaves the geometric circle unchanged. -/
public theorem IsAxisCircle.neg {Γ : Set E3} {o e : E3} {r : ℝ}
    (h : IsAxisCircle Γ o e r) : IsAxisCircle Γ o (-e) r := by
  simpa only [IsAxisCircle, norm_neg, inner_neg_right, neg_eq_zero] using h

/-- The linear generator in the examples is the rotation about the origin. -/
public theorem matchesRotationToAllOrders_cross (S : Set E3) (e : E3) :
    MatchesRotationToAllOrders S (cross e) 0 e := by
  have h : rotationField 0 e = cross e := by
    funext x
    rw [rotationField, sub_zero]
  intro x _ m
  rw [h, sub_self, iteratedFDeriv_zero]
  rfl

end QS
