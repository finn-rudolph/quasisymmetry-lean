module

public import QS.Proofs.AlgSignedLimitLargeTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The case of equal orders of g and the reciprocal tilt. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd


noncomputable section

theorem huge_tied {g w : ℂ} (e : Table 0 1 1 w (3-w) 0 g 1 0) : False := by
  obtain ⟨hq,hc,hm⟩ := huge_tied_eq e
  rcases mul_eq_zero.mp hq with hw | hx
  · rw [sub_eq_zero.mp hw] at hc hm
    have hn : (3:ℂ) = 0 := by linear_combination -9*hc-2*hm
    norm_num at hn
  have h₁ : -6*w^2-6*w+3 = 0 := by
    linear_combination (-2*w^3-5*w^2+4*w+3)*hx-(2*w-5)*hc
  have h₂ : 2*w^3+26*w^2+8*w = 0 := by
    linear_combination (12*w^3+21*w^2-60*w+45)*hx-(2*w-5)*hm
  have hn : (423:ℂ) = 0 := by
    linear_combination (10*w^2+138*w+141)*h₁+(30*w+54)*h₂
  norm_num at hn


end

end QS.ParticularAlg.ConicEnd
