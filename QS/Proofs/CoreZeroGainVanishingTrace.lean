module

public import QS.Proofs.CoreZeroGainWeak
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The coefficients on Δz, Δv and Δw vanish on the core.
For the z coefficient use the commutator on DH and the vanishing
of the transverse part of the binormal commutator. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem vanTime : r.Vanish r.timeForce := Vanish.from_signal r.sTimeForce r.timeZero

theorem vanCoupling : r.Vanish r.frame.coupling :=
  Vanish.small r.frame.sCoupling r.smallCoupling

theorem vanA₂ : r.Vanish r.A₂ := by
  have t := (r.vanCoupling.mul r.sC).lim
  exact ⟨r.sA₂,t.congr' r.A₂_eq.symm⟩

theorem vanDrift : r.Vanish r.frame.drift₁ := by
  apply Vanish.from_signal r.frame.sD₁
  apply Cylinder.whole_period.mpr
  exact Eventually.of_forall fun i t ht => (r.alt (fun _ => t) (fun _ => ht)).hc.action i

theorem vanLine : r.Vanish r.frame.line₁ := by
  apply Vanish.of_core r.frame.sLine₁
  intro x hx
  have e := r.vanA₂.onCore hx
  rw [A₂,Pi.add_apply,Pi.mul_apply,r.vanP.onCore hx,mul_zero,add_zero] at e
  exact e

theorem vanLine₂ : r.Vanish r.frame.line₂ := by
  apply Vanish.of_core r.frame.sLine₂
  intro x hx
  have a := r.frame.commute r.frame.sB r.frame.sL r.frame.sD₁ (r.frame.core hx)
  change D r.b.B r.frame.line₁ x - r.frame.line₂ x =
    fderiv ℝ r.frame.drift₁ x (r.BL x) at a
  have e : fderiv ℝ r.frame.drift₁ x (r.b.B x) = 0 := r.vanDrift.magnetic.onCore hx
  rw [r.vanLine.magnetic.onCore hx,r.parL.at_core hx,map_smul,e,smul_zero,zero_sub] at a
  exact neg_eq_zero.mp a

theorem vanAxZ : r.Vanish r.axZ :=
  ⟨r.sAxZ,r.vanLine₂.lim.congr' r.hereZ.symm⟩

theorem vanAxV : r.Vanish r.axV := by
  have e := (r.vanRate.add r.vanRate).lim
  refine ⟨r.sAxV,e.congr' ?_⟩
  have k := r.hereV
  rw [two_mul] at k
  exact k.symm

theorem vanAxW : r.Vanish r.axW := by
  have k := (r.vanCoupling.sub r.vanβ).mul r.sC
  refine ⟨r.sAxW,(k.add k).lim.congr' ?_⟩
  have e := r.hereW
  rw [two_mul] at e
  exact e.symm

end Run


end
end QS.CoreZero.Orbit
