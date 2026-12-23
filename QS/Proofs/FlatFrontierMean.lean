module

public import QS.Defs.ActionAverage
public import QS.Defs.AngularAction
public import QS.Defs.RotationJets
public import QS.Proofs.ZeroJoinSlab
import QS.Proofs.ZeroJoinReference
import QS.Proofs.ZeroJoinFrame
import QS.Proofs.PropagateFlat
import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The rotation mean `ψ̄ = actionMean (rotatePoint o e) Ψ` of the primitive on a
rotation-invariant collar `W` of the join `S`.

The common estimates on an invariant collar are in `ZeroJoinReference`.

`ψ̄` is smooth on `W`, rotation invariant, `ψ̄ = 0` on `S` when `Ψ = 0` there, and `dψ̄ = dΨ` on
`S` (`mean_props`); `∇ψ̄` is rotation equivariant on `W` (`gradient_mean_equivariant`). -/

public section

namespace QS.FlatFrontierMean

open Set Real Metric
open scoped ContDiff

variable {V : Set E3} {B K : E3 → E3} {Ψ : E3 → ℝ} {o e : E3}

theorem actionMean_eq_orbitMean : actionMean (rotatePoint o e) Ψ = orbitMean o e Ψ := by
  funext x
  simp only [actionMean, orbitMean]
  rw [div_eq_inv_mul]

/-- The rotation mean `ψ̄` agrees with `Ψ` through first order on the join. -/
theorem mean_props (hV : IsOpen V) (he : ‖e‖ = 1) (hP : IsActionPrimitive V B K Ψ)
    (hK : ContDiffOn ℝ ∞ K V) {S : Set E3} (hS : IsCompact S)
    (hSinv : ∀ y ∈ S, ∀ φ : ℝ, rotatePoint o e φ y ∈ S)
    (hflat : MatchesRotationToAllOrders S K o e) (hzero : ∀ x ∈ S, Ψ x = 0) {W : Set E3}
    (hW : IsOpen W) (hWV : W ⊆ V) (hWinv : ∀ y ∈ W, ∀ u : ℝ, rotatePoint o e u y ∈ W)
    (hSW : S ⊆ W) :
    ContDiffOn ℝ ∞ (actionMean (rotatePoint o e) Ψ) W ∧
      (∀ y : E3, ∀ φ : ℝ, actionMean (rotatePoint o e) Ψ (rotatePoint o e φ y) =
        actionMean (rotatePoint o e) Ψ y) ∧
      (∀ x ∈ S, actionMean (rotatePoint o e) Ψ x = 0) ∧
      ∀ x ∈ S, fderiv ℝ (actionMean (rotatePoint o e) Ψ) x = fderiv ℝ Ψ x := by
  rw [actionMean_eq_orbitMean]
  exact ⟨contDiffOn_orbitMean hP.smooth hW fun y hy u => hWV (hWinv y hy u),
    fun y φ => orbitMean_rotatePoint he o Ψ y φ,
    fun x hx => orbitMean_eq_of_const hSinv hzero hx,
    OrbitAverage.fderiv_orbitMean_eq hV he hP hK hS hSinv hflat hW hWV hWinv hSW⟩

/-- **`∇ψ̄` is rotation equivariant** on the collar (`gradient_orbitMean_equivariant`), so
`X = ∇ψ̄/|∇ψ̄|²` commutes with the rotations there. -/
theorem gradient_mean_equivariant (he : ‖e‖ = 1) {W : Set E3} (hW : IsOpen W)
    (hWinv : ∀ y ∈ W, ∀ u : ℝ, rotatePoint o e u y ∈ W)
    (hψ : ContDiffOn ℝ ∞ (actionMean (rotatePoint o e) Ψ) W) :
    ∀ y ∈ W, ∀ φ : ℝ, gradient (actionMean (rotatePoint o e) Ψ) (rotatePoint o e φ y) =
      rotateVector e φ (gradient (actionMean (rotatePoint o e) Ψ) y) := by
  intro y hy φ
  have hd : DifferentiableAt ℝ (actionMean (rotatePoint o e) Ψ) (rotatePoint o e φ y) :=
    (hψ.contDiffAt (hW.mem_nhds (hWinv y hy φ))).differentiableAt (by simp)
  refine gradient_equivariant he (fun z => ?_) hd
  rw [actionMean_eq_orbitMean]
  exact orbitMean_rotatePoint he o Ψ z φ

end QS.FlatFrontierMean

end
