module

public import QS.Defs.AngularAction
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.CoreActionCongr
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Conservation laws on the whole solid by density.

An action that is smooth on `U` and regular on `U \ Γ` preserves `F`, `B`, volume and the
pairing `B·K` on all of `U`, and `[K, B] = 0`, `div K = 0` there: both sides are continuous on
`U` and agree on the dense open part `U \ Γ` (`dense_compl_core`). -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- Two functions continuous on `U` that agree off the core agree on `U`. -/
theorem eqOn_of_eqOn_diff (hF : IsAngularFilling U Γ B p s I) {α : Type*} [TopologicalSpace α]
    [T2Space α] {f g : E3 → α} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : EqOn f g (U \ Γ)) : EqOn f g U := by
  refine h.of_subset_closure hf hg sdiff_subset ?_
  have := (Axial.dense_compl_core hF).open_subset_closure_inter hF.equilibrium.isOpen
  rwa [← sdiff_eq] at this

/-- The same with an open subset `N` of `U`. -/
theorem eqOn_of_eqOn_diff' (hF : IsAngularFilling U Γ B p s I) {N : Set E3} (hN : IsOpen N)
    {α : Type*} [TopologicalSpace α] [T2Space α] {f g : E3 → α} (hf : ContinuousOn f N)
    (hg : ContinuousOn g N) (h : EqOn f g (N \ Γ)) : EqOn f g N := by
  refine h.of_subset_closure hf hg sdiff_subset ?_
  have := (Axial.dense_compl_core hF).open_subset_closure_inter hN
  rwa [← sdiff_eq] at this

theorem IsFreeCircleAction.contDiffOn_apply (h : IsFreeCircleAction U Φ K) (v : ℝ) :
    ContDiffOn ℝ ∞ (Φ v) U :=
  h.smooth.comp (contDiff_prodMk_right v).contDiffOn fun _ hy => ⟨trivial, hy⟩

theorem field_contDiffOn (hF : IsAngularFilling U Γ B p s I) : ContDiffOn ℝ ∞ B U :=
  hF.equilibrium.field_smooth

theorem isOpen_solid (hF : IsAngularFilling U Γ B p s I) : IsOpen U := hF.equilibrium.isOpen

theorem isOpen_diff_core (hF : IsAngularFilling U Γ B p s I) : IsOpen (U \ Γ) :=
  hF.label.isOpen

theorem pairing_continuousOn (hF : IsAngularFilling U Γ B p s I) (hA : IsFreeCircleAction U Φ K) :
    ContinuousOn (angularPairing B K) U :=
  (field_contDiffOn hF).continuousOn.inner hA.generator_smooth.continuousOn

theorem pairing_contDiffOn (hF : IsAngularFilling U Γ B p s I) (hA : IsFreeCircleAction U Φ K) :
    ContDiffOn ℝ ∞ (angularPairing B K) U :=
  (field_contDiffOn hF).inner ℝ hA.generator_smooth

section Invariance

variable (hF : IsAngularFilling U Γ B p s I) (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a)
  (hA : IsFreeCircleAction U Φ K)
include hF hR hA

theorem strength_invariant_solid : ∀ x ∈ U, ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x := by
  intro x hx v
  have hFc : ContinuousOn (strengthSq B) U := by
    unfold strengthSq
    exact ((field_contDiffOn hF).continuousOn.norm).pow 2
  refine eqOn_of_eqOn_diff hF (f := fun y => strengthSq B (Φ v y)) (g := strengthSq B) ?_ hFc
    (fun y hy => hR.strength_invariant y hy v) hx
  exact hFc.comp (IsFreeCircleAction.contDiffOn_apply hA v).continuousOn
    fun y hy => IsFreeCircleAction.mapsTo hA v hy

theorem field_invariant_solid :
    ∀ x ∈ U, ∀ v : ℝ, fderiv ℝ (Φ v) x (B x) = B (Φ v x) := by
  intro x hx v
  have hU := isOpen_solid hF
  have hD : ContinuousOn (fderiv ℝ (Φ v)) U :=
    (IsFreeCircleAction.contDiffOn_apply hA v).continuousOn_fderiv_of_isOpen hU (by simp)
  refine eqOn_of_eqOn_diff hF (f := fun y => fderiv ℝ (Φ v) y (B y)) (g := fun y => B (Φ v y))
    (hD.clm_apply (field_contDiffOn hF).continuousOn) ?_
    (fun y hy => hR.field_invariant y hy v) hx
  exact (field_contDiffOn hF).continuousOn.comp
    (IsFreeCircleAction.contDiffOn_apply hA v).continuousOn
    fun y hy => IsFreeCircleAction.mapsTo hA v hy

theorem volume_invariant_solid :
    ∀ x ∈ U, ∀ v : ℝ, LinearMap.det (fderiv ℝ (Φ v) x).toLinearMap = 1 := by
  intro x hx v
  have hU := isOpen_solid hF
  have hD : ContinuousOn (fderiv ℝ (Φ v)) U :=
    (IsFreeCircleAction.contDiffOn_apply hA v).continuousOn_fderiv_of_isOpen hU (by simp)
  exact eqOn_of_eqOn_diff hF (f := fun y => LinearMap.det (fderiv ℝ (Φ v) y).toLinearMap)
    (g := fun _ => (1 : ℝ)) (ContinuousLinearMap.continuous_det.comp_continuousOn hD)
    continuousOn_const (fun y hy => hR.volume_invariant y hy v) hx

theorem commute_solid : ∀ x ∈ U, VectorField.lieBracket ℝ K B x = 0 := by
  intro x hx
  have hU := isOpen_solid hF
  have hB := field_contDiffOn hF
  have hK := hA.generator_smooth
  have hc : ContinuousOn (VectorField.lieBracket ℝ K B) U := by
    rw [VectorField.lieBracket_eq]
    exact ((hB.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply hK.continuousOn).sub
      ((hK.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply hB.continuousOn)
  exact eqOn_of_eqOn_diff hF hc continuousOn_const (fun y hy => hR.commute y hy) hx

theorem solenoidal_solid : ∀ x ∈ U, divergence K x = 0 := by
  intro x hx
  have hU := isOpen_solid hF
  have hc : ContinuousOn (divergence K) U := by
    have : divergence K = fun y => ∑ i : Fin 3, partialDeriv K y i i := rfl
    rw [this]
    exact continuousOn_finsetSum _ fun i _ =>
      (contDiffOn_partialDeriv hA.generator_smooth hU i i).continuousOn
  exact eqOn_of_eqOn_diff hF hc continuousOn_const (fun y hy => hR.solenoidal y hy) hx

theorem pairing_invariant_solid :
    ∀ x ∈ U, ∀ v : ℝ, angularPairing B K (Φ v x) = angularPairing B K x := by
  intro x hx v
  have hc := pairing_continuousOn hF hA
  refine eqOn_of_eqOn_diff hF (f := fun y => angularPairing B K (Φ v y))
    (g := angularPairing B K) (hc.comp (IsFreeCircleAction.contDiffOn_apply hA v).continuousOn
      fun y hy => IsFreeCircleAction.mapsTo hA v hy) hc (fun y hy => ?_) hx
  simp only
  rw [hR.pairing _ (IsFreeCircleAction.mapsTo hR.action v hy), hR.pairing y hy,
    hR.label_invariant y hy v]

end Invariance

end QS.CoreAction
