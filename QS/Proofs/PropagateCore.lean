module

public import QS.Defs.CoreAction
public import QS.Statements.PropagateRotation
public import QS.Proofs.PropagateFlow
import Mathlib.Topology.Order.Basic

/-! Consequences of `PropagateRotation` for the solid filling of `AngularRigidity`
(`statements/AngularRigidity.md`). With the core data of `CircleRotation`, agreement of `K`
with one unit rotation on an open tube around `Γ` gives agreement on the whole solid and the
full rotation symmetry of `AngularRigidity`: the action on `U` is the rotation, so it
preserves `U`, the field on `U` (`HasCoreData.field_invariant`) and each regular leaf. No axis
condition is needed. -/

public section

namespace QS

open Filter Topology Set

/-- With the core data, agreement of `K` with the rotation on all of `U` gives the
rotation symmetry of `AngularRigidity`, including the points of `Γ`. -/
theorem isRotationSymmetry_of_core {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ} {o e : E3}
    (hU : IsOpen U) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (he : ‖e‖ = 1)
    (hK : Set.EqOn K (rotationField o e) U) : IsRotationSymmetry U Γ B s I o e := fun v =>
  ⟨image_rotatePoint_eq core.extended.action he hK v,
    fun x hx => field_rotatePoint hU core.extended.action he hK core.field_invariant x hx v,
    fun t _ => leaf_rotatePoint core.extended.regular.action he (hK.mono Set.sdiff_subset)
      core.extended.regular.label_invariant v t⟩

/-- The regular band of an angular filling. -/
theorem IsAngularFilling.isRegularBand {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} (fill : IsAngularFilling U Γ B p s I) : IsRegularBand (U \ Γ) B p s I :=
  ⟨⟨fill.label.isOpen, fill.equilibrium.field_smooth.mono Set.sdiff_subset,
    fill.equilibrium.pressure_smooth.mono Set.sdiff_subset,
    fun x hx => fill.equilibrium.nonzero x hx.1, fun x hx => fill.equilibrium.solenoidal x hx.1,
    fun x hx => fill.equilibrium.balance x hx.1⟩, fill.label⟩

/-- By `PropagateRotation`, agreement of `K` with one unit rotation on an open tube around the
axis gives agreement on the whole solid and the rotation symmetry of `AngularRigidity`. The
shell is the band of leaves just inside the tube, supplied by `shrinking`. -/
theorem eqOn_and_symmetry_of_tube (propagate : PropagateRotation)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {o e : E3} (he : ‖e‖ = 1)
    {W : Set E3} (hW : IsOpen W) (inc : Γ ⊆ W) (tube : Set.EqOn K (rotationField o e) W) :
    Set.EqOn K (rotationField o e) U ∧ IsRotationSymmetry U Γ B s I o e := by
  obtain ⟨t₀, ht₀, hin⟩ := fill.shrinking W hW inc
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (fill.label.interval_open.mem_nhds ht₀)
  have hD : IsBandInterval I (Ioo l t₀) :=
    ⟨(Ioo_subset_Ioo le_rfl hu.le).trans sub, isOpen_Ioo, ordConnected_Ioo,
      nonempty_Ioo.mpr hl⟩
  have shell : MatchesRotationOn (U \ Γ) s (Ioo l t₀) K o e := fun t ht x hx =>
    tube (hin (Or.inr ⟨hx.1, hx.2.le.trans ht.2.le⟩))
  obtain ⟨full, -⟩ := propagate _ _ _ _ _ fill.isRegularBand fill.angular _ _ _ _ _
    core.extended.regular o e he _ hD shell
  have hK : Set.EqOn K (rotationField o e) U := by
    intro x hx
    by_cases hΓ : x ∈ Γ
    · exact tube (inc hΓ)
    · have hv : x ∈ U \ Γ := ⟨hx, hΓ⟩
      exact full (s x) (fill.label.image_eq ▸ Set.mem_image_of_mem s hv) ⟨hv, rfl⟩
  exact ⟨hK, isRotationSymmetry_of_core fill.equilibrium.isOpen core he hK⟩

end QS
