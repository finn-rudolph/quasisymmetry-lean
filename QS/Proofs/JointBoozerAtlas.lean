module

public import QS.Statements.JointBoozerAtlas
import QS.Proofs.JointBoozerFamily
import QS.Proofs.JointBoozerPhase
import QS.Proofs.JointBoozerLocal

/-! Proof of `JointBoozerAtlas` (`statements/JointBoozerAtlas.md`).

* `JointBoozer.local_family` constructs local smooth families using smooth dependence of the flow
  on its initial point (`JointBoozer.flow_smooth` in `QS.Proofs.JointBoozerFlow`).
* `leaf_change` and `family_change` describe changes of marking.
* `fixedPhaseLine` gives the primitive phase line on an interval. -/

namespace QS.JointBoozer

/-- Every label lies in an open subinterval carrying a smooth family of joint charts. The
construction uses `flow_smooth`. -/
public theorem local_family : ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasJointCharts V B s I →
      ∀ t ∈ I, ∃ D : Set ℝ, IsBandInterval I D ∧ t ∈ D ∧
        ∃ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D X :=
  fun _ _ _ _ _ hband hcharts _ ht => local_family_of_flow hband hcharts ht

end QS.JointBoozer

public theorem QS.JointBoozerAtlas.proof : QS.JointBoozerAtlas := by
  intro V B p s I hband hcharts
  refine ⟨⟨QS.JointBoozer.local_family V B p s I hband hcharts, ?_, ?_⟩,
    fun hang => QS.JointBoozer.fixedPhaseLine hband hang⟩
  · intro t ht X Y hX hY
    exact QS.JointBoozer.leaf_change (QS.JointBoozer.frameHyp_of_band hband)
      (hband.label.compact t ht) hX hY
  · intro D hD X Y hX hY
    exact QS.JointBoozer.family_change hband hD hX hY
