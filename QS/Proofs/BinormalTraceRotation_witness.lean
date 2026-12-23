module

public import QS.Statements.BinormalTraceRotation_witness
import QS.Proofs.CoreExampleControlsGeo
import QS.Proofs.CoreRotationBasics
import QS.Proofs.RotationExampleCore

namespace QS

open FillingExample RotationExample CoreExample

/-- The definite example by itself needs no rank-one chart constructions. -/
public theorem BinormalTraceRotation_witness.definite (p₀ : ℝ) :
    IsAxisCircle Γ 0 north 1 ∧ MatchesRotationToAllOrders Γ (cross north) 0 north ∧
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    HasCoreData U Γ varying (pressure p₀) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) 1 1 0 ∧
    ∀ x ∈ Γ, primitiveRank (-s) x = 2 ∧ inner ℝ north (primitiveHessian (-s) x north) = -2 := by
  refine ⟨isAxisCircle_Γ, matchesRotationToAllOrders_cross Γ north,
    isAngularFilling_varying p₀, hasCoreData_varying p₀, ?_⟩
  intro x hx
  refine ⟨primitiveRank_neg_s hx, ?_⟩
  rw [primitiveHessian_neg_s hx, inner_eq3]
  simp [north]

public theorem BinormalTraceRotation_witness.vertical_entry {x : E3} (hx : x ∈ Γ) :
    inner ℝ north (primitiveHessian verticalPrimitive x north) = 1 := by
  rw [(vertical_hessian hx).2 north, real_inner_self_eq_norm_sq, isAxisCircle_Γ.1]
  simp [isAxisCircle_Γ.1]

public theorem BinormalTraceRotation_witness.proof : BinormalTraceRotation_witness := by
  intro p₀
  obtain ⟨circle, flat, fill, core, data⟩ := BinormalTraceRotation_witness.definite p₀
  exact ⟨circle, flat, fill, core, hasRankOneFilling_vertical p₀, fun x hx =>
    ⟨(data x hx).1, (data x hx).2, BinormalTraceRotation_witness.vertical_entry hx⟩⟩

end QS
