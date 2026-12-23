module

public import QS.Statements.ZeroHessianCircle_witness
import QS.Proofs.ZeroCircleCore
import QS.Proofs.RotationExampleCore
import QS.Proofs.FillingExampleFillings

/-! Witness of `ZeroHessianCircle`. The resonant filling of `AngularRigidity` and its core data at
unit strength, rescaled by `b > 0` with `ZeroCircle.isAngularFilling_smul` and
`ZeroCircle.hasCoreData_smul`, the primitive shifted by `c`. The pressure `p₀ / b²` scales to
`p₀`. The constant primitive has zero Hessian (`ZeroCircle.hasPrimitiveSignature_const`). -/

namespace QS

open FillingExample

public theorem ZeroHessianCircle_witness.proof : ZeroHessianCircle_witness := by
  intro b p₀ c hb
  have e1 : (fun _ : E3 => p₀) = fun x => b ^ 2 * (fun _ : E3 => p₀ / b ^ 2) x := by
    funext x
    field_simp
  have e2 : (fun _ : E3 => c) = fun x => b * (fun _ : E3 => (0 : ℝ)) x + c := by
    funext x
    simp
  have e3 : (fun _ : ℝ => b) = fun t => b * (fun _ : ℝ => (1 : ℝ)) t := by
    funext t
    simp
  have e4 : (fun _ : ℝ => (0 : ℝ)) = fun t => b * (fun _ : ℝ => (0 : ℝ)) t := by
    funext t
    simp
  have hfill := ZeroCircle.isAngularFilling_smul hb (isAngularFilling_resonant (p₀ / b ^ 2))
  have hcore := ZeroCircle.hasCoreData_smul hb c
    (RotationExample.hasCoreData_resonant (p₀ / b ^ 2))
  refine ⟨?_, ?_, ZeroCircle.hasPrimitiveSignature_const _ _ _⟩
  · rw [e1]
    exact hfill
  · -- `convert` closes the four function slots with `e1`–`e4` and leaves the three constants.
    convert hcore using 2 <;> ring

end QS
