module

public import QS.Statements.ZeroHessianMoments_witness
import QS.Proofs.ZeroMomentExampleFilling
import QS.Proofs.ZeroMomentExampleMoments
import QS.Proofs.ZeroMomentExampleMeridian
import QS.Proofs.ZeroMomentExampleLeaf
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.RotationExampleAction

/-! The signed witnesses of `ZeroHessianMoments` (`statements/ZeroHessianMoments.md`, Witnesses).

The label `v = f(R², z)` at `k = 2` comes from `exists_meridianLabel` in
`QS.Proofs.ZeroMomentExampleMeridian`, which solves the Grad–Shafranov problem in meridian
coordinates.

The small solid comes from the Hessian of `f`: the star data (`ZeroMomentExampleStar`), the
meridian chart (`ZeroMomentExampleChart`), the equivariant leaf charts with constant
poloidal Boozer row (`ZeroMomentExampleLevel`), and the toroidal row, phase and
varying strength of the leaf charts (`ZeroMomentExampleLeaf`).
The remaining steps give the equilibrium, filling, core data and rank-zero signature
(`ZeroMomentExampleFilling`), the axis orbit (`ZeroMomentExampleCircle`) and the moment data at
shear one (`ZeroMomentExampleMoments`). -/

open QS.ZeroMomentExample in
public theorem QS.ZeroHessianMoments_witness.proof : QS.ZeroHessianMoments_witness := by
  intro p₀ ε hε
  obtain ⟨D, f, hm⟩ := exists_meridianLabel
  have h := hm.isSignedLabel
  obtain ⟨W, b, hW, hg, hch⟩ := hm.exists_signedSolid
  refine ⟨W, b, fun x => f (mer x), hg.pos, fun x hx => h.q_pos x (hW hx), h.smooth.mono hW,
    h.isAngularFilling hW hg hε p₀ (hch ε hε), h.hasCoreData hW hg hε p₀ (hch ε hε),
    h.hasPrimitiveSignature hε, isClosedCurve_ηc, range_ηc, fun l => ?_,
    h.hasPhysicalMoments ε⟩
  show deriv ηc l = QS.FillingExample.rankOneField (prim ε fun x => f (mer x)) (ηc l)
  rw [h.field_on_Γ ε (ηc_mem_Γ l), deriv_ηc, QS.RotationExample.cross_north_apply]
  simp [ηc]
