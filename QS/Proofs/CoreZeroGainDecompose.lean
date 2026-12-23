module

public import QS.Proofs.CoreZeroGainBlock
import QS.Proofs.CoreZeroAlong
import QS.Proofs.AngularDefectFlow
import QS.Proofs.CoreZeroTraceRows
import QS.Proofs.AngularDefectCurrent
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Decomposition of K. The normal drift vanishes on critical
orbits. Both transverse coefficients have first derivatives of size O(σ),
and the remaining binormal drift is o(σ). -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def g := dot r.b.K r.N
def h := dot r.b.K r.L

theorem sg : r.frame.Smooth r.g := r.frame.prod r.frame.sK r.frame.sN
theorem sh : r.frame.Smooth r.h := r.frame.prod r.frame.sK r.frame.sL

theorem q_eq {x} (hx : x ∈ r.frame.patch) : r.q x = r.frame.height x/r.frame.speed x := by
  change r.frame.A x/r.frame.speed x^2 = _
  rw [← r.frame.pairing hx]
  field_simp [r.frame.speed_ne hx]

theorem q_period : r.here r.q = r.Q := by
  funext v
  let a := r.b.core.extended.regular
  have t : r.z v.1 ∈ r.b.off := by
    have p := r.frame.hc.mem v.1
    change r.sample v.1 0 ∈ _ at p
    rw [r.at_zero] at p
    exact ⟨(r.hw.within p.1).1,p.2⟩
  have u : r.b.Φ v.2 (r.z v.1) ∈ r.b.off := a.action.mem t v.2
  change angularPairing r.b.B r.b.K (r.b.Φ v.2 (r.z v.1)) /
    strengthSq r.b.B (r.b.Φ v.2 (r.z v.1)) = angularPairing r.b.B r.b.K (r.z v.1) / _
  rw [a.pairing _ u,a.strength_invariant _ t,a.label_invariant _ t,a.pairing _ t]

theorem decompose (X : RF) {x} (hx : x ∈ r.frame.patch) :
    D r.b.K X x = r.q x*D r.b.B X x + r.g x*D r.N X x+r.h x*D r.L X x := by
  have u := frame_deriv (r := r) hx X (r.b.K x)
  rw [real_inner_comm (r.frame.T x)] at u
  rw [r.q_eq hx]
  exact u

theorem split (f : Field) :
    r.same (act r.b.K f) (fixed r.q*r.d f + fixed r.g*r.x f+fixed r.h*r.y f) :=
  fun _ _ _ hx => r.decompose _ hx

theorem g_zero : r.here r.g =ᶠ[sweep] 0 := by
  apply Cylinder.whole_period.mpr
  refine Eventually.of_forall fun i t ht => ?_
  exact (r.alt (fun _ => t) (fun _ => ht)).kn_zero i

theorem dh_small {X : VF} (s : r.frame.Smooth X) :
    r.here (D X r.h) =O[sweep] r.S :=
  r.small (r.frame.dir r.sh s) fun t ht =>
    ((r.alt t ht).flux_one.binormal.step X s).size

theorem dg_small {X : VF} (s : r.frame.Smooth X) :
    r.here (D X r.g) =O[sweep] r.S :=
  r.small (r.frame.dir r.sg s) fun t ht =>
    ((r.alt t ht).flux_one.normal.step X s).size

theorem h_small : r.here r.h =o[sweep] r.S := by
  let u := r.here r.frame.u
  have d : u =o[sweep] r.S := by
    apply IsLittleO.of_bound
    intro ε he
    apply Cylinder.whole_period.mpr
    filter_upwards [r.small_drift ε he] with i hi t ht
    let x := r.sample i t
    have a : ‖r.frame.N x‖ = 1 := by
      change ‖‖fieldCurvature r.b.B x‖⁻¹ • fieldCurvature r.b.B x‖ = 1
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show fieldCurvature r.b.B x ≠ 0 from (r.point i ht).2))]
    have b := (fderiv ℝ r.b.Ψ x).le_opNorm (r.frame.N x)
    rw [a,mul_one] at b
    rw [Real.norm_of_nonneg (r.pS (i,t))]
    exact b.trans (hi t ht)
  have s : r.here r.h =ᶠ[sweep] (-r.here r.frame.speed⁻¹)*u := by
    filter_upwards [r.location] with v hv
    let x := r.sample v.1 v.2
    change dot r.frame.b.K r.frame.L x = -(r.frame.speed x)⁻¹*r.frame.u x
    rw [r.frame.u_eq hv.2,neg_mul_neg,inv_mul_cancel_left₀ (r.frame.speed_ne hv.2)]
  have b : (-r.here r.frame.speed⁻¹) =O[sweep] (1:Sig) :=
    (r.here_bound (r.frame.sSpeed.inv (fun _ hx => r.frame.speed_ne hx))).neg_left
  have k : ((-r.here r.frame.speed⁻¹)*u) =o[sweep] ((1:Sig)*r.S) := b.mul_isLittleO d
  rw [one_mul] at k
  exact k.congr' s.symm (EventuallyEq.refl _ _)

end Run

end
end QS.CoreZero.Orbit
