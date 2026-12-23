module

public import QS.Defs.NormalJets
public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The Hessian of the primitive on the core.

* `inner_hessian`: `⟨u, H v⟩ = D²Ψ(x)(v)(u)`, so `H` is symmetric.
* `hessian_tangent`: on the core `gradient Ψ = 0` along the orbit, so `H K = 0`.
* `hessian_transport`: at a critical point the second derivative is moved by `DΦ_v`, since
  `Ψ ∘ Φ_v = Ψ`.
* `rank_transport`: hence one rank on each orbit. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology

/-! ### The Hessian as a second derivative -/

section Hessian

variable {f : E3 → ℝ} {x : E3}

theorem gradient_eq_zero_of_fderiv (h : fderiv ℝ f x = 0) : gradient f x = 0 := by
  simp [gradient, h]

/-- `⟨u, H v⟩ = D²f(x)(v)(u)`. -/
theorem inner_hessian (hg : DifferentiableAt ℝ (gradient f) x)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E3) :
    inner ℝ u (primitiveHessian f x v) = fderiv ℝ (fderiv ℝ f) x v u := by
  have h1 : HasFDerivAt (fun y => inner ℝ u (gradient f y))
      ((innerSL ℝ u).comp (fderiv ℝ (gradient f) x)) x :=
    (innerSL ℝ u).hasFDerivAt.comp x hg.hasFDerivAt
  have h2 := hf.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  have h3 : (fun y => inner ℝ u (gradient f y)) = fun y => fderiv ℝ f y u := by
    funext y; rw [fderiv_eq_inner_gradient, real_inner_comm]
  rw [h3] at h1
  have := congrArg (fun T => T v) (h1.unique h2)
  simpa [primitiveHessian] using this

theorem hessian_eq_zero_iff (hg : DifferentiableAt ℝ (gradient f) x)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E3) :
    primitiveHessian f x v = 0 ↔ fderiv ℝ (fderiv ℝ f) x v = 0 := by
  constructor
  · intro h
    ext u
    rw [← inner_hessian hg hf u v, h, inner_zero_right]
    rfl
  · intro h
    refine ext_inner_left ℝ fun u => ?_
    rw [inner_hessian hg hf u v, h, inner_zero_right]
    rfl

end Hessian

/-! ### Regularity on the solid -/

section Solid

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

private theorem minSmoothness_two_le_top' : minSmoothness ℝ 2 ≤ ∞ := by
  simp [minSmoothness_of_isRCLikeNormedField]

theorem primitive_contDiffAt (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ Ψ x :=
  hC.extended.primitive.smooth.contDiffAt (hF.equilibrium.isOpen.mem_nhds hx)

theorem primitive_differentiableAt (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ Ψ x :=
  (primitive_contDiffAt hF hC hx).differentiableAt (by simp)

theorem primitive_fderiv_differentiableAt (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
  ((primitive_contDiffAt hF hC hx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

theorem primitive_gradient_differentiableAt (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ (gradient Ψ) x :=
  ((contDiffOn_gradient hC.extended.primitive.smooth hF.equilibrium.isOpen).contDiffAt
    (hF.equilibrium.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem primitive_symm (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (u v : E3) :
    fderiv ℝ (fderiv ℝ Ψ) x u v = fderiv ℝ (fderiv ℝ Ψ) x v u :=
  (primitive_contDiffAt hF hC hx).isSymmSndFDerivAt minSmoothness_two_le_top' u v

theorem core_subset (hF : IsAngularFilling U Γ B p s I) : Γ ⊆ U := hF.axis.1

theorem orbit_mem_core (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3}
    (hx : x ∈ Γ) (t : ℝ) : Φ t x ∈ Γ := by
  rw [← hC.orbit x hx]; exact ⟨t, rfl⟩

/-- On the core the Hessian kills the generator. -/
theorem hessian_tangent (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ Γ) :
    primitiveHessian Ψ x (K x) = 0 := by
  have hxU := core_subset hF hx
  have hΦ := hC.extended.action
  have hconst : ∀ t, gradient Ψ (Φ t x) = 0 := fun t =>
    gradient_eq_zero_of_fderiv (hC.critical _ (orbit_mem_core hC hx t))
  have h1 : HasDerivAt (fun t => gradient Ψ (Φ t x)) (primitiveHessian Ψ x (K x)) 0 := by
    have := (primitive_gradient_differentiableAt hF hC hxU).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (hΦ.velocity x hxU 0) (hΦ.zero x hxU).symm
    rwa [hΦ.zero x hxU] at this
  have h2 : HasDerivAt (fun t => gradient Ψ (Φ t x)) 0 0 := by
    have : (fun t => gradient Ψ (Φ t x)) = fun _ => (0 : E3) := funext hconst
    rw [this]; exact hasDerivAt_const 0 0
  exact h1.unique h2

/-- At a critical image point the second derivative is transported by the action. -/
theorem hessian_transport (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (v : ℝ)
    (hcrit : fderiv ℝ Ψ (Φ v x) = 0) (a b : E3) :
    fderiv ℝ (fderiv ℝ Ψ) x a b =
      fderiv ℝ (fderiv ℝ Ψ) (Φ v x) (fderiv ℝ (Φ v) x a) (fderiv ℝ (Φ v) x b) := by
  have hU := hF.equilibrium.isOpen
  have hΦ := hC.extended.action
  have heq : fderiv ℝ Ψ =ᶠ[𝓝 x] fun y => (fderiv ℝ Ψ (Φ v y)).comp (fderiv ℝ (Φ v) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    ext1 w
    exact (hΦ.fderiv_invariant hU (fun z hz => primitive_invariant hF hC hz v) hy
      (primitive_differentiableAt hF hC (hΦ.mem hy v)) w).symm
  have hc : HasFDerivAt (fun y => fderiv ℝ Ψ (Φ v y))
      ((fderiv ℝ (fderiv ℝ Ψ) (Φ v x)).comp (fderiv ℝ (Φ v) x)) x :=
    (primitive_fderiv_differentiableAt hF hC (hΦ.mem hx v)).hasFDerivAt.comp x
      (hΦ.differentiableAt_slice hU hx v).hasFDerivAt
  have hd : DifferentiableAt ℝ (fderiv ℝ (Φ v)) x :=
    (((hΦ.contDiffOn_slice v).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1)
      (by simp)).differentiableAt (by simp)
  have h := hc.clm_comp hd.hasFDerivAt
  rw [heq.fderiv_eq, h.fderiv]
  simp [hcrit]

/-- The differential of each map of the action is invertible on the solid. -/
theorem slice_bijective (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3}
    (hx : x ∈ U) (v : ℝ) : Function.Bijective (fderiv ℝ (Φ v) x) := by
  have hdet := hC.volume_invariant x hx v
  have hu : IsUnit (fderiv ℝ (Φ v) x).toLinearMap := by
    rw [LinearMap.isUnit_iff_isUnit_det, hdet]; exact isUnit_one
  exact (Module.End.isUnit_iff _).1 hu

/-- The kernel of the Hessian at `x` is the preimage of the kernel at `Φ v x`. -/
theorem hessian_ker_transport (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (v : ℝ)
    (hcrit : fderiv ℝ Ψ (Φ v x) = 0) (c : E3) :
    primitiveHessian Ψ x c = 0 ↔ primitiveHessian Ψ (Φ v x) (fderiv ℝ (Φ v) x c) = 0 := by
  have hy := hC.extended.action.mem hx v
  rw [hessian_eq_zero_iff (primitive_gradient_differentiableAt hF hC hx)
      (primitive_fderiv_differentiableAt hF hC hx),
    hessian_eq_zero_iff (primitive_gradient_differentiableAt hF hC hy)
      (primitive_fderiv_differentiableAt hF hC hy)]
  have hP := slice_bijective hC hx v
  constructor
  · intro h
    ext1 b
    obtain ⟨b', rfl⟩ := hP.2 b
    rw [← hessian_transport hF hC hx v hcrit, h]
    rfl
  · intro h
    ext1 b
    rw [hessian_transport hF hC hx v hcrit, h]
    rfl

/-- The rank of the Hessian is invariant under the action at critical image points. -/
theorem rank_transport (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (v : ℝ)
    (hcrit : fderiv ℝ Ψ (Φ v x) = 0) :
    primitiveRank Ψ x = primitiveRank Ψ (Φ v x) := by
  set P := fderiv ℝ (Φ v) x
  set e : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective P.toLinearMap (slice_bijective hC hx v)
  have hker : LinearMap.ker (primitiveHessian Ψ x).toLinearMap =
      (LinearMap.ker (primitiveHessian Ψ (Φ v x)).toLinearMap).comap (e : E3 →ₗ[ℝ] E3) := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    exact hessian_ker_transport hF hC hx v hcrit c
  have hdim : Module.finrank ℝ (LinearMap.ker (primitiveHessian Ψ x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (primitiveHessian Ψ (Φ v x)).toLinearMap) := by
    rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker (primitiveHessian Ψ x).toLinearMap
  have h2 := LinearMap.finrank_range_add_finrank_ker (primitiveHessian Ψ (Φ v x)).toLinearMap
  unfold primitiveRank
  omega

end Solid

end PrimitiveRank

end QS
