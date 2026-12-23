module

public import QS.Defs.SingularOrbit
public import QS.Defs.NormalJets
public import QS.Defs.Filling
import QS.Lib.Vector3
import QS.Proofs.SingularDefectProjection
import QS.Proofs.CoreActionSlice
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! A product with nowhere-zero longitudinal speed and square-zero
linearized disk velocity at a critical point of rank at most one.

* `shrink_product`: `X(v, r z)` is again an orbit product for `0 < r ≤ 1`.
* `speed_shrink`: the longitudinal speed of the shrunk product is `q(r z)` (uniqueness of the
  projection, `DX` injective).
* `area_linearization`: differentiating `j ι_Z ω = -dP` at the center, where `Z = 0` and
  `dΨ = 0`, gives `j(0) ω(DZ(0) u, w) = -⟨H a u, a w⟩` with `a = D_z X(0, 0)`.
* `sq_zero_of_area`: a `2 × 2` matrix `M` with `ω(M u, w)` symmetric of zero determinant
  has `M² = 0` (trace zero and determinant zero, Cayley–Hamilton).
* `nilpotent_product`: the conclusion `HasNilpotentProjection`. -/

public section

namespace QS.SingularDefect

open Set Filter Topology
open scoped ContDiff

/-! ### Algebra in the plane -/

theorem clm_two_apply (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) :
    M v = v.1 • M (1, 0) + v.2 • M (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  obtain ⟨a, b⟩ := v
  simp

/-- If `j₀ ω(M u, w) = -S(u, w)` with `S` symmetric of zero determinant, then `M² = 0`. -/
theorem sq_zero_of_area {M : ℝ × ℝ →L[ℝ] ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ → ℝ} {j₀ : ℝ} (hj : j₀ ≠ 0)
    (hM : ∀ u w : ℝ × ℝ, j₀ * ((M u).1 * w.2 - (M u).2 * w.1) = -S u w)
    (hsymm : S (1, 0) (0, 1) = S (0, 1) (1, 0))
    (hdet : S (1, 0) (1, 0) * S (0, 1) (0, 1) = S (1, 0) (0, 1) * S (0, 1) (1, 0)) :
    ∀ v, M (M v) = 0 := by
  have e12 : j₀ * (M (1, 0)).1 = -S (1, 0) (0, 1) := by
    have := hM (1, 0) (0, 1); simpa using this
  have e21 : j₀ * (M (0, 1)).2 = S (0, 1) (1, 0) := by
    have := hM (0, 1) (1, 0); simp at this; linarith
  have e11 : j₀ * (M (1, 0)).2 = S (1, 0) (1, 0) := by
    have := hM (1, 0) (1, 0); simp at this; linarith
  have e22 : j₀ * (M (0, 1)).1 = -S (0, 1) (0, 1) := by
    have := hM (0, 1) (0, 1); simpa using this
  have htr : (M (1, 0)).1 + (M (0, 1)).2 = 0 := by
    have h : j₀ * ((M (1, 0)).1 + (M (0, 1)).2) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left hj
  have hdt : (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 = 0 := by
    have h : j₀ ^ 2 * ((M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2) = 0 := by
      have : j₀ ^ 2 * ((M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2) =
          (j₀ * (M (1, 0)).1) * (j₀ * (M (0, 1)).2) - (j₀ * (M (0, 1)).1) * (j₀ * (M (1, 0)).2) := by
        ring
      rw [this, e12, e21, e11, e22]
      linarith
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hj)
  intro v
  rw [clm_two_apply M (M v), clm_two_apply M v]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.fst_zero]
    linear_combination (v.1 * (M (1, 0)).1 + v.2 * (M (0, 1)).1) * htr - v.1 * hdt
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_zero]
    linear_combination (v.1 * (M (1, 0)).2 + v.2 * (M (0, 1)).2) * htr - v.2 * hdt

/-! ### Shrinking the disk -/

section Shrink

variable {U : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {x : E3} {X : ℝ × ℝ × ℝ → E3}

/-- The scaling `(v, z) ↦ (v, r z)`. -/
noncomputable def scaleCLM (r : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (r • ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem scaleCLM_apply (r : ℝ) (u : ℝ × ℝ × ℝ) : scaleCLM r u = (u.1, r • u.2) := by
  simp [scaleCLM]

theorem scale_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    r • z ∈ orbitDisk := by
  have hz' : z.1 ^ 2 + z.2 ^ 2 < 1 := hz
  show (r • z).1 ^ 2 + (r • z).2 ^ 2 < 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg r]

theorem scale_mapsTo {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    MapsTo (scaleCLM r) solidCover solidCover := fun u hu => by
  rw [scaleCLM_apply]
  exact scale_mem hr0 hr1 (z := u.2) hu

theorem scale_bijective {r : ℝ} (hr0 : 0 < r) : Function.Bijective (scaleCLM r) := by
  constructor
  · intro u w huw
    rw [scaleCLM_apply, scaleCLM_apply, Prod.mk.injEq] at huw
    exact Prod.ext huw.1 (smul_right_injective _ hr0.ne' huw.2)
  · intro w
    refine ⟨(w.1, r⁻¹ • w.2), ?_⟩
    rw [scaleCLM_apply, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

/-- A map smooth on the solid cover with invertible derivative has open image. -/
theorem isOpen_image_solidCover {Y : ℝ × ℝ × ℝ → E3} (hY : ContDiffOn ℝ ∞ Y solidCover)
    (hYd : ∀ u ∈ solidCover, Function.Bijective (fderiv ℝ Y u)) : IsOpen (Y '' solidCover) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hYa : HasStrictFDerivAt Y (fderiv ℝ Y u) u :=
    (hY.contDiffAt (CoreAction.isOpen_solidCover.mem_nhds hu)).hasStrictFDerivAt_fderiv (by simp)
  set Eu := ContinuousLinearEquiv.ofBijective (fderiv ℝ Y u)
    (LinearMap.ker_eq_bot.2 (hYd u hu).1) (LinearMap.range_eq_top.2 (hYd u hu).2) with hEu
  have hYa' : HasStrictFDerivAt Y (Eu : ℝ × ℝ × ℝ →L[ℝ] E3) u := by
    rw [hEu, ContinuousLinearEquiv.coe_ofBijective]
    exact hYa
  rw [← hYa'.map_nhds_eq_of_equiv]
  exact image_mem_map (CoreAction.isOpen_solidCover.mem_nhds hu)

theorem fderiv_scale {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hX : IsOrbitProduct U Φ x X)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    fderiv ℝ (fun u : ℝ × ℝ × ℝ => X (u.1, r • u.2)) u =
      (fderiv ℝ X (scaleCLM r u)).comp (scaleCLM r) := by
  have heq : (fun u : ℝ × ℝ × ℝ => X (u.1, r • u.2)) = X ∘ scaleCLM r := by
    funext u; simp [scaleCLM_apply]
  rw [heq, fderiv_comp u (product_differentiableAt hX (scale_mapsTo hr0 hr1 hu))
    (scaleCLM r).differentiableAt, (scaleCLM r).fderiv]

/-- **Shrinking.** `X(v, r z)` is an orbit product for `0 < r ≤ 1`. -/
theorem shrink_product (hX : IsOrbitProduct U Φ x X) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsOrbitProduct U Φ x (fun u : ℝ × ℝ × ℝ => X (u.1, r • u.2)) := by
  have heq : (fun u : ℝ × ℝ × ℝ => X (u.1, r • u.2)) = X ∘ scaleCLM r := by
    funext u; simp [scaleCLM_apply]
  have hsm : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => X (u.1, r • u.2)) solidCover := by
    rw [heq]
    exact hX.smooth.comp (scaleCLM r).contDiff.contDiffOn (scale_mapsTo hr0 hr1)
  have hbij : ∀ u ∈ solidCover,
      Function.Bijective (fderiv ℝ (fun u : ℝ × ℝ × ℝ => X (u.1, r • u.2)) u) := by
    intro u hu
    rw [fderiv_scale hr0 hr1 hX hu]
    exact (hX.bijective_deriv _ (scale_mapsTo hr0 hr1 hu)).comp (scale_bijective hr0)
  refine ⟨hsm, isOpen_image_solidCover hsm hbij, ?_, ?_, hbij, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hX.subset ⟨(u.1, r • u.2), scale_mem hr0 hr1 (z := u.2) hu, rfl⟩
  · show X (0, r • ((0 : ℝ), (0 : ℝ))) = x
    rw [show r • ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) by simp]
    exact hX.base
  · intro u hu w hw
    rw [hX.fibers (u.1, r • u.2) (scale_mem hr0 hr1 (z := u.2) hu) (w.1, r • w.2)
      (scale_mem hr0 hr1 (z := w.2) hw)]
    simp only
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨smul_right_injective _ hr0.ne' h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  · intro z hz v t
    exact hX.equivariant (r • z) (scale_mem hr0 hr1 hz) v t

end Shrink

/-! ### The Hessian -/

section Hessian

variable {f : E3 → ℝ} {x : E3}

/-- `⟨u, H v⟩ = D²f(x)(v)(u)` (see `PrimitiveRankHessian`). -/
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

private theorem minSmoothness_two_le_top' : minSmoothness ℝ 2 ≤ ∞ := by
  simp [minSmoothness_of_isRCLikeNormedField]

/-- The Hessian of a smooth function is symmetric. -/
theorem hessian_symm (hf : ContDiffAt ℝ ∞ f x) (u v : E3) :
    inner ℝ (primitiveHessian f x u) v = inner ℝ (primitiveHessian f x v) u := by
  have hg : DifferentiableAt ℝ (gradient f) x := by
    have : gradient f = fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f y) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [real_inner_comm, inner_hessian hg hd, real_inner_comm, inner_hessian hg hd]
  exact (hf.isSymmSndFDerivAt minSmoothness_two_le_top' v u).symm

/-- An operator of rank at most one is a multiple of one vector. -/
theorem exists_rank_one {H : E3 →L[ℝ] E3}
    (h : Module.finrank ℝ (LinearMap.range H.toLinearMap) ≤ 1) :
    ∃ e : E3, ∀ v : E3, ∃ c : ℝ, H v = c • e := by
  obtain ⟨⟨e, he⟩, hall⟩ := finrank_le_one_iff.1 h
  refine ⟨e, fun v => ?_⟩
  obtain ⟨c, hc⟩ := hall ⟨H v, LinearMap.mem_range_self _ v⟩
  exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩

end Hessian

/-! ### The linearized disk velocity -/

section Assembly

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
  {x : E3} {X : ℝ × ℝ × ℝ → E3} {q j : ℝ × ℝ → ℝ} {Z : ℝ × ℝ → ℝ × ℝ}

theorem disk_zero_mem : ((0 : ℝ), (0 : ℝ)) ∈ orbitDisk := by simp [orbitDisk]

/-- Differentiating `j ω(Z, w) = -dP(w)` at the center, where `Z = 0` and `∇Ψ = 0`. -/
theorem area_linearization (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a) (hcrit : fderiv ℝ Ψ x = 0)
    (hXp : IsOrbitProduct U Φ x X) (hP : HasHamiltonianProjection B K Ψ X q j Z)
    (u w : ℝ × ℝ) :
    j (0, 0) * ((fderiv ℝ Z (0, 0) u).1 * w.2 - (fderiv ℝ Z (0, 0) u).2 * w.1) =
      -inner ℝ (primitiveHessian Ψ x (fderiv ℝ X (0, 0, 0) (0, u)))
        (fderiv ℝ X (0, 0, 0) (0, w)) := by
  have hU : IsOpen U := hF.equilibrium.isOpen
  have h00 := disk_zero_mem
  have hnhds : orbitDisk ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := isOpen_orbitDisk.mem_nhds h00
  have hxU : x ∈ U := hXp.base ▸ product_mem hXp (u := (0, 0, 0)) h00
  let ℓ : ℝ × ℝ →L[ℝ] ℝ :=
    w.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - w.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓapp : ∀ p : ℝ × ℝ, ℓ p = p.1 * w.2 - p.2 * w.1 := fun p => by
    simp only [ℓ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  -- the two sides agree near the center
  have hEq : (fun z => -inner ℝ (gradient Ψ (X (0, z))) (fderiv ℝ X (0, z) (0, w))) =ᶠ[𝓝 (0, 0)]
      fun z => j z * ℓ (Z z) := by
    filter_upwards [hnhds] with z hz
    have hy : X (0, z) ∈ U := product_mem hXp (u := (0, z)) hz
    have hΨd : DifferentiableAt ℝ Ψ (X (0, z)) :=
      (hX.primitive.smooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hd : HasFDerivAt (diskPrimitive X Ψ) ((fderiv ℝ Ψ (X (0, z))).comp
        ((fderiv ℝ X (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) z := by
      have h1 : HasFDerivAt (fun z : ℝ × ℝ => ((0 : ℝ), z))
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z := hasFDerivAt_prodMk_right 0 z
      have h2 := (product_differentiableAt hXp (u := (0, z)) hz).hasFDerivAt.comp z h1
      exact hΨd.hasFDerivAt.comp z h2
    have hh := hP.hamiltonian z hz w
    rw [hd.fderiv] at hh
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hh
    rw [fderiv_eq_inner_gradient] at hh
    rw [hℓapp, hh]
  -- derivative of the left side
  have hjd : DifferentiableAt ℝ j (0, 0) :=
    (hP.density_smooth.contDiffAt hnhds).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ Z (0, 0) :=
    (hP.projected_smooth.contDiffAt hnhds).differentiableAt (by simp)
  have hD₁ := hjd.hasFDerivAt.fun_mul (ℓ.hasFDerivAt.comp ((0 : ℝ), (0 : ℝ)) hZd.hasFDerivAt)
  -- derivative of the right side
  have hσ : HasFDerivAt (fun z : ℝ × ℝ => X (0, z))
      ((fderiv ℝ X (0, 0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (0, 0) :=
    (product_differentiableAt hXp (u := (0, 0, 0)) h00).hasFDerivAt.comp ((0 : ℝ), (0 : ℝ))
      (hasFDerivAt_prodMk_right 0 ((0 : ℝ), (0 : ℝ)))
  have hgd : DifferentiableAt ℝ (gradient Ψ) x :=
    ((contDiffOn_gradient hX.primitive.smooth hU).contDiffAt (hU.mem_nhds hxU)).differentiableAt
      (by simp)
  have hg : HasFDerivAt (fun z : ℝ × ℝ => gradient Ψ (X (0, z)))
      ((primitiveHessian Ψ x).comp
        ((fderiv ℝ X (0, 0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) (0, 0) := by
    have hg' : HasFDerivAt (gradient Ψ) (primitiveHessian Ψ x) (X (0, (0 : ℝ), (0 : ℝ))) := by
      rw [hXp.base]; exact hgd.hasFDerivAt
    exact hg'.comp ((0 : ℝ), (0 : ℝ)) hσ
  have hLd : DifferentiableAt ℝ (fun z : ℝ × ℝ => fderiv ℝ X (0, z)) (0, 0) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ X) solidCover :=
      hXp.smooth.fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)
    have h1 : DifferentiableAt ℝ (fderiv ℝ X) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      (hfd.contDiffAt
        (CoreAction.isOpen_solidCover.mem_nhds (show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ solidCover
          from h00))).differentiableAt (by simp)
    exact h1.comp ((0 : ℝ), (0 : ℝ))
      (hasFDerivAt_prodMk_right (0 : ℝ) ((0 : ℝ), (0 : ℝ))).differentiableAt
  have hv := hLd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), w) ((0 : ℝ), (0 : ℝ)))
  have hD₂ := (hg.inner ℝ hv).neg
  have huniq := (hD₁.congr_of_eventuallyEq hEq).unique hD₂
  have key := congrArg (fun L => L u) huniq
  have hgrad0 : gradient Ψ (X (0, (0 : ℝ), (0 : ℝ))) = 0 := by
    rw [hXp.base]; simp [gradient, hcrit]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.inr_apply, Function.comp_apply,
    hP.center, map_zero, smul_eq_mul, zero_mul, add_zero, hgrad0, inner_zero_left,
    zero_add] at key
  rw [← hℓapp]
  exact key

/-- **The nilpotent projection** at a critical point of rank at most one. -/
theorem nilpotent_product (hF : IsAngularFilling U Γ B p s I)
    (hX : IsExtendedAngularAction U Γ B s I Φ K Ψ A a)
    (hx : x ∈ U) (hcrit : fderiv ℝ Ψ x = 0) (hrank : primitiveRank Ψ x ≤ 1) :
    HasNilpotentProjection U B Φ K Ψ x := by
  have hU : IsOpen U := hF.equilibrium.isOpen
  have hΦ : IsFreeCircleAction U Φ K := hX.action
  have h00 := disk_zero_mem
  obtain ⟨X₁, hX₁, -⟩ := CoreAction.exists_orbitProduct' U Φ K hU hΦ x hx U hU
    (fun v => hΦ.mem hx v)
  obtain ⟨q₁, j₁, Z₁, hP₁⟩ := hamiltonianProjection_of hF hX hx hcrit hX₁
  -- the speed is nonzero at the center
  have hq₁0 : q₁ (0, 0) ≠ 0 := by
    intro h0
    have hfield := hP₁.field (0, 0) h00 0
    rw [hP₁.center, h0, show ((0 : ℝ), (0 : ℝ × ℝ)) = (0 : ℝ × ℝ × ℝ) from rfl, map_zero]
      at hfield
    exact boozerField_ne_zero hF (product_mem hX₁ (u := (0, 0, 0)) h00) hfield
  -- and on a small disk
  have hq₁c : ContinuousAt q₁ (0, 0) :=
    (hP₁.speed_smooth.contDiffAt (isOpen_orbitDisk.mem_nhds h00)).continuousAt
  obtain ⟨δ, hδ, hδq⟩ := Metric.eventually_nhds_iff.1 (hq₁c.eventually_ne hq₁0)
  set r : ℝ := min 1 (δ / 2) with hr
  have hr0 : 0 < r := lt_min one_pos (half_pos hδ)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hXp := shrink_product hX₁ hr0 hr1
  obtain ⟨q, j, Z, hP⟩ := hamiltonianProjection_of hF hX hx hcrit hXp
  -- the speed of the shrunk product
  have hqz : ∀ z ∈ orbitDisk, q z = q₁ (r • z) := by
    intro z hz
    have hrz := scale_mem hr0 hr1 hz
    have e1 := hP.field z hz 0
    have e2 := hP₁.field (r • z) hrz 0
    rw [fderiv_scale hr0 hr1 hX₁ (u := (0, z)) hz, ContinuousLinearMap.comp_apply,
      scaleCLM_apply, scaleCLM_apply] at e1
    have := (hX₁.bijective_deriv (0, r • z) hrz).1 (e1.symm.trans e2)
    exact congrArg Prod.fst this
  refine ⟨_, q, j, Z, hXp, hP, fun z hz => ?_, ?_⟩
  · rw [hqz z hz]
    apply hδq
    show dist (r • z) 0 < δ
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have hz1 : ‖z‖ < 1 := CoreAction.norm_lt_one_of_mem_solidCover (u := (0, z)) hz
    calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz1.le hr0.le
      _ < δ := by rw [mul_one]; exact hrδ
  · -- `D(Z/q)(0)` squares to zero
    have hq0 : q (0, 0) ≠ 0 := by
      rw [hqz _ h00, show r • ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) by simp]
      exact hq₁0
    have hnhds : orbitDisk ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := isOpen_orbitDisk.mem_nhds h00
    have hqd : DifferentiableAt ℝ q (0, 0) :=
      (hP.speed_smooth.contDiffAt hnhds).differentiableAt (by simp)
    have hZd : DifferentiableAt ℝ Z (0, 0) :=
      (hP.projected_smooth.contDiffAt hnhds).differentiableAt (by simp)
    have hD : fderiv ℝ (fun z => (q z)⁻¹ • Z z) (0, 0) = (q (0, 0))⁻¹ • fderiv ℝ Z (0, 0) := by
      have hqi : DifferentiableAt ℝ (fun z => (q z)⁻¹) (0, 0) := hqd.inv hq0
      rw [fderiv_fun_smul hqi hZd, hP.center]
      refine ContinuousLinearMap.ext fun v => ?_
      simp
    -- the quadratic form of the Hessian on the disk
    set Xs : ℝ × ℝ × ℝ → E3 := fun u : ℝ × ℝ × ℝ => X₁ (u.1, r • u.2) with hXs
    set α : ℝ × ℝ → E3 := fun u => fderiv ℝ Xs (0, 0, 0) (0, u) with hα
    have hΨx : ContDiffAt ℝ ∞ Ψ x := hX.primitive.smooth.contDiffAt (hU.mem_nhds hx)
    obtain ⟨e, he⟩ := exists_rank_one hrank
    have hsymm : inner ℝ (primitiveHessian Ψ x (α (1, 0))) (α (0, 1)) =
        inner ℝ (primitiveHessian Ψ x (α (0, 1))) (α (1, 0)) :=
      hessian_symm hΨx _ _
    have hdet : inner ℝ (primitiveHessian Ψ x (α (1, 0))) (α (1, 0)) *
          inner ℝ (primitiveHessian Ψ x (α (0, 1))) (α (0, 1)) =
        inner ℝ (primitiveHessian Ψ x (α (1, 0))) (α (0, 1)) *
          inner ℝ (primitiveHessian Ψ x (α (0, 1))) (α (1, 0)) := by
      obtain ⟨c₁, hc₁⟩ := he (α (1, 0))
      obtain ⟨c₂, hc₂⟩ := he (α (0, 1))
      rw [hc₁, hc₂, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
      ring
    have hM2 := sq_zero_of_area (M := fderiv ℝ Z (0, 0))
      (S := fun u w => inner ℝ (primitiveHessian Ψ x (α u)) (α w)) (j₀ := j (0, 0))
      (hP.nonzero _ h00) (fun u w => area_linearization hF hX hcrit hXp hP u w) hsymm hdet
    dsimp only
    intro v
    rw [hD]
    simp only [ContinuousLinearMap.smul_apply, map_smul, hM2, smul_zero]

end Assembly

end QS.SingularDefect
