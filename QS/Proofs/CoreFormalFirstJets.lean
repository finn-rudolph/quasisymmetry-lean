module

public import QS.Proofs.CoreFormalInput
public import QS.Proofs.CoreFormalCircle
public import QS.Proofs.CoreFormalStart
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! First-order jets of `W = K − R` on the core.

On the abstract input, at every point `x` of the circle, with `M = DW(x)`:

* `fderiv_rotation_eq_zero_of_vanish`: a function vanishing on `Γ` has zero derivative along
  the tangent `R(x)`. Hence `M R(x) = 0` (`fderiv_W_rotation`).
* `inner_rotation_fderiv_W`: `⟨R(x), M w⟩ = 0`, the azimuthal component `b₁ = 0`, from (80) the
  strain identity.
* `strain_deriv`: the derivative of the strain identity at a core point, where `h` and `dΨ`
  vanish.
* `inner_radial_fderiv_W`: `⟨x − o, M w⟩ = 0`, the radial component `u₁ = 0`, from the
  azimuthal row of the derivative of the strain identity.
* `fderiv_W_eq`: with `div W = 0`, `M w = ⟨x − o, w⟩ σ(x) n` for the shear
  `σ(x) = ⟨n, M(x − o)⟩ / r²`, the form `Z₁ = f(φ) x`. -/

namespace QS

namespace CoreFormal

open scoped ContDiff Topology

/-- The shear coefficient of the first-order part of `K − R` at a core point. -/
@[expose] public noncomputable def shear (o n : E3) (r : ℝ) (K : E3 → E3) (x : E3) : ℝ :=
  inner ℝ n (fderiv ℝ (K - rotationField o n) x (x - o)) / r ^ 2

public theorem contDiff_rotationField (o n : E3) : ContDiff ℝ ∞ (rotationField o n) := by
  have h : rotationField o n = fun y => crossL n y - crossL n o := by
    funext y
    simp only [rotationField, crossL_apply, cross_sub_right']
  rw [h]
  exact (crossL n).contDiff.sub contDiff_const

/-- A function vanishing on the circle has zero derivative along the rotation. -/
public theorem fderiv_rotation_eq_zero_of_vanish {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Γ : Set E3} {o n : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o n r) {f : E3 → F}
    (hf : ∀ y ∈ Γ, f y = 0) {x : E3} (hx : x ∈ Γ) (hd : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (rotationField o n x) = 0 := by
  have hc := hasDerivAt_circ_zero hΓ.1 (perp_of_mem hΓ hx)
  have h1 : HasDerivAt (f ∘ circ o n x) (fderiv ℝ f x (rotationField o n x)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (circ_zero o n x).symm
  have h2 : f ∘ circ o n x = fun _ => 0 := funext fun t => hf _ (circ_mem hΓ hx t)
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const 0 0)

variable {U Γ : Set E3} {o n : E3} {r : ℝ} {B K : E3 → E3} {Ψ h : E3 → ℝ} {Φ : ℝ → E3 → E3}

namespace Input

public theorem smooth_W (hin : Input U Γ o n r B K Ψ h Φ) :
    ContDiffOn ℝ ∞ (K - rotationField o n) U :=
  hin.action.generator_smooth.sub (contDiff_rotationField o n).contDiffOn

public theorem contDiffAt_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (K - rotationField o n) x :=
  hin.smooth_W.contDiffAt (hin.isOpen.mem_nhds hx)

public theorem differentiableAt_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ (K - rotationField o n) x :=
  (hin.contDiffAt_W hx).differentiableAt (by simp)

public theorem differentiableAt_fderiv_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3}
    (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ (K - rotationField o n)) x :=
  ((hin.contDiffAt_W hx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

public theorem symm_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) (v w : E3) :
    fderiv ℝ (fderiv ℝ (K - rotationField o n)) x v w =
      fderiv ℝ (fderiv ℝ (K - rotationField o n)) x w v :=
  (hin.contDiffAt_W hx).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w

public theorem differentiableAt_B (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ B x :=
  (hin.field_smooth.contDiffAt (hin.isOpen.mem_nhds hx)).differentiableAt (by simp)

public theorem differentiableAt_h (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ h x :=
  (hin.defect_smooth.contDiffAt (hin.isOpen.mem_nhds hx)).differentiableAt (by simp)

public theorem differentiableAt_fderiv_Ψ (hin : Input U Γ o n r B K Ψ h Φ) {x : E3}
    (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
  ((hin.primitive.smooth.contDiffAt (hin.isOpen.mem_nhds hx)).fderiv_right (m := 1)
    (by simp)).differentiableAt (by simp)

public theorem W_eq_zero (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ) :
    (K - rotationField o n) x = 0 := by
  rw [Pi.sub_apply, hin.core_value x hx, sub_self]

public theorem fderiv_W_sub (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) :
    fderiv ℝ (K - rotationField o n) x = fderiv ℝ K x - crossL n := by
  have hK : DifferentiableAt ℝ K x :=
    (hin.action.generator_smooth.contDiffAt (hin.isOpen.mem_nhds hx)).differentiableAt (by simp)
  exact (hK.hasFDerivAt.sub (hasFDerivAt_rotationField o n x)).fderiv

/-- The primitive is critical on the core. -/
public theorem fderiv_Ψ_eq_zero (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ Ψ x = 0 := by
  obtain ⟨c, _, hc⟩ := hin.core_parallel
  ext1 w
  rw [fderiv_eq_inner_gradient, hin.primitive.gradient_eq x (hin.subset hx), hc x hx,
    cross_smul_left, cross_self_eq_zero, smul_zero, inner_zero_left,
    zero_apply]

/-- `M R(x) = 0` on the core. -/
public theorem fderiv_W_rotation (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (K - rotationField o n) x (rotationField o n x) = 0 :=
  fderiv_rotation_eq_zero_of_vanish hin.circle (fun _ hy => hin.W_eq_zero hy) hx
    (hin.differentiableAt_W (hin.subset hx))

/-- `b₁ = 0`: the tangential component of the first-order part vanishes. -/
public theorem inner_rotation_fderiv_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ)
    (w : E3) : inner ℝ (rotationField o n x) (fderiv ℝ (K - rotationField o n) x w) = 0 := by
  obtain ⟨c, hc0, hc⟩ := hin.core_parallel
  have hs := hin.strain x (hin.subset hx) w
  rw [hin.core_defect x hx, neg_zero, zero_mul, hc x hx, hin.core_value x hx, map_smul,
    hin.fderiv_W_rotation hx, smul_zero, inner_zero_left, zero_add, real_inner_smul_left] at hs
  exact (mul_eq_zero.mp hs).resolve_left hc0.ne'

/-- The derivative of the strain identity at a core point, where `h = 0` and `dΨ = 0`. -/
public theorem strain_deriv (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ) (v w : E3) :
    inner ℝ (fderiv ℝ (fderiv ℝ (K - rotationField o n)) x v (B x)) w +
      inner ℝ (fderiv ℝ (K - rotationField o n) x (fderiv ℝ B x v)) w +
      inner ℝ (fderiv ℝ B x v) (fderiv ℝ (K - rotationField o n) x w) +
      inner ℝ (B x) (fderiv ℝ (fderiv ℝ (K - rotationField o n)) x v w) = 0 := by
  set W := K - rotationField o n with hWdef
  have hxU := hin.subset hx
  set ℓ : ℝ → E3 := fun t => x + t • v with hℓdef
  have hℓ : HasDerivAt ℓ v 0 := by
    simpa [hℓdef] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hℓ0 : ℓ 0 = x := by simp [hℓdef]
  have hDW : HasDerivAt (fun t => fderiv ℝ W (ℓ t)) (fderiv ℝ (fderiv ℝ W) x v) 0 :=
    (hin.differentiableAt_fderiv_W hxU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have hB : HasDerivAt (fun t => B (ℓ t)) (fderiv ℝ B x v) 0 :=
    (hin.differentiableAt_B hxU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have hh : HasDerivAt (fun t => h (ℓ t)) (fderiv ℝ h x v) 0 :=
    (hin.differentiableAt_h hxU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have hDΨ : HasDerivAt (fun t => fderiv ℝ Ψ (ℓ t)) (fderiv ℝ (fderiv ℝ Ψ) x v) 0 :=
    (hin.differentiableAt_fderiv_Ψ hxU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have h1 := (hDW.clm_apply hB).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have h2 := hB.inner ℝ (hDW.clm_apply (hasDerivAt_const (0 : ℝ) w))
  have h3 := hh.mul (hDΨ.clm_apply (hasDerivAt_const (0 : ℝ) w))
  have htot := (h1.add h2).add h3
  have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t =>
      inner ℝ (fderiv ℝ W (ℓ t) (B (ℓ t))) w + inner ℝ (B (ℓ t)) (fderiv ℝ W (ℓ t) w) +
        h (ℓ t) * fderiv ℝ Ψ (ℓ t) w := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ t ∈ U :=
      hℓ.continuousAt.preimage_mem_nhds (by rw [hℓ0]; exact hin.isOpen.mem_nhds hxU)
    filter_upwards [hmem] with t ht
    have := hin.strain (ℓ t) ht w
    linarith
  have hzero := (htot.congr_of_eventuallyEq hev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [hℓ0, hin.core_defect x hx, hin.fderiv_Ψ_eq_zero hx, map_zero, inner_zero_right,
    zero_apply, mul_zero, zero_mul, add_zero, zero_add,
    inner_add_left] at hzero
  linarith

/-- `u₁ = 0`: the radial component of the first-order part vanishes. -/
public theorem inner_radial_fderiv_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ)
    (v : E3) : inner ℝ (x - o) (fderiv ℝ (K - rotationField o n) x v) = 0 := by
  set W := K - rotationField o n with hWdef
  set τ := rotationField o n x with hτ
  have hxU := hin.subset hx
  obtain ⟨c, hc0, hc⟩ := hin.core_parallel
  have hBx : B x = c • τ := by rw [hc x hx, hin.core_value x hx]
  -- the azimuthal row of the derivative of the strain identity
  have h1 : inner ℝ τ (fderiv ℝ (fderiv ℝ W) x τ v) = 0 := by
    have hs := hin.strain_deriv hx v τ
    rw [hBx, map_smul, hin.fderiv_W_rotation hx, inner_zero_right, add_zero,
      real_inner_comm τ (fderiv ℝ W x _), hin.inner_rotation_fderiv_W hx, add_zero,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm τ] at hs
    have : inner ℝ τ (fderiv ℝ (fderiv ℝ W) x v τ) = 0 := by
      have h2 : c * (2 * inner ℝ τ (fderiv ℝ (fderiv ℝ W) x v τ)) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hc0.ne'
      · linarith
    rwa [hin.symm_W hxU v τ] at this
  -- the tangential derivative of `⟨R, M v⟩ = 0` along the circle
  have hp := perp_of_mem hin.circle hx
  have hcirc := hasDerivAt_circ_zero hin.circle.1 hp
  have hR : HasDerivAt (fun t => rotationField o n (circ o n x t)) (crossL n τ) 0 :=
    (hasFDerivAt_rotationField o n x).comp_hasDerivAt_of_eq 0 hcirc (circ_zero o n x).symm
  have hDW : HasDerivAt (fun t => fderiv ℝ W (circ o n x t)) (fderiv ℝ (fderiv ℝ W) x τ) 0 :=
    (hin.differentiableAt_fderiv_W hxU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcirc
      (circ_zero o n x).symm
  have hg := hR.inner ℝ (hDW.clm_apply (hasDerivAt_const (0 : ℝ) v))
  have hfun : (fun t => inner ℝ (rotationField o n (circ o n x t))
      (fderiv ℝ W (circ o n x t) v)) = fun _ => (0 : ℝ) :=
    funext fun t => hin.inner_rotation_fderiv_W (circ_mem hin.circle hx t) v
  rw [hfun] at hg
  have h2 := hg.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hcross : cross n τ = -(x - o) := cross_rotationField hin.circle.1 hp
  simp only [circ_zero, map_zero, add_zero, crossL_apply, ← hτ,
    hcross, inner_neg_left, h1, zero_add, neg_eq_zero] at h2
  exact h2

/-- `div W = 0` in coordinates. -/
public theorem trace_fderiv_W (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ U) :
    ∑ i : Fin 3, fderiv ℝ (K - rotationField o n) x (EuclideanSpace.single i 1) i = 0 := by
  have hK := hin.solenoidal x hx
  simp only [divergence, partialDeriv] at hK
  rw [hin.fderiv_W_sub hx]
  simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, hK]
  simp [Fin.sum_univ_three, crossL_apply, cross_apply_zero, cross_apply_one, cross_apply_two]

/-- The first-order part of `K − R` on the core is a shear `⟨x − o, w⟩ σ(x) n`. -/
public theorem fderiv_W_eq (hin : Input U Γ o n r B K Ψ h Φ) {x : E3} (hx : x ∈ Γ) (w : E3) :
    fderiv ℝ (K - rotationField o n) x w = (inner ℝ (x - o) w * shear o n r K x) • n := by
  set M := fderiv ℝ (K - rotationField o n) x with hM
  set τ := rotationField o n x with hτ
  have hr : r ≠ 0 := hin.circle.2.1.ne'
  have hnormal : ∀ u, M u = inner ℝ n (M u) • n := by
    intro u
    conv_lhs => rw [frame_expand hin.circle hx (M u)]
    rw [hin.inner_radial_fderiv_W hx, hin.inner_rotation_fderiv_W hx]
    simp
  have hMn : M n = 0 := by
    have htr := trace_circle_frame hin.circle hx M
    rw [hin.trace_fderiv_W (hin.subset hx), hin.inner_radial_fderiv_W hx,
      hin.inner_rotation_fderiv_W hx] at htr
    have h0 : inner ℝ n (M n) = 0 := by simpa using htr.symm
    rw [hnormal n, h0, zero_smul]
  have hMτ : M τ = 0 := hin.fderiv_W_rotation hx
  conv_lhs => rw [frame_expand hin.circle hx w]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hMn, hMτ, smul_zero, smul_zero, add_zero,
    add_zero, hnormal (x - o), smul_smul, shear]
  congr 1
  field_simp
  rfl

end Input

end CoreFormal

end QS
