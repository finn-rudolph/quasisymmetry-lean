module

public import QS.Proofs.DefiniteDiskLocal
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.DefiniteDiskTopology
import QS.Proofs.AxialStrengthAxis
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The direction of `db(0)`: a constant rotation of the disk.

* `rotated d c s` is `X(l, R z)`, `b(R z)`, `β(l, R z)` for the rotation `R = [[c, -s], [s, c]]`,
  with the same flux functions. `isLocalDisk_rotated`: the local clauses are invariant, because
  `u du + v dv`, `u dv - v du`, `u ∂_v - v ∂_u` and the Jacobian are.
* `fderiv_strength_ne_zero`: `db(0) ≠ 0`. On the axis `d|B|² = 2F₀ κ·dx` (`AxialStrength`),
  `κ ⊥ B`, and `κ ≠ 0` (`CoreActionExtension`), so `κ` would be orthogonal to `X_l, X_u, X_v`.
* `exists_linear`: a rotation makes `db(0) = κ du`, with `κ = |db(0)| > 0`. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff Topology

/-! ### The rotation -/

/-- `z ↦ (c u - s v, s u + c v)`. -/
noncomputable def rzLin (c s : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (c * z.1 - s * z.2, s * z.1 + c * z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp <;> ring

noncomputable def rz (c s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap (rzLin c s)

theorem rz_apply (c s : ℝ) (z : ℝ × ℝ) : rz c s z = (c * z.1 - s * z.2, s * z.1 + c * z.2) :=
  rfl

/-- `(l, z) ↦ (l, R z)`. -/
noncomputable def rotCLM (c s : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (rz c s)

theorem rotCLM_apply (c s : ℝ) (y : ℝ × ℝ × ℝ) : rotCLM c s y = (y.1, rz c s y.2) := rfl

variable {c s : ℝ}

theorem rz_rz (hcs : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) : rz c (-s) (rz c s z) = z := by
  simp only [rz_apply]
  ext
  · linear_combination z.1 * hcs
  · linear_combination z.2 * hcs

theorem rz_rz' (hcs : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) : rz c s (rz c (-s) z) = z := by
  simp only [rz_apply]
  ext
  · linear_combination z.1 * hcs
  · linear_combination z.2 * hcs

theorem rz_injective (hcs : c ^ 2 + s ^ 2 = 1) {z z' : ℝ × ℝ} (h : rz c s z = rz c s z') :
    z = z' := by
  rw [← rz_rz hcs z, h, rz_rz hcs z']

noncomputable def rzEquiv (hcs : c ^ 2 + s ^ 2 = 1) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (rz c s) (rz c (-s)) (rz_rz hcs) (rz_rz' hcs)

noncomputable def rotEquiv (hcs : c ^ 2 + s ^ 2 = 1) : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (rotCLM c s) (rotCLM c (-s))
    (fun y => by rw [rotCLM_apply, rotCLM_apply, rz_rz hcs])
    (fun y => by rw [rotCLM_apply, rotCLM_apply, rz_rz' hcs])

theorem psi_rz (hcs : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) : ψ (rz c s z) = ψ z := by
  simp only [ψ, q, rz_apply]
  linear_combination (z.1 ^ 2 + z.2 ^ 2) / 2 * hcs

/-- The disk in rotated transverse coordinates; the flux functions are unchanged. -/
noncomputable def rotated (d : BoozerDisk) (c s : ℝ) : BoozerDisk :=
  { d with
    X := fun y => d.X (rotCLM c s y)
    b := fun z => d.b (rz c s z)
    β := fun y => d.β (rotCLM c s y) }

variable {d : BoozerDisk}

theorem rz_mem (hcs : c ^ 2 + s ^ 2 = 1) {z : ℝ × ℝ} (hz : z ∈ d.disk) : rz c s z ∈ d.disk := by
  show ψ (rz c s z) < d.δ
  rw [psi_rz hcs]
  exact hz

theorem rot_mem (hcs : c ^ 2 + s ^ 2 = 1) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    rotCLM c s y ∈ d.domain :=
  ⟨trivial, rz_mem hcs hy.2⟩

theorem fderiv_X_rotated (hcs : c ^ 2 + s ^ 2 = 1) (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ (rotated d c s).X y v = fderiv ℝ d.X (rotCLM c s y) (rotCLM c s v) := by
  have h : (rotated d c s).X = d.X ∘ (rotEquiv hcs : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) := rfl
  rw [h, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem Xl_rotated (hcs : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ × ℝ) :
    (rotated d c s).Xl y = d.Xl (rotCLM c s y) := by
  rw [Xl, fderiv_X_rotated hcs, Xl]
  congr 1
  ext <;> simp [rotCLM_apply, rz_apply]

theorem Xu_rotated (hcs : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ × ℝ) :
    (rotated d c s).Xu y = c • d.Xu (rotCLM c s y) + s • d.Xv (rotCLM c s y) := by
  rw [Xu, fderiv_X_rotated hcs, Xu, Xv]
  have : rotCLM c s ((0, 1, 0) : ℝ × ℝ × ℝ) =
      c • ((0, 1, 0) : ℝ × ℝ × ℝ) + s • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp [rotCLM_apply, rz_apply]
  rw [this, map_add, map_smul, map_smul]

theorem Xv_rotated (hcs : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ × ℝ) :
    (rotated d c s).Xv y = (-s) • d.Xu (rotCLM c s y) + c • d.Xv (rotCLM c s y) := by
  rw [Xv, fderiv_X_rotated hcs, Xu, Xv]
  have : rotCLM c s ((0, 0, 1) : ℝ × ℝ × ℝ) =
      (-s) • ((0, 1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp [rotCLM_apply, rz_apply]
  rw [this, map_add, map_smul, map_smul]

/-- The triple product of a rotated pair. -/
theorem inner_rot_cross (hcs : c ^ 2 + s ^ 2 = 1) (a b l : E3) :
    inner ℝ (c • a + s • b) (cross ((-s) • a + c • b) l) = inner ℝ a (cross b l) := by
  have e1 : inner ℝ a (cross a l) = 0 := by rw [real_inner_comm]; exact inner_cross_self_left a l
  have e2 : inner ℝ b (cross b l) = 0 := by rw [real_inner_comm]; exact inner_cross_self_left b l
  have e3 : inner ℝ b (cross a l) = -inner ℝ a (cross b l) := by
    rw [real_inner_comm, inner_cross_eq, cross_swap l b, inner_neg_right]
  simp only [cross_add_left, cross_smul_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, e1, e2, e3]
  linear_combination inner ℝ a (cross b l) * hcs

theorem S_rotated (hcs : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ × ℝ) :
    (rotated d c s).S y = d.S (rotCLM c s y) := by
  rw [S, Xu_rotated hcs, Xv_rotated hcs, Xl_rotated hcs, inner_rot_cross hcs, S]

theorem W_rotated (hcs : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ × ℝ) :
    (rotated d c s).W y = d.W (rotCLM c s y) := by
  rw [W, W, Xl_rotated hcs, Xu_rotated hcs, Xv_rotated hcs]
  have hψ : ψ (rotCLM c s y).2 = ψ y.2 := psi_rz hcs y.2
  rw [hψ]
  show _ = _ + d.omega (ψ y.2) • ((rz c s y.2).1 • d.Xv (rotCLM c s y) -
    (rz c s y.2).2 • d.Xu (rotCLM c s y))
  congr 2
  simp only [rz_apply]
  module

theorem axis_rotated : (rotated d c s).axis = d.axis := by
  funext l
  show d.X (rotCLM c s (l, 0)) = d.X (l, 0)
  congr 1
  ext <;> simp [rotCLM_apply, rz_apply]

variable {U Γ : Set E3} {B : E3 → E3} {p s' : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

/-- The local clauses are invariant under a constant rotation of the disk. -/
theorem isLocalDisk_rotated (hcs : c ^ 2 + s ^ 2 = 1) (h : IsLocalDisk U Γ B p Φ d) :
    IsLocalDisk U Γ B p Φ (rotated d c s) where
  flux_pos := h.flux_pos
  g_pos := h.g_pos
  smooth := h.smooth.comp (rotCLM c s).contDiff.contDiffOn (fun _ hy => rot_mem hcs hy)
  image := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.image ⟨_, rot_mem hcs hy, rfl⟩
  fibers y hy y' hy' := by
    have := h.fibers _ (rot_mem hcs hy) _ (rot_mem hcs hy')
    change d.X (rotCLM c s y) = d.X (rotCLM c s y') ↔ _
    rw [this]
    change rz c s y.2 = rz c s y'.2 ∧ (∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period) ↔
      y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨rz_injective hcs h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  positive y hy := by
    rw [S_rotated hcs]
    exact h.positive _ (rot_mem hcs hy)
  base := by
    have : rotCLM c s ((0, 0) : ℝ × ℝ × ℝ) = (0, 0) := by
      ext <;> simp [rotCLM_apply, rz_apply]
    show d.X (rotCLM c s (0, 0)) ∈ Γ
    rw [this]
    exact h.base
  action z hz l t := h.action _ (rz_mem hcs hz) l t
  unit_speed l := by
    rw [axis_rotated]
    exact h.unit_speed l
  smooth_radial :=
    h.smooth_radial.comp (rotCLM c s).contDiff.contDiffOn (fun _ hy => rot_mem hcs hy)
  smooth_G := h.smooth_G
  smooth_I := h.smooth_I
  smooth_J := h.smooth_J
  smooth_speed := h.smooth_speed
  smooth_pressure := h.smooth_pressure
  angular_factor := h.angular_factor
  transverse := h.transverse
  strength y hy := h.strength _ (rot_mem hcs hy)
  pressure y hy := by
    have := h.pressure _ (rot_mem hcs hy)
    change p (d.X (rotCLM c s y)) = d.pPhys (ψ (rz c s y.2)) at this
    rw [psi_rz hcs] at this
    exact this
  contravariant y hy := by
    rw [S_rotated hcs, W_rotated hcs]
    exact h.contravariant _ (rot_mem hcs hy)
  longitudinal y hy := by
    have := h.longitudinal _ (rot_mem hcs hy)
    change inner ℝ (B (d.X (rotCLM c s y))) (d.Xl (rotCLM c s y)) = d.G (ψ (rz c s y.2))
      at this
    rw [psi_rz hcs] at this
    rw [Xl_rotated hcs]
    exact this
  covariant_u y hy := by
    have h1 := h.covariant_u _ (rot_mem hcs hy)
    have h2 := h.covariant_v _ (rot_mem hcs hy)
    change inner ℝ (B (d.X (rotCLM c s y))) (d.Xu (rotCLM c s y)) =
      (rz c s y.2).1 * d.β (rotCLM c s y) - (rz c s y.2).2 * d.J (ψ (rz c s y.2)) at h1
    change inner ℝ (B (d.X (rotCLM c s y))) (d.Xv (rotCLM c s y)) =
      (rz c s y.2).2 * d.β (rotCLM c s y) + (rz c s y.2).1 * d.J (ψ (rz c s y.2)) at h2
    rw [psi_rz hcs] at h1 h2
    rw [Xu_rotated hcs, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    change c * inner ℝ (B (d.X (rotCLM c s y))) (d.Xu (rotCLM c s y)) +
        s * inner ℝ (B (d.X (rotCLM c s y))) (d.Xv (rotCLM c s y)) =
      y.2.1 * d.β (rotCLM c s y) - y.2.2 * d.J (ψ y.2)
    rw [h1, h2]
    simp only [rz_apply]
    linear_combination (y.2.1 * d.β (rotCLM c s y) - y.2.2 * d.J (ψ y.2)) * hcs
  covariant_v y hy := by
    have h1 := h.covariant_u _ (rot_mem hcs hy)
    have h2 := h.covariant_v _ (rot_mem hcs hy)
    change inner ℝ (B (d.X (rotCLM c s y))) (d.Xu (rotCLM c s y)) =
      (rz c s y.2).1 * d.β (rotCLM c s y) - (rz c s y.2).2 * d.J (ψ (rz c s y.2)) at h1
    change inner ℝ (B (d.X (rotCLM c s y))) (d.Xv (rotCLM c s y)) =
      (rz c s y.2).2 * d.β (rotCLM c s y) + (rz c s y.2).1 * d.J (ψ (rz c s y.2)) at h2
    rw [psi_rz hcs] at h1 h2
    rw [Xv_rotated hcs, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    change (-s) * inner ℝ (B (d.X (rotCLM c s y))) (d.Xu (rotCLM c s y)) +
        c * inner ℝ (B (d.X (rotCLM c s y))) (d.Xv (rotCLM c s y)) =
      y.2.2 * d.β (rotCLM c s y) + y.2.1 * d.J (ψ y.2)
    rw [h1, h2]
    simp only [rz_apply]
    linear_combination (y.2.2 * d.β (rotCLM c s y) + y.2.1 * d.J (ψ y.2)) * hcs

theorem fderiv_b_rotated (hcs : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) :
    fderiv ℝ (rotated d c s).b 0 z = fderiv ℝ d.b 0 (rz c s z) := by
  have h : (rotated d c s).b = d.b ∘ (rzEquiv hcs : (ℝ × ℝ) → (ℝ × ℝ)) := rfl
  rw [h, ContinuousLinearEquiv.comp_right_fderiv, map_zero]
  rfl

/-! ### `db(0) ≠ 0` -/

theorem fderiv_strength_ne_zero (hF : IsAngularFilling U Γ B p s' I)
    (hC : HasCoreData U Γ B p s' I Φ K Ψ A a F₀ A₀ Ψ₀) (h : IsLocalDisk U Γ B p Φ d) :
    fderiv ℝ d.b 0 ≠ 0 := by
  intro h0
  have hE := hF.equilibrium
  have hδ := h.flux_pos
  set x₀ := d.X (0, 0) with hx₀
  have hm0 : ((0, 0) : ℝ × ℝ × ℝ) ∈ d.domain := axis_mem_domain hδ 0
  have hxU : x₀ ∈ U := h.image ⟨_, hm0, rfl⟩
  have hxΓ : x₀ ∈ Γ := h.base
  have hBd : DifferentiableAt ℝ B x₀ :=
    (hE.field_smooth.differentiableOn (by simp)).differentiableAt (hE.isOpen.mem_nhds hxU)
  have hB0 := hE.nonzero _ hxU
  have hFd : DifferentiableAt ℝ (strengthSq B) x₀ := hBd.norm_sq ℝ
  have hXd : DifferentiableAt ℝ d.X (0, 0) :=
    (h.smooth.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hm0)
  -- the derivative of `|B|²` along the section `z ↦ X(0, z)`
  have hcomp : HasFDerivAt (fun z : ℝ × ℝ => strengthSq B (d.X (0, z)))
      ((fderiv ℝ (strengthSq B) x₀).comp
        ((fderiv ℝ d.X (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) 0 := by
    have hι : HasFDerivAt (fun z : ℝ × ℝ => ((0 : ℝ), z))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0 : ℝ × ℝ) :=
      hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ × ℝ)
    exact hFd.hasFDerivAt.comp (0 : ℝ × ℝ) (hXd.hasFDerivAt.comp (0 : ℝ × ℝ) hι)
  have hbd : DifferentiableAt ℝ d.b 0 :=
    ((smooth_strength_of hE h.smooth h.image h.strength).differentiableOn
      (by simp)).differentiableAt ((isOpen_disk d).mem_nhds (zero_mem_disk hδ))
  have hsq : HasFDerivAt (fun z : ℝ × ℝ => d.b z ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have := hbd.hasFDerivAt.pow 2
    rw [h0, smul_zero] at this
    exact this
  have heq : (fun z : ℝ × ℝ => strengthSq B (d.X (0, z))) =ᶠ[𝓝 0] fun z => d.b z ^ 2 := by
    filter_upwards [(isOpen_disk d).mem_nhds (zero_mem_disk hδ)] with z hz
    show ‖B (d.X (0, z))‖ ^ 2 = _
    rw [h.strength (0, z) ⟨trivial, hz⟩]
  have hzero := (hcomp.congr_of_eventuallyEq heq.symm).unique hsq
  -- `κ ⊥ X_u, X_v`
  set κv := fieldCurvature B x₀ with hκv
  have hgrad : ∀ w : E3, fderiv ℝ (strengthSq B) x₀ w = (2 * F₀) * inner ℝ κv w := by
    intro w
    rw [fderiv_eq_inner_gradient, hC.axial.gradient_eq _ hxΓ, real_inner_smul_left]
  have hF₀ := hC.axial.positive
  have htr : ∀ v : ℝ × ℝ, inner ℝ κv (v.1 • d.Xu (0, 0) + v.2 • d.Xv (0, 0)) = 0 := by
    intro v
    have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      zero_apply, hgrad, fderiv_X_apply] at this
    have h2 : (2 * F₀) ≠ 0 := by positivity
    simp only [zero_smul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  have hu : inner ℝ κv (d.Xu (0, 0)) = 0 := by simpa using htr (1, 0)
  have hv : inner ℝ κv (d.Xv (0, 0)) = 0 := by simpa using htr (0, 1)
  -- `κ ⊥ X_l`, since `X_l ∥ B` on the axis
  have hl : inner ℝ κv (d.Xl (0, 0)) = 0 := by
    have hB : B x₀ = (d.S (0, 0))⁻¹ • d.Xl (0, 0) := by
      rw [hx₀, h.contravariant _ hm0]
      congr 1
      simp [W]
    have h1 := QS.Axial.inner_fieldCurvature_field hBd hB0
    rw [← hκv, hB, real_inner_smul_right] at h1
    have hS := h.positive _ hm0
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hS.ne')
  -- so `κ = 0`, contradicting positive curvature
  obtain ⟨v₀, hv₀⟩ := LinearMap.range_eq_top.1 (fderiv_X_range (h.positive _ hm0).ne') κv
  have hv₀' : fderiv ℝ d.X (0, 0) v₀ = κv := hv₀
  have hself : inner ℝ κv κv = 0 := by
    calc inner ℝ κv κv = inner ℝ κv (fderiv ℝ d.X (0, 0) v₀) := by rw [hv₀']
      _ = 0 := by
        rw [fderiv_X_apply, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, hl, hu, hv]
        ring
  have hk0 : κv = 0 := by
    rw [real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hself)
  have := hC.curvature_pos _ hxΓ
  rw [← hκv, hk0, norm_zero] at this
  exact lt_irrefl _ this

/-! ### The normalization -/

/-- A constant rotation of the disk makes `db(0) = κ du` with `κ > 0`. -/
theorem exists_linear (hF : IsAngularFilling U Γ B p s' I)
    (hC : HasCoreData U Γ B p s' I Φ K Ψ A a F₀ A₀ Ψ₀) (h : IsLocalDisk U Γ B p Φ d) :
    ∃ (κ : ℝ) (d' : BoozerDisk), 0 < κ ∧ IsLocalDisk U Γ B p Φ d' ∧
      ∀ z : ℝ × ℝ, fderiv ℝ d'.b 0 z = κ * z.1 := by
  set L := fderiv ℝ d.b 0 with hL
  have hne := fderiv_strength_ne_zero hF hC h
  set α := L (1, 0) with hα
  set γ := L (0, 1) with hγ
  have hLz : ∀ z : ℝ × ℝ, L z = α * z.1 + γ * z.2 := by
    intro z
    have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hpos : 0 < α ^ 2 + γ ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg γ]
    have h2 : γ = 0 := by nlinarith [sq_nonneg α, sq_nonneg γ]
    apply hne
    apply ContinuousLinearMap.ext
    intro z
    rw [hLz, h1, h2]
    simp
  set κ := Real.sqrt (α ^ 2 + γ ^ 2) with hκ
  have hκpos : 0 < κ := Real.sqrt_pos.2 hpos
  have hκsq : κ ^ 2 = α ^ 2 + γ ^ 2 := Real.sq_sqrt hpos.le
  have hcs : (α / κ) ^ 2 + (γ / κ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hκsq, div_self (pow_ne_zero 2 hκpos.ne')]
  refine ⟨κ, rotated d (α / κ) (γ / κ), hκpos, isLocalDisk_rotated hcs h, fun z => ?_⟩
  rw [fderiv_b_rotated hcs, ← hL, hLz]
  have hκ0 := hκpos.ne'
  simp only [rz_apply]
  field_simp
  linear_combination (-z.1) * hκsq

end QS.DefiniteDisk
