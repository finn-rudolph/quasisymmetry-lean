module

public import QS.Proofs.DefiniteDiskLocal
import QS.Proofs.DefiniteDiskScale
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! From a local chart to a local disk: arclength, strength and angular factor.

`normalized d λ B` is `X(λ l, z)` with `g/λ`, `λG`, `λω`, `β(λ l, z)`, `b(z) = |B(X(0, z))|` and
`I = 2hJ`. The contravariant row is invariant (`S ↦ λS`, `W ↦ λW`), the covariant rows are
unchanged, and `w = gω` is unchanged.

* The strength row holds because `|B|` is invariant under the action (`strength_invariant`)
  and `X(l, z) = Φ_{l/g} X(0, z)`.
* With `λ = g/c₀`, where `c₀ = (A₀/F₀)√F₀ = |K|` on the core, the axis is in arclength:
  `g X_l = K = (A₀/F₀)B` and `|B|² = F₀` on `Γ` (`CoreActionExtension`, `AxialStrength`). -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff Topology

/-- `(l, z) ↦ (λ l, z)`. -/
noncomputable def lscale (lam : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (lam • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))

theorem lscale_apply (lam : ℝ) (y : ℝ × ℝ × ℝ) : lscale lam y = (lam * y.1, y.2) := rfl

noncomputable def lscaleEquiv {lam : ℝ} (hl : lam ≠ 0) : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (lscale lam) (lscale lam⁻¹)
    (fun y => by rw [lscale_apply, lscale_apply, ← mul_assoc, inv_mul_cancel₀ hl, one_mul])
    (fun y => by rw [lscale_apply, lscale_apply, ← mul_assoc, mul_inv_cancel₀ hl, one_mul])

/-- The chart in the longitudinal scale `λ`, with `b = |B∘X|` and `I = 2hJ`. -/
noncomputable def normalized (d : BoozerDisk) (lam : ℝ) (B : E3 → E3) : BoozerDisk :=
  { d with
    g := d.g / lam
    X := fun y => d.X (lscale lam y)
    b := fun z => ‖B (d.X (0, z))‖
    β := fun y => d.β (lscale lam y)
    G := fun h => lam * d.G h
    I := fun h => 2 * h * d.J h
    omega := fun h => lam * d.omega h }

variable {d : BoozerDisk} {lam : ℝ} {B : E3 → E3}

theorem lscale_mem {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) : lscale lam y ∈ d.domain :=
  ⟨trivial, hy.2⟩

theorem fderiv_X_normalized (hl : lam ≠ 0) (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ (normalized d lam B).X y v = fderiv ℝ d.X (lscale lam y) (lscale lam v) := by
  have h : (normalized d lam B).X = d.X ∘ (lscaleEquiv hl : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) := rfl
  rw [h, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem Xl_normalized (hl : lam ≠ 0) (y : ℝ × ℝ × ℝ) :
    (normalized d lam B).Xl y = lam • d.Xl (lscale lam y) := by
  rw [Xl, fderiv_X_normalized hl, Xl]
  have : lscale lam ((1, 0, 0) : ℝ × ℝ × ℝ) = lam • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp [lscale_apply]
  rw [this, map_smul]

theorem Xu_normalized (hl : lam ≠ 0) (y : ℝ × ℝ × ℝ) :
    (normalized d lam B).Xu y = d.Xu (lscale lam y) := by
  rw [Xu, fderiv_X_normalized hl, Xu]
  congr 1
  ext <;> simp [lscale_apply]

theorem Xv_normalized (hl : lam ≠ 0) (y : ℝ × ℝ × ℝ) :
    (normalized d lam B).Xv y = d.Xv (lscale lam y) := by
  rw [Xv, fderiv_X_normalized hl, Xv]
  congr 1
  ext <;> simp [lscale_apply]

theorem S_normalized (hl : lam ≠ 0) (y : ℝ × ℝ × ℝ) :
    (normalized d lam B).S y = lam * d.S (lscale lam y) := by
  rw [S, Xu_normalized hl, Xv_normalized hl, Xl_normalized hl, S, cross_smul_right,
    real_inner_smul_right]

theorem W_normalized (hl : lam ≠ 0) (y : ℝ × ℝ × ℝ) :
    (normalized d lam B).W y = lam • d.W (lscale lam y) := by
  rw [W, W, Xl_normalized hl, Xu_normalized hl, Xv_normalized hl]
  show _ = lam • (d.Xl (lscale lam y) + d.omega (ψ y.2) • (y.2.1 • d.Xv (lscale lam y) -
    y.2.2 • d.Xu (lscale lam y)))
  show lam • d.Xl (lscale lam y) + (lam * d.omega (ψ y.2)) • (y.2.1 • d.Xv (lscale lam y) -
    y.2.2 • d.Xu (lscale lam y)) = _
  rw [smul_add, smul_smul]

variable {U Γ : Set E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

/-- `|B∘X|` depends only on `z`: `|B|` is invariant under the action. -/
theorem strength_of_action (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (h : IsLocalChart U Γ B p Φ d) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    ‖B (d.X y)‖ = ‖B (d.X (0, y.2))‖ := by
  have hg := h.g_pos
  have h0 : ((0 : ℝ), y.2) ∈ d.domain := ⟨trivial, hy.2⟩
  have hx : d.X y = Φ (y.1 / d.g) (d.X (0, y.2)) := by
    rw [← h.action _ hy.2 0 (y.1 / d.g), zero_add, mul_div_cancel₀ _ hg.ne']
  have hinv := hC.strength_invariant _ (h.image ⟨_, h0, rfl⟩) (y.1 / d.g)
  rw [← hx] at hinv
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hinv

/-- `|X_l| = |K|/g = (A₀/F₀)√F₀/g` on the axis. -/
theorem norm_Xl_axis_of (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (h : IsLocalChart U Γ B p Φ d) (l : ℝ) :
    ‖d.Xl (l, 0)‖ = A₀ / F₀ * Real.sqrt F₀ / d.g := by
  have hδ := h.flux_pos
  have hg := h.g_pos
  have hm := axis_mem_domain hδ l
  have hgen := generator_of h.smooth hC.extended.action h.image h.action hm
  have hcore := core_of hδ hg h.base h.action hC.orbit
  have hΓ : d.X (l, 0) ∈ Γ := hcore ▸ ⟨l, rfl⟩
  rw [hC.generator _ hΓ] at hgen
  have hB : ‖B (d.X (l, 0))‖ = Real.sqrt F₀ := by
    have h1 := hC.axial.strength_eq _ hΓ
    rw [← h1]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hA : 0 < A₀ / F₀ := div_pos hC.pairing_pos hC.axial.positive
  have := congrArg norm hgen
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hg, abs_of_pos hA,
    hB] at this
  rw [eq_div_iff hg.ne', ← this]
  ring

/-- Any nonzero longitudinal scale keeps a Boozer chart. -/
theorem isBoozerChart_normalized (h : IsBoozerChart U Γ B p Φ d) (hl : lam ≠ 0) :
    IsBoozerChart U Γ B p Φ (normalized d lam B) where
  flux_pos := h.flux_pos
  smooth := h.smooth.comp (lscale lam).contDiff.contDiffOn (fun _ hy => lscale_mem hy)
  image := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.image ⟨_, lscale_mem hy, rfl⟩
  fibers := by
    intro y hy y' hy'
    have := h.fibers _ (lscale_mem (lam := lam) hy) _ (lscale_mem (lam := lam) hy')
    change d.X (lscale lam y) = d.X (lscale lam y') ↔ _
    rw [this]
    change y.2 = y'.2 ∧ (∃ a : ℤ, lam * y.1 - lam * y'.1 = (a : ℝ) * (2 * Real.pi * d.g)) ↔
      y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * (2 * Real.pi * (d.g / lam))
    refine and_congr Iff.rfl (exists_congr fun a => ?_)
    constructor
    · intro e
      field_simp
      linear_combination e
    · intro e
      field_simp at e
      linear_combination e
  base := by
    show d.X (lscale lam (0, 0)) ∈ Γ
    have : lscale lam ((0, 0) : ℝ × ℝ × ℝ) = (0, 0) := by ext <;> simp [lscale_apply]
    rw [this]
    exact h.base
  action := by
    intro z hz l t
    show d.X (lscale lam (l + d.g / lam * t, z)) = Φ t (d.X (lscale lam (l, z)))
    rw [lscale_apply, lscale_apply, ← h.action _ hz]
    congr 2
    field_simp
  smooth_radial :=
    h.smooth_radial.comp (lscale lam).contDiff.contDiffOn (fun _ hy => lscale_mem hy)
  smooth_G := contDiffOn_const.mul h.smooth_G
  smooth_J := h.smooth_J
  smooth_speed := contDiffOn_const.mul h.smooth_speed
  smooth_pressure := h.smooth_pressure
  pressure := fun y hy => h.pressure _ (lscale_mem hy)
  contravariant := by
    intro y hy
    rw [S_normalized hl, W_normalized hl, smul_smul, mul_inv, mul_comm lam⁻¹, mul_assoc,
      inv_mul_cancel₀ hl, mul_one]
    exact h.contravariant _ (lscale_mem hy)
  longitudinal := by
    intro y hy
    rw [Xl_normalized hl, real_inner_smul_right]
    show lam * inner ℝ (B (d.X (lscale lam y))) (d.Xl (lscale lam y)) = lam * d.G (ψ y.2)
    rw [h.longitudinal _ (lscale_mem hy)]
    rfl
  covariant_u := by
    intro y hy
    rw [Xu_normalized hl]
    exact h.covariant_u _ (lscale_mem hy)
  covariant_v := by
    intro y hy
    rw [Xv_normalized hl]
    exact h.covariant_v _ (lscale_mem hy)

/-- The normalized chart is a local disk. -/
theorem isLocalDisk_normalized (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (h : IsLocalChart U Γ B p Φ d) :
    IsLocalDisk U Γ B p Φ (normalized d (d.g / (A₀ / F₀ * Real.sqrt F₀)) B) := by
  have hg := h.g_pos
  have hc₀ : 0 < A₀ / F₀ * Real.sqrt F₀ :=
    mul_pos (div_pos hC.pairing_pos hC.axial.positive) (Real.sqrt_pos.2 hC.axial.positive)
  set c₀ := A₀ / F₀ * Real.sqrt F₀ with hc₀def
  set lam := d.g / c₀ with hlam
  have hl : 0 < lam := div_pos hg hc₀
  have hl0 := hl.ne'
  have hE := hF.equilibrium
  exact {
    flux_pos := h.flux_pos
    g_pos := div_pos hg hl
    smooth := h.smooth.comp (lscale lam).contDiff.contDiffOn (fun _ hy => lscale_mem hy)
    image := by
      rintro _ ⟨y, hy, rfl⟩
      exact h.image ⟨_, lscale_mem hy, rfl⟩
    fibers := by
      intro y hy y' hy'
      have := h.fibers _ (lscale_mem (lam := lam) hy) _ (lscale_mem (lam := lam) hy')
      change d.X (lscale lam y) = d.X (lscale lam y') ↔ _
      rw [this]
      change y.2 = y'.2 ∧ (∃ a : ℤ, lam * y.1 - lam * y'.1 = (a : ℝ) * (2 * Real.pi * d.g)) ↔
        y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * (2 * Real.pi * (d.g / lam))
      refine and_congr Iff.rfl (exists_congr fun a => ?_)
      constructor
      · intro e
        field_simp
        linear_combination e
      · intro e
        field_simp at e
        linear_combination e
    positive := by
      intro y hy
      rw [S_normalized hl0]
      exact mul_pos hl (h.positive _ (lscale_mem hy))
    base := by
      show d.X (lscale lam (0, 0)) ∈ Γ
      have : lscale lam ((0, 0) : ℝ × ℝ × ℝ) = (0, 0) := by ext <;> simp [lscale_apply]
      rw [this]
      exact h.base
    action := by
      intro z hz l t
      show d.X (lscale lam (l + d.g / lam * t, z)) = Φ t (d.X (lscale lam (l, z)))
      rw [lscale_apply, lscale_apply, ← h.action _ hz]
      congr 2
      field_simp
    smooth_radial :=
      h.smooth_radial.comp (lscale lam).contDiff.contDiffOn (fun _ hy => lscale_mem hy)
    smooth_G := contDiffOn_const.mul h.smooth_G
    smooth_J := h.smooth_J
    smooth_speed := contDiffOn_const.mul h.smooth_speed
    smooth_pressure := h.smooth_pressure
    transverse := by
      intro hh hm
      have := h.transverse hh hm
      show d.g / lam * (lam * d.omega hh) ≠ 0
      rw [show d.g / lam * (lam * d.omega hh) = d.g * d.omega hh by field_simp]
      exact this
    pressure := fun y hy => h.pressure _ (lscale_mem hy)
    contravariant := by
      intro y hy
      have hS := (h.positive _ (lscale_mem (lam := lam) hy)).ne'
      rw [S_normalized hl0, W_normalized hl0, smul_smul,
        show (lam * d.S (lscale lam y))⁻¹ * lam = (d.S (lscale lam y))⁻¹ by field_simp]
      exact h.contravariant _ (lscale_mem hy)
    longitudinal := by
      intro y hy
      rw [Xl_normalized hl0, real_inner_smul_right]
      show lam * inner ℝ (B (d.X (lscale lam y))) (d.Xl (lscale lam y)) = lam * d.G (ψ y.2)
      rw [h.longitudinal _ (lscale_mem hy)]
      rfl
    covariant_u := by
      intro y hy
      rw [Xu_normalized hl0]
      exact h.covariant_u _ (lscale_mem hy)
    covariant_v := by
      intro y hy
      rw [Xv_normalized hl0]
      exact h.covariant_v _ (lscale_mem hy)
    unit_speed := by
      intro l
      have hax : (normalized d lam B).axis = fun l => d.axis (lam * l) := by
        funext l
        show d.X (lscale lam (l, 0)) = d.X (lam * l, 0)
        rfl
      rw [hax, deriv_comp_mul_left, (hasDerivAt_axis h.smooth h.flux_pos _).deriv, norm_smul,
        norm_Xl_axis_of hC h, Real.norm_eq_abs, abs_of_pos hl, hlam]
      field_simp
      rw [hc₀def]
      ring
    smooth_I := (contDiffOn_const.mul contDiffOn_id).mul h.smooth_J
    angular_factor := fun _ _ => rfl
    strength := by
      intro y hy
      show ‖B (d.X (lscale lam y))‖ = ‖B (d.X (0, y.2))‖
      exact strength_of_action hC h (lscale_mem hy) }

end QS.DefiniteDisk
