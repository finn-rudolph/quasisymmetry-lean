module

public import QS.Defs.RankEstimates
public import QS.Defs.OrbitDisk
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AngularDefectBand
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankCubic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-! Rank zero of `PrimitiveRanks`: the six cubic estimates.

With `D²Ψ = D³Ψ = 0` on `Γ` (`PrimitiveRankCubic`), three mean value steps on the ball around a
nearest core point give `|dΨ| ≤ M d³`, `d = dist(·, Γ)` (`primitive_cubic_bound`). The other five
quantities are bounded by `|dΨ|`: `dp, dA` by the uniform estimates; `A·BF = dF(B × ∇Ψ)` and
`Y - K/A = (B × ∇Ψ)/(AF)` from `A B - F K = B × (B × K) = B × ∇Ψ` and `dF(K) = 0`; `Bλ` by the
uniform estimates again. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology Metric

/-- One mean value step on a closed ball around a zero. -/
theorem ball_step {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G} {z : E3}
    {d C : ℝ} (hdiff : ∀ ξ ∈ closedBall z d, DifferentiableAt ℝ f ξ)
    (hb : ∀ ξ ∈ closedBall z d, ‖fderiv ℝ f ξ‖ ≤ C) (hz : f z = 0) :
    ∀ ξ ∈ closedBall z d, ‖f ξ‖ ≤ C * d := by
  intro ξ hξ
  have hzb : z ∈ closedBall z d := mem_closedBall_self (dist_nonneg.trans hξ)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb z hzb)
  have := (convex_closedBall z d).norm_image_sub_le_of_norm_fderiv_le hdiff hb hzb hξ
  rw [hz, sub_zero] at this
  calc ‖f ξ‖ ≤ C * ‖ξ - z‖ := this
    _ ≤ C * d := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hξ) hC

theorem norm_cross_le (u v : E3) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h := norm_cross_sq_eq u v
  have h2 : ‖cross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [h, mul_pow]
    nlinarith [sq_nonneg (inner ℝ u v)]
  nlinarith [norm_nonneg (cross u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

theorem norm_gradient_eq (f : E3 → ℝ) (x : E3) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

section Zero

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

theorem isCompact_core (hF : IsAngularFilling U Γ B p s I) : IsCompact Γ := by
  obtain ⟨-, γ, L, hγ, hrange, -⟩ := hF.axis
  rw [← hrange]
  exact hγ.periodic.compact_of_continuous hγ.period_pos.ne' hγ.contDiff.continuous

theorem core_nonempty (hF : IsAngularFilling U Γ B p s I) : Γ.Nonempty := by
  obtain ⟨-, γ, L, -, hrange, -⟩ := hF.axis
  exact ⟨γ 0, hrange ▸ ⟨0, rfl⟩⟩

/-- At rank zero, `|dΨ| ≤ M dist(·, Γ)³` near `Γ`. -/
theorem primitive_cubic_bound (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ 0 σ) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ Γ ⊆ U ∧ ∃ M : ℝ,
      ∀ y, infDist y Γ < δ → ‖fderiv ℝ Ψ y‖ ≤ M * infDist y Γ ^ 3 := by
  have hU := hF.equilibrium.isOpen
  have hΓc := isCompact_core hF
  have hΓne := core_nonempty hF
  obtain ⟨δ, hδ, hsub⟩ := hΓc.exists_cthickening_subset_open hU (core_subset hF)
  have hK : IsCompact (cthickening δ Γ) := hΓc.cthickening
  have hcont4 : ContinuousOn (iteratedFDeriv ℝ 4 Ψ) (cthickening δ Γ) := fun ξ hξ =>
    ((primitive_contDiffAt hF hC (hsub hξ)).iteratedFDeriv_right (m := 0) (i := 4)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont4
  refine ⟨δ, hδ, hsub, M, fun y hy => ?_⟩
  obtain ⟨z, hz, hzd⟩ := hΓc.exists_infDist_eq_dist hΓne y
  set d := infDist y Γ with hd_def
  have hball : ∀ ξ ∈ closedBall z d, ξ ∈ cthickening δ Γ := fun ξ hξ =>
    mem_cthickening_of_dist_le ξ z δ Γ hz (le_trans hξ hy.le)
  have hU' : ∀ ξ ∈ closedBall z d, ξ ∈ U := fun ξ hξ => hsub (hball ξ hξ)
  have hd1 : ∀ ξ ∈ closedBall z d, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 Ψ) ξ := fun ξ hξ =>
    ((primitive_contDiffAt hF hC (hU' ξ hξ)).iteratedFDeriv_right (m := 1) (i := 1)
      (by simp)).differentiableAt (by simp)
  have hd2 : ∀ ξ ∈ closedBall z d, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 Ψ) ξ := fun ξ hξ =>
    ((primitive_contDiffAt hF hC (hU' ξ hξ)).iteratedFDeriv_right (m := 1) (i := 2)
      (by simp)).differentiableAt (by simp)
  have hd3 : ∀ ξ ∈ closedBall z d, DifferentiableAt ℝ (iteratedFDeriv ℝ 3 Ψ) ξ := fun ξ hξ =>
    ((primitive_contDiffAt hF hC (hU' ξ hξ)).iteratedFDeriv_right (m := 1) (i := 3)
      (by simp)).differentiableAt (by simp)
  have h3z : iteratedFDeriv ℝ 3 Ψ z = 0 := cubic_of hF hC hS z hz
  have hH := hessian_zero_of_rank hF hC hS hz
  have h2z : iteratedFDeriv ℝ 2 Ψ z = 0 := by
    ext m
    rw [iteratedFDeriv_two_apply, hH]
    rfl
  have h1z : iteratedFDeriv ℝ 1 Ψ z = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDeriv_one, hC.critical z hz, norm_zero]
  have s3 := ball_step hd3 (fun ξ hξ => by
    rw [norm_fderiv_iteratedFDeriv]
    exact hM ξ (hball ξ hξ)) h3z
  have s2 := ball_step hd2 (fun ξ hξ => by
    rw [norm_fderiv_iteratedFDeriv]
    exact s3 ξ hξ) h2z
  have s1 := ball_step hd1 (fun ξ hξ => by
    rw [norm_fderiv_iteratedFDeriv]
    exact s2 ξ hξ) h1z
  have hy' : y ∈ closedBall z d := mem_closedBall.2 (le_of_eq hzd.symm)
  have := s1 y hy'
  rw [norm_iteratedFDeriv_one] at this
  calc ‖fderiv ℝ Ψ y‖ ≤ M * d * d * d := this
    _ = M * d ^ 3 := by ring

/-- `dF(K) = 0` on the solid torus, from the invariance of the strength. -/
theorem strength_generator (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U) :
    fderiv ℝ (strengthSq B) y (K y) = 0 :=
  hC.extended.action.fderiv_generator_eq_zero hy
    (((contDiffOn_strengthSq hF).contDiffAt (hF.equilibrium.isOpen.mem_nhds hy)).differentiableAt
      (by simp)) fun v => hC.strength_invariant y hy v

/-- `A B - F K = B × ∇Ψ`, since `∇Ψ = B × K`. -/
theorem field_combination (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3}
    (hy : y ∈ U) :
    angularPairing B K y • B y - strengthSq B y • K y = cross (B y) (gradient Ψ y) := by
  rw [hC.extended.primitive.gradient_eq y hy, cross_cross_eq, real_inner_self_eq_norm_sq]
  rfl

theorem pairing_mul_strength_deriv (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U) :
    angularPairing B K y * magneticDerivative B (strengthSq B) y =
      fderiv ℝ (strengthSq B) y (cross (B y) (gradient Ψ y)) := by
  rw [← field_combination hC hy, map_sub, map_smul, map_smul, strength_generator hF hC hy,
    smul_zero, sub_zero, smul_eq_mul]
  rfl

theorem boozer_sub (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {y : E3} (hy : y ∈ U)
    (hA : angularPairing B K y ≠ 0) :
    boozerField B y - (angularPairing B K y)⁻¹ • K y =
      (angularPairing B K y * strengthSq B y)⁻¹ • cross (B y) (gradient Ψ y) := by
  have hF0 := strengthSq_ne_zero hF hy
  have e1 : (angularPairing B K y * strengthSq B y)⁻¹ * angularPairing B K y =
      (strengthSq B y)⁻¹ := by field_simp
  have e2 : (angularPairing B K y * strengthSq B y)⁻¹ * strengthSq B y =
      (angularPairing B K y)⁻¹ := by field_simp
  rw [← field_combination hC hy, smul_sub, smul_smul, smul_smul, e1, e2]
  rfl

/-- `PrimitiveRanks` at rank zero: the six estimates of transverse order three. -/
theorem zeroEstimates_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ 0 σ) :
    ∃ W : Set E3, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ W, 0 < angularPairing B K x ∧
        ‖fderiv ℝ Ψ x‖ + ‖fderiv ℝ p x‖ + ‖fderiv ℝ (angularPairing B K) x‖ +
          |magneticDerivative B (strengthSq B) x| +
          |magneticDerivative B (parallelCurrentCoeff B) x| +
          ‖boozerField B x - (angularPairing B K x)⁻¹ • K x‖ ≤ C * infDist x Γ ^ 3 := by
  have hU := hF.equilibrium.isOpen
  have hA₀ := hC.pairing_pos
  have hΓne := core_nonempty hF
  obtain ⟨δ, hδ, hsub, M, hΨb⟩ := primitive_cubic_bound hF hC hS
  obtain ⟨t₀, ht₀, C₀, hC₀, hmain, -⟩ := coreEstimates_of hF hC
  have hAc : ContinuousOn (angularPairing B K) U := by
    show ContinuousOn (fun x => inner ℝ (B x) (K x)) U
    exact hF.equilibrium.field_smooth.continuousOn.inner
      hC.extended.action.generator_smooth.continuousOn
  set W := ({y | infDist y Γ < δ} ∩ interior (inside U Γ s t₀)) ∩
    (U ∩ angularPairing B K ⁻¹' Ioi (A₀ / 2)) with hW_def
  have hWo : IsOpen W :=
    ((isOpen_lt (continuous_infDist_pt Γ) continuous_const).inter isOpen_interior).inter
      (hAc.isOpen_inter_preimage hU isOpen_Ioi)
  have hΓW : Γ ⊆ W := fun x hx =>
    ⟨⟨show infDist x Γ < δ by rw [infDist_zero_of_mem hx]; exact hδ,
      (hF.enclosed t₀ ht₀).2 hx⟩, core_subset hF hx,
      show A₀ / 2 < angularPairing B K x by rw [hC.pairing x hx]; linarith⟩
  have hWU : W ⊆ U := fun x hx => hx.2.1
  have hWK : ∀ x ∈ W, x ∈ cthickening δ Γ := fun x hx =>
    thickening_subset_cthickening δ Γ ((mem_thickening_iff_infDist_lt hΓne).2 hx.1.1)
  have hK : IsCompact (cthickening δ Γ) := (isCompact_core hF).cthickening
  obtain ⟨MB, hMB⟩ := hK.exists_bound_of_continuousOn
    (hF.equilibrium.field_smooth.continuousOn.mono hsub)
  obtain ⟨MD, hMD⟩ := hK.exists_bound_of_continuousOn
    (((contDiffOn_strengthSq hF).continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  obtain ⟨MI, hMI⟩ := hK.exists_bound_of_continuousOn
    (((contDiffOn_strengthSq hF).continuousOn.inv₀ fun x hx => strengthSq_ne_zero hF hx).mono
      hsub)
  set c₁ := 2 / A₀ * |MD| * |MB| with hc₁
  set c₂ := 2 / A₀ * |MI| * |MB| with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set k := 1 + C₀ + c₁ + C₀ * c₁ + c₂ with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨W, hWo, hΓW, hWU, k * |M| + 1, by positivity, fun x hx => ?_⟩
  have hxU := hWU hx
  have hxK := hWK x hx
  have hAx : A₀ / 2 < angularPairing B K x := hx.2.2
  have hApos : 0 < angularPairing B K x := by linarith
  refine ⟨hApos, ?_⟩
  set g := ‖fderiv ℝ Ψ x‖ with hg_def
  set d := infDist x Γ with hd_def
  have hd0 : 0 ≤ d := infDist_nonneg
  have hg : g ≤ |M| * d ^ 3 :=
    (hΨb x hx.1.1).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
  have hcore := hmain x (interior_subset hx.1.2)
  have hB : ‖B x‖ ≤ |MB| := (hMB x hxK).trans (le_abs_self _)
  have hD : ‖fderiv ℝ (strengthSq B) x‖ ≤ |MD| := (hMD x hxK).trans (le_abs_self _)
  have hI : |(strengthSq B x)⁻¹| ≤ |MI| := by
    have := hMI x hxK
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  have hcr : ‖cross (B x) (gradient Ψ x)‖ ≤ |MB| * g := by
    calc ‖cross (B x) (gradient Ψ x)‖ ≤ ‖B x‖ * ‖gradient Ψ x‖ := norm_cross_le _ _
      _ = ‖B x‖ * g := by rw [norm_gradient_eq]
      _ ≤ |MB| * g := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hAinv : (angularPairing B K x)⁻¹ ≤ 2 / A₀ := by
    rw [inv_le_comm₀ hApos (by positivity), inv_div]
    exact hAx.le
  -- `|BF| ≤ c₁ g`
  have hBF : |magneticDerivative B (strengthSq B) x| ≤ c₁ * g := by
    have h1 : angularPairing B K x * |magneticDerivative B (strengthSq B) x| ≤ |MD| * (|MB| * g) := by
      rw [← abs_of_pos hApos, ← abs_mul, pairing_mul_strength_deriv hF hC hxU]
      calc |fderiv ℝ (strengthSq B) x (cross (B x) (gradient Ψ x))|
          ≤ ‖fderiv ℝ (strengthSq B) x‖ * ‖cross (B x) (gradient Ψ x)‖ := by
            rw [← Real.norm_eq_abs]; exact (fderiv ℝ (strengthSq B) x).le_opNorm _
        _ ≤ |MD| * (|MB| * g) :=
          mul_le_mul hD hcr (norm_nonneg _) (abs_nonneg _)
    have h2 : |magneticDerivative B (strengthSq B) x| =
        (angularPairing B K x)⁻¹ * (angularPairing B K x * |magneticDerivative B (strengthSq B) x|) := by
      field_simp
    rw [h2, hc₁]
    calc (angularPairing B K x)⁻¹ * (angularPairing B K x * |magneticDerivative B (strengthSq B) x|)
        ≤ (2 / A₀) * (|MD| * (|MB| * g)) :=
          mul_le_mul hAinv h1 (by positivity) (by positivity)
      _ = 2 / A₀ * |MD| * |MB| * g := by ring
  -- `‖Y - K/A‖ ≤ c₂ g`
  have hY : ‖boozerField B x - (angularPairing B K x)⁻¹ • K x‖ ≤ c₂ * g := by
    rw [boozer_sub hF hC hxU hApos.ne', norm_smul, Real.norm_eq_abs, mul_inv, abs_mul,
      abs_of_pos (inv_pos.2 hApos), hc₂]
    calc (angularPairing B K x)⁻¹ * |(strengthSq B x)⁻¹| * ‖cross (B x) (gradient Ψ x)‖
        ≤ (2 / A₀) * |MI| * (|MB| * g) :=
          mul_le_mul (mul_le_mul hAinv hI (abs_nonneg _) (by positivity)) hcr (norm_nonneg _)
            (by positivity)
      _ = 2 / A₀ * |MI| * |MB| * g := by ring
  have hlam : |magneticDerivative B (parallelCurrentCoeff B) x| ≤ C₀ * (c₁ * g) :=
    hcore.2.trans (mul_le_mul_of_nonneg_left hBF hC₀.le)
  have hsum : g + ‖fderiv ℝ p x‖ + ‖fderiv ℝ (angularPairing B K) x‖ +
      |magneticDerivative B (strengthSq B) x| +
      |magneticDerivative B (parallelCurrentCoeff B) x| +
      ‖boozerField B x - (angularPairing B K x)⁻¹ • K x‖ ≤ k * g := by
    have := hcore.1
    rw [hk]
    nlinarith
  calc g + ‖fderiv ℝ p x‖ + ‖fderiv ℝ (angularPairing B K) x‖ +
      |magneticDerivative B (strengthSq B) x| +
      |magneticDerivative B (parallelCurrentCoeff B) x| +
      ‖boozerField B x - (angularPairing B K x)⁻¹ • K x‖ ≤ k * g := hsum
    _ ≤ k * (|M| * d ^ 3) := mul_le_mul_of_nonneg_left hg hk0
    _ ≤ (k * |M| + 1) * d ^ 3 := by nlinarith [pow_nonneg hd0 3]

end Zero

end PrimitiveRank

end QS
