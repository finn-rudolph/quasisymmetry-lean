module

public import QS.Defs.RankEstimates
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankSignature
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Convex.Basic

/-! Rank zero of `PrimitiveRanks`: the cubic term vanishes.

At rank zero the Hessian vanishes on `Γ`. Write `Q_w = D²(∂_w Ψ)(x)`, so
`D³Ψ(x)(u,v,w) = Q_w(u,v)` (`cubicForm`; this avoids triply nested operator spaces). If
`Q_b(b,b) ≠ 0` at a core point, `∂_b Ψ` has a nondegenerate minimum or maximum at `x` along
`b` (`pos_on_ray`), so `Ψ - Ψ₀` has opposite signs on the two rays `x ± r b`. Every small leaf
meets both rays (`Axial.two_rays`) and `Ψ` is constant on leaves, a contradiction. So the
cubic form vanishes on the diagonal; it is symmetric, hence zero by polarization. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology ContinuousLinearMap

/-- `Q_w = D²(∂_w Ψ)(x)`: the third derivative with its last argument `w` singled out. -/
noncomputable def cubicForm (Ψ : E3 → ℝ) (x w : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ Ψ y w)) x

/-- A form `Q_c(a,b)` symmetric in `a, b` and in `c, b`, vanishing on the diagonal, is zero. -/
theorem cubic_polarize {Q : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hsym : ∀ c a b, Q c a b = Q c b a) (hswap : ∀ c a b, Q c a b = Q b a c)
    (hd : ∀ b, Q b b b = 0) : ∀ c a b, Q c a b = 0 := by
  have hadd : ∀ c c' a b, Q (c + c') a b = Q c a b + Q c' a b := fun c c' a b => by
    rw [hswap, map_add, hswap b a c, hswap b a c']
  have hsub : ∀ c c' a b, Q (c - c') a b = Q c a b - Q c' a b := fun c c' a b => by
    rw [hswap, map_sub, hswap b a c, hswap b a c']
  have h1 : ∀ a b, Q a a b = 0 := by
    intro a b
    have e1 := hd (a + b)
    have e2 := hd (a - b)
    rw [hadd] at e1
    rw [hsub] at e2
    simp only [map_add, map_sub, add_apply, sub_apply] at e1 e2
    have s1 : Q a b a = Q a a b := hsym a b a
    have s2 : Q b a a = Q a a b := by rw [hswap b a a, hsym a a b]
    have s3 : Q b a b = Q a b b := by rw [hsym b a b, hswap b b a]
    have s4 : Q b b a = Q a b b := hswap b b a
    have := hd a
    have := hd b
    linarith
  intro c a b
  have hc : Q c (a + b) (a + b) = 0 := by rw [hswap]; exact h1 (a + b) c
  simp only [map_add, add_apply] at hc
  have t1 : Q c a a = 0 := by rw [hswap]; exact h1 a c
  have t2 : Q c b b = 0 := by rw [hswap]; exact h1 b c
  have s3 : Q c b a = Q c a b := hsym c b a
  linarith

/-- The derivative of a directional derivative is the second derivative. -/
theorem fderiv_dir_apply {f : E3 → ℝ} {y : E3} (hy : DifferentiableAt ℝ (fderiv ℝ f) y)
    (v w : E3) : fderiv ℝ (fun y => fderiv ℝ f y w) y v = fderiv ℝ (fderiv ℝ f) y v w := by
  rw [(hy.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv]
  simp

private theorem minSmoothness_two_le_top'' : minSmoothness ℝ 2 ≤ ∞ := by
  simp [minSmoothness_of_isRCLikeNormedField]

section Cubic

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

theorem primitive_contDiffAt_fderiv (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fderiv ℝ Ψ) x :=
  (primitive_contDiffAt hF hC hx).fderiv_right (m := ∞) (by simp)

theorem dir_contDiffAt (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (w : E3) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ Ψ y w) x :=
  (primitive_contDiffAt_fderiv hF hC hx).clm_apply contDiffAt_const

theorem dir_fderiv_differentiableAt (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (w : E3) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => fderiv ℝ Ψ y w)) x :=
  ((dir_contDiffAt hF hC hx w).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

theorem cubic_symm (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (w u v : E3) :
    cubicForm Ψ x w u v = cubicForm Ψ x w v u :=
  (dir_contDiffAt hF hC hx w).isSymmSndFDerivAt minSmoothness_two_le_top'' u v

theorem cubic_swap (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (w u v : E3) :
    cubicForm Ψ x w u v = cubicForm Ψ x v u w := by
  have hU := hF.equilibrium.isOpen
  have hev : (fun y => fderiv ℝ (fun y => fderiv ℝ Ψ y w) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fun y => fderiv ℝ Ψ y v) y w :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => by
      have hd := primitive_fderiv_differentiableAt hF hC hy
      beta_reduce
      rw [fderiv_dir_apply hd, fderiv_dir_apply hd, primitive_symm hF hC hy]
  unfold cubicForm
  rw [← fderiv_dir_apply (dir_fderiv_differentiableAt hF hC hx w),
    ← fderiv_dir_apply (dir_fderiv_differentiableAt hF hC hx v), hev.fderiv_eq]

/-- `Ψ - Ψ₀` cannot change sign across a core point along a line. -/
theorem no_odd_line (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x b : E3} (hx : x ∈ Γ) {δ σ : ℝ}
    (hδ : 0 < δ) (hp : ∀ r ∈ Ioc 0 δ, 0 < σ * (Ψ (x + r • b) - Ψ₀))
    (hm : ∀ r ∈ Ioc 0 δ, σ * (Ψ (x - r • b) - Ψ₀) < 0) : False := by
  have hδm : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
  have hP : x + δ • b ∉ Γ := fun h => by
    have := hp δ hδm
    rw [hC.value _ h, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  have hM : x - δ • b ∉ Γ := fun h => by
    have := hm δ hδm
    rw [hC.value _ h, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨t, ht, hrays⟩ := Axial.two_rays hF hx hδ.le hP hM
  obtain ⟨⟨r₁, hr₁, hl₁⟩, ⟨r₂, hr₂, hl₂⟩⟩ := hrays t ht le_rfl
  obtain ⟨ψ, -, -, hψ⟩ := hC.extended.regular.radial
  have e₁ := hψ _ hl₁.1
  have e₂ := hψ _ hl₂.1
  rw [hl₁.2] at e₁
  rw [hl₂.2] at e₂
  have p₁ := hp r₁ ⟨hr₁.1, hr₁.2.le⟩
  have p₂ := hm r₂ ⟨hr₂.1, hr₂.2.le⟩
  rw [e₁] at p₁
  rw [e₂] at p₂
  linarith

/-- On the core at rank zero the cubic form vanishes on the diagonal. -/
theorem cubic_diag_eq_zero (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {x : E3} (hx : x ∈ Γ) (hzero : fderiv ℝ (fderiv ℝ Ψ) x = 0) (b : E3) :
    cubicForm Ψ x b b b = 0 := by
  have hU := hF.equilibrium.isOpen
  have hxU := core_subset hF hx
  by_contra hne
  obtain ⟨σ, hpos⟩ : ∃ σ : ℝ, 0 < σ * cubicForm Ψ x b b b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  -- the directional derivative along `b`
  set G : E3 → ℝ := fun y => fderiv ℝ Ψ y b with hG_def
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
    eventually_of_mem (hU.mem_nhds hxU) fun y hy =>
      ((dir_contDiffAt hF hC hy b).differentiableAt (by simp))
  have hf2 : DifferentiableAt ℝ (fderiv ℝ G) x := dir_fderiv_differentiableAt hF hC hxU b
  have hcrit : fderiv ℝ G x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_dir_apply (primitive_fderiv_differentiableAt hF hC hxU), hzero]
    simp
  have hGx : G x = 0 := by
    simp [G, hC.critical x hx]
  have hGy : ∀ y, G y = fderiv ℝ Ψ y b := fun y => rfl
  obtain ⟨ε₁, hε₁, h₁⟩ := pos_on_ray hfd hf2 hcrit (a := b) (σ := σ) hpos
  obtain ⟨ε₂, hε₂, h₂⟩ := pos_on_ray hfd hf2 hcrit (a := -b) (σ := σ) (by
    have : fderiv ℝ (fderiv ℝ G) x (-b) (-b) = cubicForm Ψ x b b b := by
      simp [cubicForm, G]
    rw [this]
    exact hpos)
  -- a radius on which the line stays in `U`
  have hc : Continuous (fun r : ℝ => x + r • b) := by fun_prop
  obtain ⟨ρ, hρ, hρU⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually_mem (x := (0 : ℝ)) (by simpa using hU.mem_nhds hxU))
  set δ := min (min ε₁ ε₂) ρ / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hlt : δ < min (min ε₁ ε₂) ρ := half_lt_self (lt_min (lt_min hε₁ hε₂) hρ)
  have hδ₁ : δ < ε₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ : δ < ε₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδρ : δ < ρ := hlt.trans_le (min_le_right _ _)
  have hlineU : ∀ r : ℝ, |r| ≤ δ → x + r • b ∈ U := fun r hr =>
    hρU (by rw [Real.dist_eq, sub_zero]; linarith)
  -- `f(r) = σ Ψ(x + r b)` and its derivative
  have hfder : ∀ r : ℝ, |r| ≤ δ →
      HasDerivAt (fun r : ℝ => σ * Ψ (x + r • b)) (σ * fderiv ℝ Ψ (x + r • b) b) r :=
    fun r hr => by
      have hline : HasDerivAt (fun r : ℝ => x + r • b) b r := by
        simpa using ((hasDerivAt_id r).smul_const b).const_add x
      exact ((primitive_differentiableAt hF hC (hlineU r hr)).hasFDerivAt.comp_hasDerivAt r
        hline).const_mul σ
  have hcont : ContinuousOn (fun r : ℝ => σ * Ψ (x + r • b)) (Icc (-δ) δ) := fun r hr =>
    (hfder r (abs_le.2 ⟨hr.1, hr.2⟩)).continuousAt.continuousWithinAt
  have hmono₁ : StrictMonoOn (fun r : ℝ => σ * Ψ (x + r • b)) (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hfder r (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)).deriv]
    have := h₁ r ⟨hr.1, hr.2.trans hδ₁⟩
    rw [hGy, hGx, sub_zero] at this
    exact this
  have hmono₂ : StrictMonoOn (fun r : ℝ => σ * Ψ (x + r • b)) (Icc (-δ) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-δ) 0)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hfder r (abs_le.2 ⟨hr.1.le, by linarith [hr.2]⟩)).deriv]
    have := h₂ (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [hGy, hGx, sub_zero, smul_neg, neg_smul, neg_neg] at this
    exact this
  have h0 : σ * Ψ (x + (0 : ℝ) • b) = σ * Ψ₀ := by
    rw [zero_smul, add_zero, hC.value x hx]
  refine no_odd_line hF hC hx hδ (b := b) (σ := σ) (fun r hr => ?_) (fun r hr => ?_)
  · have := hmono₁ ⟨le_rfl, hδ.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
    beta_reduce at this
    rw [h0] at this
    linarith
  · have := hmono₂ ⟨by linarith [hr.2], by linarith [hr.1]⟩ ⟨by linarith, le_rfl⟩
      (by linarith [hr.1] : -r < 0)
    beta_reduce at this
    rw [h0, neg_smul, ← sub_eq_add_neg] at this
    linarith

/-- At rank zero (vanishing Hessian on `Γ`) the cubic form vanishes on `Γ`. -/
theorem cubic_eq_zero (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {x : E3} (hx : x ∈ Γ) (hzero : fderiv ℝ (fderiv ℝ Ψ) x = 0) (c a b : E3) :
    cubicForm Ψ x c a b = 0 :=
  cubic_polarize (cubic_symm hF hC (core_subset hF hx)) (cubic_swap hF hC (core_subset hF hx))
    (cubic_diag_eq_zero hF hC hx hzero) c a b

/-- The third iterated derivative in terms of `cubicForm`. -/
theorem iteratedFDeriv_three_apply (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (m : Fin 3 → E3) :
    iteratedFDeriv ℝ 3 Ψ x m = cubicForm Ψ x (m 2) (m 0) (m 1) := by
  have hU := hF.equilibrium.isOpen
  have hdi : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 Ψ) x :=
    ((primitive_contDiffAt hF hC hx).iteratedFDeriv_right (m := 1) (i := 2) (by simp)).differentiableAt
      (by simp)
  rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply hdi]
  have hev : (fun y => iteratedFDeriv ℝ 2 Ψ y (Fin.tail m)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fun y => fderiv ℝ Ψ y (m 2)) y (m 1) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => by
      beta_reduce
      rw [iteratedFDeriv_two_apply, fderiv_dir_apply (primitive_fderiv_differentiableAt hF hC hy)]
      rfl
  rw [hev.fderiv_eq, fderiv_dir_apply (dir_fderiv_differentiableAt hF hC hx _)]
  rfl

/-- At rank zero the Hessian vanishes on the core. -/
theorem hessian_zero_of_rank (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ 0 σ) {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (fderiv ℝ Ψ) x = 0 := by
  have hxU := core_subset hF hx
  have hr := hS.rank x hx
  unfold primitiveRank at hr
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : primitiveHessian Ψ x v = 0 := by
    have := congrArg (fun f => f v) hr
    simpa using this
  rw [hessian_eq_zero_iff (primitive_gradient_differentiableAt hF hC hxU)
    (primitive_fderiv_differentiableAt hF hC hxU)] at hv
  rw [hv, zero_apply]

/-- `PrimitiveRanks` at rank zero: the cubic term vanishes. -/
theorem cubic_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ 0 σ) : ∀ x ∈ Γ, iteratedFDeriv ℝ 3 Ψ x = 0 := by
  intro x hx
  ext m
  rw [iteratedFDeriv_three_apply hF hC (core_subset hF hx),
    cubic_eq_zero hF hC hx (hessian_zero_of_rank hF hC hS hx)]
  rfl

end Cubic

end PrimitiveRank

end QS
