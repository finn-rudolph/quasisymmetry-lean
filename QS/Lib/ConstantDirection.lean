module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # A gradient of constant direction (step A10)

Let `f` be a `C²` function on the plane such that `df` and each of its
directional derivatives are linearly dependent at every point. Then some
fixed nonzero vector is annihilated by `df` everywhere.

Near a point where `df ≠ 0` the kernel of `df` is constant, by the quotient
rule. Symmetry of the Hessian then makes `df` itself constant along the
kernel line through the point, as far as the line goes. Two such lines in
different directions would meet in a point where `df` has two different
kernels.
-/

public section

namespace QS.Analytic

open Filter Topology Metric

variable {f : ℝ × ℝ → ℝ}

/-- Near a point where `df ≠ 0`, the kernel of `df` is constant. -/
theorem eventually_kernel (hf : ContDiff ℝ 2 f)
    (h : ∀ u v a b, fderiv ℝ f u a * fderiv ℝ (fderiv ℝ f) u v b =
      fderiv ℝ f u b * fderiv ℝ (fderiv ℝ f) u v a) {w a k : ℝ × ℝ}
    (ha : fderiv ℝ f w a ≠ 0) (hk : fderiv ℝ f w k = 0) :
    ∀ᶠ u in 𝓝 w, fderiv ℝ f u k = 0 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ f) := hd.differentiable one_ne_zero
  have hap : ∀ b : ℝ × ℝ, Differentiable ℝ (fun u : ℝ × ℝ => fderiv ℝ f u b) := fun b u =>
    (hdd u).clm_apply (differentiableAt_const b)
  have hev : ∀ᶠ u in 𝓝 w, fderiv ℝ f u a ≠ 0 :=
    (hap a w).continuousAt.eventually_ne ha
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hder : ∀ b u v : ℝ × ℝ,
      fderiv ℝ (fun u : ℝ × ℝ => fderiv ℝ f u b) u v = fderiv ℝ (fderiv ℝ f) u v b := by
    intro b u v
    have := (hdd u).hasFDerivAt.clm_apply (hasFDerivAt_const b u)
    rw [this.fderiv]
    simp
  have hq : ∀ u ∈ ball w r,
      HasFDerivAt (fun u : ℝ × ℝ => (fderiv ℝ f u a)⁻¹ * fderiv ℝ f u k) (0 : ℝ × ℝ →L[ℝ] ℝ) u := by
    intro u hu
    have hane := hball u hu
    have h1 := ((hasDerivAt_inv hane).comp_hasFDerivAt u (hap a u).hasFDerivAt).mul
      (hap k u).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [Function.comp_apply, add_apply, smul_apply, hder, smul_eq_mul, zero_apply]
    have := h u v a k
    field_simp
    linear_combination this
  filter_upwards [ball_mem_nhds w hr] with u hu
  have := (convex_ball w r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun u : ℝ × ℝ => (fderiv ℝ f u a)⁻¹ * fderiv ℝ f u k)
    (fun u hu => (hq u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [fderivWithin_of_isOpen isOpen_ball hu]
      exact (hq u hu).fderiv) hu (mem_ball_self hr)
  simp only [hk, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (hball u hu))

/-- A locally constant null direction is also killed by the Hessian. -/
theorem hessian_zero_of_eventually {u k : ℝ × ℝ} (hf : ContDiff ℝ 2 f)
    (hk : ∀ᶠ z in 𝓝 u, fderiv ℝ f z k = 0) (v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f) u v k = 0 := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero u).hasFDerivAt
  have h := hd.clm_apply (hasFDerivAt_const k u)
  have he := h.unique ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hk)
  simpa using congrArg (fun L => L v) he

/-- Symmetry of the Hessian now gives zero derivative of the full
differential along the kernel line, as long as it stays in the neighbourhood. -/
private theorem derivative_on_line (hf : ContDiff ℝ 2 f) {w k : ℝ × ℝ} {t : ℝ}
    (hk : ∀ᶠ z in 𝓝 (w + t • k), fderiv ℝ f z k = 0) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (w + r • k)) 0 t := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hl : HasDerivAt (fun r : ℝ => w + r • k) k t := by
    simpa using ((hasDerivAt_id t).smul_const k).const_add w
  have hs : IsSymmSndFDerivAt ℝ f (w + t • k) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hz : fderiv ℝ (fderiv ℝ f) (w + t • k) k = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hs k v, hessian_zero_of_eventually hf hk]
    rfl
  have h := (hd _).hasFDerivAt.comp_hasDerivAt t hl
  rw [hz] at h
  exact h

/-- Along the kernel line of `df w ≠ 0` the differential is constant. -/
theorem fderiv_line (hf : ContDiff ℝ 2 f)
    (h : ∀ u v a b, fderiv ℝ f u a * fderiv ℝ (fderiv ℝ f) u v b =
      fderiv ℝ f u b * fderiv ℝ (fderiv ℝ f) u v a) {w k : ℝ × ℝ}
    (ha : fderiv ℝ f w ≠ 0) (hk : fderiv ℝ f w k = 0) (τ : ℝ) :
    fderiv ℝ f (w + τ • k) = fderiv ℝ f w := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hcl : IsClosed {τ : ℝ | fderiv ℝ f (w + τ • k) = fderiv ℝ f w} :=
    isClosed_eq (hd.continuous.comp (by fun_prop)) continuous_const
  have hop : IsOpen {τ : ℝ | fderiv ℝ f (w + τ • k) = fderiv ℝ f w} := by
    rw [isOpen_iff_mem_nhds]
    intro τ₁ (h₁ : fderiv ℝ f (w + τ₁ • k) = fderiv ℝ f w)
    set z := w + τ₁ • k
    obtain ⟨a, ha'⟩ : ∃ a, fderiv ℝ f z a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha (h₁ ▸ ContinuousLinearMap.ext hcon)
    have hev := eventually_kernel hf h ha' (by rw [h₁]; exact hk)
    have hc : ContinuousAt (fun t : ℝ => w + t • k) τ₁ := by fun_prop
    have hd0 : ∀ᶠ t : ℝ in 𝓝 τ₁, HasDerivAt (fun r : ℝ => fderiv ℝ f (w + r • k)) 0 t :=
      (hc.eventually hev.eventually_nhds).mono fun _ ht => derivative_on_line hf ht
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hd0
    filter_upwards [ball_mem_nhds τ₁ hr] with τ hτ
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₁ r).isPreconnected
      (fun t ht => (hball t ht).differentiableAt.differentiableWithinAt)
      (fun {t} ht => (hball t ht).deriv) hτ (mem_ball_self hr)).trans h₁
  have hne : {τ : ℝ | fderiv ℝ f (w + τ • k) = fderiv ℝ f w}.Nonempty :=
    ⟨0, by show fderiv ℝ f (w + (0 : ℝ) • k) = fderiv ℝ f w; rw [zero_smul, add_zero]⟩
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  have hm : τ ∈ {τ : ℝ | fderiv ℝ f (w + τ • k) = fderiv ℝ f w} := by rw [huniv]; trivial
  exact hm

private theorem expand_form (L : ℝ × ℝ →L[ℝ] ℝ) (a : ℝ × ℝ) :
    L a = a.1 * L (1, 0) + a.2 * L (0, 1) := by
  conv_lhs => rw [show a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul]
  rfl

private theorem kernel_vector (L : ℝ × ℝ →L[ℝ] ℝ) (hL : L ≠ 0) :
    (L (0, 1), -L (1, 0)) ≠ (0 : ℝ × ℝ) ∧ L (L (0, 1), -L (1, 0)) = 0 := by
  refine ⟨fun hz => hL ?_, by rw [expand_form]; ring⟩
  simp only [Prod.mk_eq_zero, neg_eq_zero] at hz
  refine ContinuousLinearMap.ext fun a => ?_
  rw [expand_form L a, hz.1, hz.2]
  simp

/-- Step A10. If `df` and all its directional derivatives are pairwise
dependent, one nonzero vector is annihilated by `df` at every point. -/
theorem exists_constant_direction (hf : ContDiff ℝ 2 f)
    (h : ∀ u v a b, fderiv ℝ f u a * fderiv ℝ (fderiv ℝ f) u v b =
      fderiv ℝ f u b * fderiv ℝ (fderiv ℝ f) u v a) :
    ∃ k : ℝ × ℝ, k ≠ 0 ∧ ∀ u, fderiv ℝ f u k = 0 := by
  by_cases h0 : ∀ u, fderiv ℝ f u = 0
  · exact ⟨(1, 0), by simp, fun u => by rw [h0]; rfl⟩
  push Not at h0
  obtain ⟨w, hw⟩ := h0
  obtain ⟨hk0, hk⟩ := kernel_vector _ hw
  set k : ℝ × ℝ := (fderiv ℝ f w (0, 1), -fderiv ℝ f w (1, 0))
  refine ⟨k, hk0, fun u => ?_⟩
  by_contra hu
  have hu0 : fderiv ℝ f u ≠ 0 := fun hz => hu (by rw [hz]; rfl)
  obtain ⟨-, hl⟩ := kernel_vector _ hu0
  set l : ℝ × ℝ := (fderiv ℝ f u (0, 1), -fderiv ℝ f u (1, 0))
  -- the two lines meet, since `k` and `l` are independent
  have hdet : k.1 * l.2 - k.2 * l.1 ≠ 0 := by
    intro hz
    apply hu
    rw [expand_form _ k]
    simp only [l] at hz
    linear_combination -hz
  obtain ⟨τ, σ, hmeet⟩ : ∃ τ σ : ℝ, w + τ • k = u + σ • l := by
    set D := k.1 * l.2 - k.2 * l.1 with hD
    refine ⟨((u.1 - w.1) * l.2 - (u.2 - w.2) * l.1) / D,
      ((u.1 - w.1) * k.2 - (u.2 - w.2) * k.1) / D, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      rw [hD]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      rw [hD]; ring
  have e1 := fderiv_line hf h hw hk τ
  have e2 := fderiv_line hf h hu0 hl σ
  rw [hmeet, e2] at e1
  exact hu (by rw [e1]; exact hk)

end QS.Analytic
