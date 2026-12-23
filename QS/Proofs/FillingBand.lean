module

public import QS.Statements.FillingBand
public import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Proof of `QS.FillingBand` (`statements/FillingBand.md`).

* The axis is compact, so `V = U \ Γ` is open and the filling gives `FrameHyp V B s`;
* **bootstrap** (`chart_contDiff`): in a joint chart `∂_i X = W_i ∘ X` with the smooth frame
  fields `W_i = frameField B s b_i c_i` of `JointBoozerFrame` (`chart_fderiv`), so `C^n` gives
  `C^(n+1)`;
* **current** (`inner_curl_gradient_of_chart`): in a `C²` chart the constant rows
  `B(X)·∂_θX = b_θ`, `B(X)·∂_φX = b_φ` and the symmetry of `∂_θ∂_φX` give
  `curl B · (∂_θX × ∂_φX) = 0` (`row_deriv`, `inner_sub_inner_eq_curl`), and
  `∂_θX × ∂_φX = (det / |B|²) ∇s` with `det ≠ 0` (`cross_frameField_frameField`);
* **pressure** (`pressure_chart`): `∇p = curl B × B` is normal to the leaf, so `p ∘ X` has zero
  derivative;
* **interval** (`image_eq_Ioo`): `s(V)` is open (submersion), and order connected since `s`
  extended by `0` on `Γ` is continuous on the connected `U` (enclosed sublevels at arbitrarily
  small values); `inf = 0` by `small`, bounded by `bounded`.

The bootstrap and current tangency use only `FrameHyp`. -/

namespace QS.FillingBandProof

open scoped ContDiff Topology
open JointBoozer
open FillingExample (ext3 cross_apply0 cross_apply1 cross_apply2 inner_eq3 norm_sq_eq3)

/-! ### Algebra in `E3` -/

/-- Three vectors orthogonal to a nonzero `n` have zero triple product. -/
private theorem inner_cross_eq_zero {k b w n : E3} (hn : n ≠ 0) (hk : inner ℝ k n = 0)
    (hb : inner ℝ b n = 0) (hw : inner ℝ w n = 0) : inner ℝ (cross k b) w = 0 := by
  have hn2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  rw [inner_eq3] at hk hb hw ⊢
  simp only [cross_apply0, cross_apply1, cross_apply2]
  have key : ((k 1 * b 2 - k 2 * b 1) * w 0 + (k 2 * b 0 - k 0 * b 2) * w 1 +
      (k 0 * b 1 - k 1 * b 0) * w 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = 0 := by
    linear_combination
      (n 0 * (b 1 * w 2 - b 2 * w 1) + n 1 * (b 2 * w 0 - b 0 * w 2) +
        n 2 * (b 0 * w 1 - b 1 * w 0)) * hk +
      (n 0 * (w 1 * k 2 - w 2 * k 1) + n 1 * (w 2 * k 0 - w 0 * k 2) +
        n 2 * (w 0 * k 1 - w 1 * k 0)) * hb +
      (n 0 * (k 1 * b 2 - k 2 * b 1) + n 1 * (k 2 * b 0 - k 0 * b 2) +
        n 2 * (k 0 * b 1 - k 1 * b 0)) * hw
  exact (mul_eq_zero.1 key).resolve_right hn2

/-- The cross product of two frame vectors is a multiple of the normal. -/
private theorem cross_frameField_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3} (hB : B x ≠ 0)
    (hBn : inner ℝ (B x) (gradient s x) = 0) (β γ β' γ' : ℝ) :
    cross (frameField B s β γ x) (frameField B s β' γ' x) =
      ((β * γ' - β' * γ) / ‖B x‖ ^ 2) • gradient s x := by
  unfold frameField
  have hb2 : (B x) 0 ^ 2 + (B x) 1 ^ 2 + (B x) 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  rw [inner_eq3] at hBn
  rw [norm_sq_eq3, div_eq_mul_inv]
  have hk := inv_mul_cancel₀ hb2
  set k := ((B x) 0 ^ 2 + (B x) 1 ^ 2 + (B x) 2 ^ 2)⁻¹
  apply ext3 <;>
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply0, cross_apply1,
    cross_apply2]
  · linear_combination (k * (β * γ' - β' * γ) * gradient s x 0) * hk -
      (k ^ 2 * (β * γ' - β' * γ) * B x 0) * hBn
  · linear_combination (k * (β * γ' - β' * γ) * gradient s x 1) * hk -
      (k ^ 2 * (β * γ' - β' * γ) * B x 1) * hBn
  · linear_combination (k * (β * γ' - β' * γ) * gradient s x 2) * hk -
      (k ^ 2 * (β * γ' - β' * γ) * B x 2) * hBn

/-- The antisymmetric part of a derivative is the curl: `⟨M a, b⟩ - ⟨M b, a⟩ = curl · (a × b)`. -/
private theorem inner_sub_inner_eq_curl (F : E3 → E3) (x a b : E3) :
    inner ℝ (fderiv ℝ F x a) b - inner ℝ (fderiv ℝ F x b) a = inner ℝ (curl F x) (cross a b) := by
  have hexp : ∀ v : E3, fderiv ℝ F x v = v 0 • fderiv ℝ F x (EuclideanSpace.single 0 1) +
      v 1 • fderiv ℝ F x (EuclideanSpace.single 1 1) +
        v 2 • fderiv ℝ F x (EuclideanSpace.single 2 1) := by
    intro v
    conv_lhs => rw [show v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
        apply ext3 <;> simp]
    simp only [map_add, map_smul]
  rw [hexp a, hexp b]
  unfold curl partialDeriv
  simp only [inner_eq3, cross_apply0, cross_apply1, cross_apply2, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp
  ring

/-! ### The regular region -/

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}

private theorem isCompact_axis (h : IsMagneticAxis U Γ B) : IsCompact Γ := by
  obtain ⟨_, γ, L, hγ, hr, _⟩ := h
  rw [← hr]
  exact hγ.periodic.compact_of_continuous hγ.period_pos.ne' hγ.contDiff.continuous

private theorem isOpen_regular (h : IsQuasisymmetricFilling U Γ B p s) : IsOpen (U \ Γ) :=
  h.equilibrium.isOpen.sdiff (isCompact_axis h.axis).isClosed

private theorem frameHyp (h : IsQuasisymmetricFilling U Γ B p s) : FrameHyp (U \ Γ) B s :=
  ⟨isOpen_regular h, h.equilibrium.field_smooth.mono Set.sdiff_subset, h.label.smooth,
    fun x hx => h.nonzero x hx.1, h.label.regular, h.label.tangent⟩

/-! ### Smoothness of every joint chart -/

section Chart

variable {V : Set E3} {t : ℝ} {X : ℝ × ℝ → E3}

private theorem frameField_contDiffOn (hF : FrameHyp V B s) (n : ℕ) (β γ : ℝ) :
    ContDiffOn ℝ n (frameField B s β γ) V := fun x hx =>
  (JointBoozer.contDiffAt_frameField ((hF.contDiffAt_field hx).of_le (by exact_mod_cast le_top))
    ((hF.contDiffAt_label hx).of_le (by exact_mod_cast le_top)) (hF.nonzero x hx) β γ
    ).contDiffWithinAt

private theorem frameField_lin (B : E3 → E3) (s : E3 → ℝ) (x : E3) (bθ bφ cθ cφ a b : ℝ) :
    frameField B s (bθ * a + bφ * b) (cθ * a + cφ * b) x =
      a • frameField B s bθ cθ x + b • frameField B s bφ cφ x := by
  unfold frameField
  apply ext3 <;> simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring

/-- The derivative of a joint chart through the frame fields. -/
private theorem chart_fderiv_eq (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    {bθ bφ cθ cφ : ℝ} (h1 : HasBoozerCoefficients B s X (1, 0) bθ cθ)
    (h2 : HasBoozerCoefficients B s X (0, 1) bφ cφ) :
    fderiv ℝ X = fun u => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (frameField B s bθ cθ (X u)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (frameField B s bφ cφ (X u)) := by
  funext u
  refine ContinuousLinearMap.ext fun v => ?_
  rw [chart_fderiv hF hX h1 h2, frameField_lin]
  simp

/-- **Bootstrap.** Every joint chart on a leaf of the regular region is smooth. -/
private theorem chart_contDiff (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X) :
    ContDiff ℝ ∞ X := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  have mem : ∀ u, X u ∈ V := fun u => (chart_mem hX u).1
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 hX.contDiff.continuous
  | succ n ih =>
    have hd : ContDiff ℝ n (fderiv ℝ X) := by
      rw [chart_fderiv_eq hF hX h1 h2]
      exact (contDiff_const.smulRight ((frameField_contDiffOn hF n bθ cθ).comp_contDiff ih mem)).add
        (contDiff_const.smulRight ((frameField_contDiffOn hF n bφ cφ).comp_contDiff ih mem))
    push_cast
    rw [contDiff_succ_iff_fderiv]
    exact ⟨chart_differentiable hX, by simp, hd⟩

private theorem fderiv_apply_eq_inner (f : E3 → ℝ) (x w : E3) :
    fderiv ℝ f x w = inner ℝ (gradient f x) w := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- The derivative of a constant Boozer row `u ↦ ⟨B (X u), ∂_v X u⟩` in the direction `w`. -/
private theorem row_deriv (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    {v : ℝ × ℝ} {b : ℝ} (hrow : ∀ u, inner ℝ (B (X u)) (fderiv ℝ X u v) = b) (u w : ℝ × ℝ) :
    inner ℝ (B (X u)) (fderiv ℝ (fderiv ℝ X) u w v) +
      inner ℝ (fderiv ℝ B (X u) (fderiv ℝ X u w)) (fderiv ℝ X u v) = 0 := by
  have hXs := chart_contDiff hF hX
  have hx : X u ∈ V := (chart_mem hX u).1
  have hBd : DifferentiableAt ℝ B (X u) := (hF.contDiffAt_field hx).differentiableAt (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ X) :=
    (hXs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun y => B (X y)) ((fderiv ℝ B (X u)).comp (fderiv ℝ X u)) u :=
    hBd.hasFDerivAt.comp u ((chart_differentiable hX) u).hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ X y v)
      ((fderiv ℝ X u).comp (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) + (fderiv ℝ (fderiv ℝ X) u).flip v) u :=
    (hdd u).hasFDerivAt.clm_apply (hasFDerivAt_const v u)
  have hg := h1.inner ℝ h2
  rw [show (fun y => inner ℝ (B (X y)) (fderiv ℝ X y v)) = fun _ => b from funext hrow] at hg
  have e := congrArg (fun L => L w) ((hasFDerivAt_const b u).unique hg)
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, add_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add] at e
  linarith

/-- **Current.** In a joint chart, `curl B · ∇s = 0` at every point of the leaf. -/
private theorem inner_curl_gradient_of_chart (hF : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) :
    inner ℝ (curl B (X u)) (gradient s (X u)) = 0 := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  have hx : X u ∈ V := (chart_mem hX u).1
  have hXs := chart_contDiff hF hX
  have hsym : IsSymmSndFDerivAt ℝ X u :=
    hXs.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have eθ := row_deriv hF hX (v := ((0 : ℝ), (1 : ℝ))) (fun u => (h2 u).1) u ((1 : ℝ), (0 : ℝ))
  have eφ := row_deriv hF hX (v := ((1 : ℝ), (0 : ℝ))) (fun u => (h1 u).1) u ((0 : ℝ), (1 : ℝ))
  rw [hsym ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))] at eθ
  have hcurl := inner_sub_inner_eq_curl B (X u) (fderiv ℝ X u ((1 : ℝ), (0 : ℝ)))
    (fderiv ℝ X u ((0 : ℝ), (1 : ℝ)))
  have hcross : cross (fderiv ℝ X u ((1 : ℝ), (0 : ℝ))) (fderiv ℝ X u ((0 : ℝ), (1 : ℝ))) =
      ((bθ * cφ - bφ * cθ) / ‖B (X u)‖ ^ 2) • gradient s (X u) := by
    rw [chart_fderiv hF hX h1 h2, chart_fderiv hF hX h1 h2]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    exact cross_frameField_frameField (hF.nonzero _ hx) (hF.tangent _ hx) _ _ _ _
  rw [hcross, inner_smul_right] at hcurl
  have hdet : (bθ * cφ - bφ * cθ) / ‖B (X u)‖ ^ 2 ≠ 0 :=
    div_ne_zero (chart_det_ne_zero hF hX h1 h2)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.nonzero _ hx)))
  have hz : (bθ * cφ - bφ * cθ) / ‖B (X u)‖ ^ 2 * inner ℝ (curl B (X u)) (gradient s (X u)) = 0 := by
    rw [← hcurl]; linarith
  exact (mul_eq_zero.1 hz).resolve_left hdet

end Chart

/-- **Current** on the regular region of a quasisymmetric filling. -/
private theorem inner_curl_gradient (h : IsQuasisymmetricFilling U Γ B p s) {x : E3}
    (hx : x ∈ U \ Γ) : inner ℝ (curl B x) (gradient s x) = 0 := by
  obtain ⟨X, -, -, -, hX, -⟩ := h.quasisymmetric (s x) ⟨x, hx, rfl⟩
  have hmem : x ∈ Set.range X := by rw [hX.range_eq]; exact ⟨hx, rfl⟩
  obtain ⟨u, rfl⟩ := hmem
  exact inner_curl_gradient_of_chart (frameHyp h) hX u

/-- **Pressure.** `p` is constant along every joint chart. -/
private theorem pressure_chart (h : IsQuasisymmetricFilling U Γ B p s) {t : ℝ}
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf (U \ Γ) s t) B s X) (u w : ℝ × ℝ) :
    p (X u) = p (X w) := by
  have hF := frameHyp h
  have hpd : ∀ u, DifferentiableAt ℝ p (X u) := fun u =>
    (h.equilibrium.pressure_smooth.contDiffAt (h.equilibrium.isOpen.mem_nhds
      (chart_mem hX u).1.1)).differentiableAt (by simp)
  have hd : Differentiable ℝ (p ∘ X) := fun u => (hpd u).comp u (chart_differentiable hX u)
  refine is_const_of_fderiv_eq_zero hd (fun u => ?_) u w
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_comp u (hpd u) (chart_differentiable hX u)]
  have hx := (chart_mem hX u).1
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  rw [fderiv_apply_eq_inner, ← h.equilibrium.balance _ hx.1]
  refine inner_cross_eq_zero (hF.regular _ hx) (inner_curl_gradient h hx) (hF.tangent _ hx) ?_
  rw [real_inner_comm]
  exact chart_tangent hF hX u v

/-! ### The label interval -/

private theorem isOpen_image (h : IsQuasisymmetricFilling U Γ B p s) : IsOpen (s '' (U \ Γ)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hF := frameHyp h
  have hs := hF.contDiffAt_label hx
  have hd : HasFDerivAt s (fderiv ℝ s x) x := (hs.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hs.hasStrictFDerivAt hd (by simp)
  have hg := hF.regular x hx
  have hg2 : ‖gradient s x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
  have hsurj : ∀ c : ℝ, fderiv ℝ s x ((c / ‖gradient s x‖ ^ 2) • gradient s x) = c := by
    intro c
    rw [map_smul, fderiv_apply_eq_inner, real_inner_self_eq_norm_sq, smul_eq_mul,
      div_mul_cancel₀ _ hg2]
  rw [← hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun c => ⟨_, hsurj c⟩)]
  exact Filter.image_mem_map (hF.isOpen.mem_nhds hx)

private theorem convex_solidCover : Convex ℝ solidCover := by
  intro a ha b hb θ φ hθ hφ hθφ
  simp only [solidCover, Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, Prod.smul_fst,
    Prod.fst_add, smul_eq_mul] at ha hb ⊢
  obtain rfl : φ = 1 - θ := by linarith
  have hconv : (θ * a.2.1 + (1 - θ) * b.2.1) ^ 2 + (θ * a.2.2 + (1 - θ) * b.2.2) ^ 2 ≤
      θ * (a.2.1 ^ 2 + a.2.2 ^ 2) + (1 - θ) * (b.2.1 ^ 2 + b.2.2 ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hθ hφ)
      (add_nonneg (sq_nonneg (a.2.1 - b.2.1)) (sq_nonneg (a.2.2 - b.2.2)))]
  rcases hθ.eq_or_lt with h0 | h0
  · subst h0; nlinarith
  · nlinarith [mul_lt_mul_of_pos_left ha h0, mul_le_mul_of_nonneg_left hb.le hφ]

/-- The label extended by `0` on the axis is continuous on the solid. -/
private theorem continuousAt_extend (h : IsQuasisymmetricFilling U Γ B p s) {x : E3}
    (hx : x ∈ U) : ContinuousAt (Γᶜ.indicator s) x := by
  by_cases hxΓ : x ∈ Γ
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨y₀, hy₀, hlt⟩ := h.label.small ε hε
    have hin := (h.label.enclosed (s y₀) ⟨y₀, hy₀, rfl⟩).2 hxΓ
    filter_upwards [mem_interior_iff_mem_nhds.1 hin] with y hy
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxΓ), Real.dist_eq, sub_zero]
    rcases hy with hyΓ | ⟨hyV, hyt⟩
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hyΓ), abs_zero]
      exact hε
    · rw [Set.indicator_of_mem (Set.mem_compl hyV.2), abs_of_pos (h.label.pos y hyV)]
      linarith
  · have hs : ContinuousAt s x :=
      ((frameHyp h).contDiffAt_label ⟨hx, hxΓ⟩).continuousAt
    refine hs.congr ?_
    filter_upwards [(isOpen_regular h).mem_nhds ⟨hx, hxΓ⟩] with y hy
    rw [Set.indicator_of_mem (Set.mem_compl hy.2)]

private theorem ordConnected_image (h : IsQuasisymmetricFilling U Γ B p s) :
    Set.OrdConnected (s '' (U \ Γ)) := by
  have hU : IsPreconnected U := by
    obtain ⟨F, hFs, hFU, -, -⟩ := h.solid
    rw [← hFU]
    exact convex_solidCover.isPreconnected.image F hFs.continuousOn
  have hcont : ContinuousOn (Γᶜ.indicator s) U := fun x hx =>
    (continuousAt_extend h hx).continuousWithinAt
  refine ⟨?_⟩
  rintro _ ⟨xa, hxa, rfl⟩ _ ⟨xb, hxb, rfl⟩ z hz
  have hsub := (hU.image _ hcont).Icc_subset
    ⟨xa, hxa.1, Set.indicator_of_mem (Set.mem_compl hxa.2) s⟩
    ⟨xb, hxb.1, Set.indicator_of_mem (Set.mem_compl hxb.2) s⟩
  obtain ⟨y, hyU, hy⟩ := hsub hz
  by_cases hyΓ : y ∈ Γ
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hyΓ)] at hy
    have := h.label.pos xa hxa
    linarith [hz.1]
  · rw [Set.indicator_of_mem (Set.mem_compl hyΓ)] at hy
    exact ⟨y, ⟨hyU, hyΓ⟩, hy⟩

/-- **Interval.** The label takes exactly the values of an interval `(0, c)`. -/
private theorem image_eq_Ioo (h : IsQuasisymmetricFilling U Γ B p s) :
    ∃ c : ℝ, 0 < c ∧ s '' (U \ Γ) = Set.Ioo 0 c := by
  have hJo := isOpen_image h
  have hJc := ordConnected_image h
  obtain ⟨c₀, hc₀⟩ := h.label.bounded
  have hbdd : BddAbove (s '' (U \ Γ)) := ⟨c₀, by rintro _ ⟨x, hx, rfl⟩; exact hc₀ x hx⟩
  obtain ⟨x₁, hx₁, -⟩ := h.label.small 1 one_pos
  have hne : (s '' (U \ Γ)).Nonempty := ⟨s x₁, x₁, hx₁, rfl⟩
  refine ⟨sSup (s '' (U \ Γ)),
    lt_of_lt_of_le (h.label.pos x₁ hx₁) (le_csSup hbdd ⟨x₁, hx₁, rfl⟩), ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := id hz
    refine ⟨h.label.pos x hx, ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo _ hz
    have hmem : s x + ε / 2 ∈ s '' (U \ Γ) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith)
    linarith [le_csSup hbdd hmem]
  · rintro ⟨hz0, hzc⟩
    obtain ⟨b, hb, hzb⟩ := exists_lt_of_lt_csSup hne hzc
    obtain ⟨y, hy, hyz⟩ := h.label.small z hz0
    exact hJc.out ⟨y, hy, rfl⟩ hb ⟨hyz.le, hzb.le⟩

end QS.FillingBandProof

open QS QS.FillingBandProof in
public theorem QS.FillingBand.proof : QS.FillingBand := by
  intro U Γ B p s h
  dsimp only
  have hF := frameHyp h
  obtain ⟨x₁, hx₁, -⟩ := h.label.small 1 one_pos
  have hpress : ∀ t ∈ s '' (U \ Γ), ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t,
      p x = p y := by
    intro t ht x hx y hy
    obtain ⟨X, -, -, -, hX, -⟩ := h.quasisymmetric t ht
    rw [← hX.range_eq] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact pressure_chart h hX u w
  refine ⟨⟨h.equilibrium.isOpen, h.equilibrium.field_smooth, h.equilibrium.pressure_smooth,
      h.nonzero, h.equilibrium.solenoidal, h.equilibrium.balance⟩,
    fun t _ X hX => chart_contDiff hF hX, fun x hx => inner_curl_gradient h hx,
    image_eq_Ioo h, ⟨⟨hF.isOpen, hF.field, h.equilibrium.pressure_smooth.mono Set.sdiff_subset,
      hF.nonzero, fun x hx => h.equilibrium.solenoidal x hx.1,
      fun x hx => h.equilibrium.balance x hx.1⟩,
    ⟨hF.isOpen, isOpen_image h, ordConnected_image h, ⟨s x₁, x₁, hx₁, rfl⟩, rfl, h.label.smooth,
      h.label.regular, h.label.tangent, h.label.compact, h.label.connected, hpress⟩⟩, ?_⟩
  intro t ht
  obtain ⟨X, -, -, -, hX, -⟩ := h.quasisymmetric t ht
  exact ⟨X, hX⟩
