module

public import QS.Proofs.ZeroJoinEstimates
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.ZeroJoinSlab
public import QS.Proofs.ZeroJoinAverage
import Mathlib.Analysis.Calculus.MeanValue
import QS.Proofs.ZeroJoinFacts
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Regularity of the rotation mean on an invariant collar. -/

public section

namespace QS

open Set Metric Real
open scoped ContDiff

/-- The rotation is jointly smooth in the point and the angle. -/
theorem contDiff_rotatePoint_uncurry (o e : E3) :
    ContDiff ℝ ∞ fun q : E3 × ℝ => rotatePoint o e q.2 q.1 := by
  unfold rotatePoint rotateVector
  have hc : ContDiff ℝ ∞ fun y : E3 => cross e y := by
    have : (fun y : E3 => cross e y) = fun y => crossLeftCLM e y := by
      funext y; rw [crossLeftCLM_apply]
    rw [this]; exact (crossLeftCLM e).contDiff
  have h1 : ContDiff ℝ ∞ fun q : E3 × ℝ => q.1 - o := contDiff_fst.sub contDiff_const
  have hcos : ContDiff ℝ ∞ fun q : E3 × ℝ => Real.cos q.2 := Real.contDiff_cos.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ fun q : E3 × ℝ => Real.sin q.2 := Real.contDiff_sin.comp contDiff_snd
  exact contDiff_const.add (((hcos.smul h1).add (hsin.smul (hc.comp h1))).add
    (((contDiff_const.sub hcos).mul (h1.inner ℝ contDiff_const)).smul contDiff_const))

/-- **The rotation average is smooth** where all rotation orbits stay in the domain of `Ψ`. -/
theorem contDiffOn_orbitMean {o e : E3} {Ψ : E3 → ℝ} {V U : Set E3} (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hU : IsOpen U) (horb : ∀ x ∈ U, ∀ u, rotatePoint o e u x ∈ V) :
    ContDiffOn ℝ ∞ (orbitMean o e Ψ) U := by
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun x u => Ψ (rotatePoint o e u x))
      (U ×ˢ uIcc 0 (2 * Real.pi)) :=
    hΨ.comp (contDiff_rotatePoint_uncurry o e).contDiffOn fun q hq => horb q.1 hq.1 q.2
  have hint := hf.parametric_intervalIntegral (μ := MeasureTheory.volume) hU
  exact hint.const_smul ((2 * Real.pi)⁻¹ : ℝ) |>.congr fun x _ => by
    simp only [orbitMean, smul_eq_mul]

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- **`ψ` is smooth on every collar inside the band.** -/
theorem JoinSetting.contDiffOn_orbitMean_collar
    (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) {r : ℝ}
    (hr : cthickening r (leaf V s t₀) ⊆ V) :
    ContDiffOn ℝ ∞ (orbitMean o e Ψ) (thickening r (leaf V s t₀)) := by
  have hSinv : ∀ x ∈ leaf V s t₀, ∀ φ, rotatePoint o e φ x ∈ leaf V s t₀ :=
    rotatePoint_mem_leaf h.action.action h.unit h.action.label_invariant
      (eqOn_of_matchesRotationToAllOrders h.flat)
  exact contDiffOn_orbitMean h.action.primitive.smooth isOpen_thickening fun x hx u =>
    hr (thickening_subset_cthickening r _ (rotatePoint_mem_thickening h.unit hSinv hx u))

namespace OrbitAverage

/-- `⟨∇Ψ, K - R⟩` has zero derivative on `S`. -/
theorem fderiv_primitive_departure_eq_zero (hV : IsOpen V) (hP : IsActionPrimitive V B K Ψ)
    (hK : ContDiffOn ℝ ∞ K V) {S : Set E3} (hSV : S ⊆ V)
    (hflat : MatchesRotationToAllOrders S K o e) :
    ∀ x ∈ S, fderiv ℝ (fun y => inner ℝ (gradient Ψ y) ((K - rotationField o e) y)) x = 0 := by
  intro x hx
  have hgr : DifferentiableAt ℝ (gradient Ψ) x :=
    ((contDiffOn_gradient hP.smooth hV).contDiffAt (hV.mem_nhds (hSV hx))).differentiableAt
      (by simp)
  have hvd : DifferentiableAt ℝ (K - rotationField o e) x :=
    ((hK.sub (contDiff_rotationField o e).contDiffOn).contDiffAt
      (hV.mem_nhds (hSV hx))).differentiableAt (by simp)
  rw [(hgr.hasFDerivAt.inner ℝ hvd.hasFDerivAt).fderiv]
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    JoinSetting.flat_derivative hflat x hx, Pi.sub_apply, eqOn_of_matchesRotationToAllOrders hflat hx,
    sub_self, zero_apply, inner_zero_right, add_zero]

/-- **`dψ̄ = dΨ` on the join** on an invariant collar. -/
theorem fderiv_orbitMean_eq (hV : IsOpen V) (he : ‖e‖ = 1) (hP : IsActionPrimitive V B K Ψ)
    (hK : ContDiffOn ℝ ∞ K V) {S : Set E3} (hS : IsCompact S)
    (hSinv : ∀ y ∈ S, ∀ φ : ℝ, rotatePoint o e φ y ∈ S)
    (hflat : MatchesRotationToAllOrders S K o e) {W : Set E3} (hW : IsOpen W) (hWV : W ⊆ V)
    (hWinv : ∀ y ∈ W, ∀ u : ℝ, rotatePoint o e u y ∈ W) (hSW : S ⊆ W) :
    ∀ x ∈ S, fderiv ℝ (orbitMean o e Ψ) x = fderiv ℝ Ψ x := by
  intro x hx
  set g := fun y => inner ℝ (gradient Ψ y) ((K - rotationField o e) y) with hgdef
  have hSV : S ⊆ V := hSW.trans hWV
  have hg : ContDiffOn ℝ ∞ g V :=
    (contDiffOn_gradient hP.smooth hV).inner ℝ (hK.sub (contDiff_rotationField o e).contDiffOn)
  have hψ : ContDiffOn ℝ ∞ (orbitMean o e Ψ) W :=
    contDiffOn_orbitMean hP.smooth hW fun y hy u => hWV (hWinv y hy u)
  have hΨd : DifferentiableAt ℝ Ψ x :=
    (hP.smooth.contDiffAt (hV.mem_nhds (hSV hx))).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ (orbitMean o e Ψ) x :=
    (hψ.contDiffAt (hW.mem_nhds (hSW hx))).differentiableAt (by simp)
  obtain ⟨r, hr0, hrW⟩ := Metric.isOpen_iff.1 hW x (hSW hx)
  have hbound : ∀ η > 0, ‖fderiv ℝ Ψ x - fderiv ℝ (orbitMean o e Ψ) x‖ ≤ 2 * π * η := by
    intro η hη
    have hc1 : ContinuousOn (fun y => ‖fderiv ℝ g y‖) V :=
      (hg.continuousOn_fderiv_of_isOpen hV (by simp)).norm
    set U := V ∩ (fun y => ‖fderiv ℝ g y‖) ⁻¹' Set.Iio η with hUdef
    have hUo : IsOpen U := hc1.isOpen_inter_preimage hV isOpen_Iio
    have hSU : S ⊆ U := fun y hy => ⟨hSV hy, by
      simp only [Set.mem_preimage, Set.mem_Iio, hgdef]
      rw [fderiv_primitive_departure_eq_zero hV hP hK hSV hflat y hy, norm_zero]; exact hη⟩
    obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hUo hSU
    rw [← fderiv_sub hΨd hψd]
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [ball_mem_nhds x (lt_min hδ hr0)] with y hy
    have hyx : dist y x < min δ r := hy
    have hyW : y ∈ W := hrW (lt_of_lt_of_le hyx (min_le_right _ _))
    have hL : ∀ t, |g (rotatePoint o e t y) - g (rotatePoint o e t x)| ≤ η * ‖y - x‖ := by
      intro t
      set z := rotatePoint o e t x
      have hzS : z ∈ S := hSinv x hx t
      have hball : Metric.ball z δ ⊆ U := fun w hw =>
        hδU (thickening_subset_cthickening δ S (mem_thickening_iff.2 ⟨z, hzS, hw⟩))
      have hyz : rotatePoint o e t y ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, dist_rotatePoint he]
        exact lt_of_lt_of_le hyx (min_le_left _ _)
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (C := η)
        (fun w hw => (hg.contDiffAt (hV.mem_nhds (hball hw).1)).differentiableAt (by simp))
        (fun w hw => (hball hw).2.le) (convex_ball z δ) (Metric.mem_ball_self hδ) hyz
      rw [Real.norm_eq_abs, ← dist_eq_norm, dist_rotatePoint he, dist_eq_norm] at hmv
      exact hmv
    have H := abs_sub_orbitMean_sub_le hV he hP (x := y) (y := x)
      (fun u => hWV (hWinv y hyW u)) (fun u => hWV (hWinv x (hSW hx) u)) (L := η) hL
    rw [Real.norm_eq_abs]
    calc |(Ψ y - orbitMean o e Ψ y) - (Ψ x - orbitMean o e Ψ x)| ≤ 2 * π * (η * ‖y - x‖) := H
      _ = 2 * π * η * ‖y - x‖ := by ring
  have hzero : ‖fderiv ℝ Ψ x - fderiv ℝ (orbitMean o e Ψ) x‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    have := hbound (‖fderiv ℝ Ψ x - fderiv ℝ (orbitMean o e Ψ) x‖ / (4 * π)) (by positivity)
    have hπ : 0 < π := pi_pos
    have : 2 * π * (‖fderiv ℝ Ψ x - fderiv ℝ (orbitMean o e Ψ) x‖ / (4 * π)) =
        ‖fderiv ℝ Ψ x - fderiv ℝ (orbitMean o e Ψ) x‖ / 2 := by field_simp; ring
    linarith
  rw [norm_eq_zero, sub_eq_zero] at hzero
  exact hzero.symm

end OrbitAverage

/-- **`dψ = dΨ` on the joining leaf.** Hence `∇ψ = ∇Ψ = a(t₀) ∇s ≠ 0` there. -/
theorem JoinSetting.fderiv_orbitMean_eq_on_leaf
    (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) {r : ℝ} (hr0 : 0 < r)
    (hr : cthickening r (leaf V s t₀) ⊆ V) :
    ∀ x ∈ leaf V s t₀, fderiv ℝ (orbitMean o e Ψ) x = fderiv ℝ Ψ x := by
  have rot := rotatePoint_mem_leaf h.action.action h.unit h.action.label_invariant
    (eqOn_of_matchesRotationToAllOrders h.flat)
  exact OrbitAverage.fderiv_orbitMean_eq h.band.label.isOpen h.unit h.action.primitive
    h.action.action.generator_smooth (h.band.label.compact _ h.mem) rot h.flat
    isOpen_thickening ((thickening_subset_cthickening r _).trans hr)
    (fun _ hx => rotatePoint_mem_thickening h.unit rot hx) (self_subset_thickening hr0 _)

end QS
