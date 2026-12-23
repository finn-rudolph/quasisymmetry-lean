module

public import QS.Proofs.OpenLineCriterion
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.PathConnected

/-! # Lowering the label without changing the strength history (step B11)

At a point where `(s, F ∘ Φ_i, F ∘ Φ_j)` are local coordinates, follow the
curve on which the last two are constant. By the rank bound every other
observable has its gradient in the span of these two, so it is constant on
the curve as well. The curve crosses the flux surfaces, so some point on a
lower surface has the same strength history. Only this local statement at
one point is needed, no transport of whole surfaces.
-/

public section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow JointBoozer Metric
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {i j : ℝ}

private theorem cross_ne_of_coords (h : IsNestedEquilibrium U Γ B p s)
    (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ)
    (hi : Function.Injective (fderiv ℝ (coords B s φ i j) x)) :
    cross (gradient (wave B φ i) x) (gradient (wave B φ j) x) ≠ 0 := by
  have hs : Function.Surjective (fderiv ℝ (coords B s φ i j) x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × ℝ × ℝ) by simp)).mp hi
  obtain ⟨v, hv⟩ := hs (0,1,0)
  obtain ⟨w, hw⟩ := hs (0,0,1)
  rw [coords_deriv h hb hf hx] at hv hw
  have hi₁ : fderiv ℝ (wave B φ i) x v = 1 := congrArg (fun z => z.2.1) hv
  have hj₁ : fderiv ℝ (wave B φ j) x v = 0 := congrArg (fun z => z.2.2) hv
  have hj₂ : fderiv ℝ (wave B φ j) x w = 1 := congrArg (fun z => z.2.2) hw
  rw [fderiv_eq_inner_gradient] at hi₁ hj₁ hj₂
  intro he
  have H := cross_cross_eq_left (gradient (wave B φ i) x) (gradient (wave B φ j) x) v
  rw [he, cross_zero_left, hi₁, hj₁, one_smul, zero_smul, sub_zero] at H
  rw [← H, inner_zero_left] at hj₂
  exact zero_ne_one hj₂

private theorem all_waves_zero (hr : RankBound B φ U) (hx : x ∈ U)
    (hne : cross (gradient (wave B φ i) x) (gradient (wave B φ j) x) ≠ 0)
    {v : E3} (hi : fderiv ℝ (wave B φ i) x v = 0) (hj : fderiv ℝ (wave B φ j) x v = 0)
    (k : ℝ) : fderiv ℝ (wave B φ k) x v = 0 := by
  rw [fderiv_eq_inner_gradient, real_inner_comm] at hi hj
  have he := congrArg (inner ℝ (gradient (wave B φ k) x)) (smul_of_inner_eq_zero hi hj)
  rw [inner_smul_right, inner_smul_right, hr i j k _ hx, mul_zero] at he
  rw [fderiv_eq_inner_gradient]
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))

/-- The inverse coordinate curve with fixed second and third coordinates. -/
private theorem section_curve (h : IsNestedEquilibrium U Γ B p s)
    (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ)
    (hi : Function.Injective (fderiv ℝ (coords B s φ i j) x)) :
    ∃ γ : ℝ → E3, γ (s x) = x ∧ ContDiffAt ℝ 1 γ (s x) ∧
      ∀ᶠ r in 𝓝 (s x), coords B s φ i j (γ r) = (r, pair B φ i j x) := by
  let g := coords B s φ i j
  let e := (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × ℝ × ℝ) by simp)).mp hi⟩).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 1 g x := (coords_smooth h hb hf hx i j).of_le (by simp)
  have hd : HasFDerivAt g (e : E3 →L[ℝ] ℝ × ℝ × ℝ) x :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  let A (r : ℝ) := (r, pair B φ i j x)
  have hA : ContDiffAt ℝ 1 A (s x) := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨hc.localInverse hd one_ne_zero ∘ A, hc.localInverse_apply_image hd one_ne_zero,
    (hc.to_localInverse hd one_ne_zero).comp (s x) (f := A) hA, ?_⟩
  exact hA.continuousAt.eventually (hc.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse

/-- Step B11. Under the rank bound, a point where the label and two
observables are local coordinates has the same strength history as some
point on a lower flux surface. -/
theorem descend (h : IsNestedEquilibrium U Γ B p s)
    (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ)
    (hr : RankBound B φ U) (hx : x ∈ U \ Γ)
    (hi : Function.Injective (fderiv ℝ (coords B s φ i j) x)) :
    ∃ y ∈ U \ Γ, s y < s x ∧ ∀ k, wave B φ k y = wave B φ k x := by
  obtain ⟨γ, h0, hc, he⟩ := section_curve h hb hf hx hi
  have hn := cross_ne_of_coords h hb hf hx hi
  have hg (k : ℝ) : ContDiffAt ℝ 1 (gradient (wave B φ k)) x :=
    contDiffAt_gradient (wave_analytic hb hf k _ hx.1).contDiffAt
  have hnear : ∀ᶠ y in 𝓝 x, cross (gradient (wave B φ i) y) (gradient (wave B φ j) y) ≠ 0 :=
    (contDiffAt_cross (hg i) (hg j)).continuousAt.eventually_ne hn
  have hv : Tendsto γ (𝓝 (s x)) (𝓝 x) := by simpa only [h0] using hc.continuousAt.tendsto
  have hd : ∀ᶠ r in 𝓝 (s x), γ r ∈ U \ Γ ∧ s (γ r) = r ∧
      ∀ k, HasDerivAt (wave B φ k ∘ γ) 0 r := by
    filter_upwards [hv.eventually hnear, hv.eventually ((Analytic.isOpen_regular h).eventually_mem hx),
      hc.eventually (by simp), eventually_eventually_nhds.mpr he] with r hnr hm hcr her
    refine ⟨hm, congrArg Prod.fst her.self_of_nhds, ?_⟩
    have hw (k : ℝ) := (wave_analytic hb hf k _ hm.1).differentiableAt.hasFDerivAt.comp_hasDerivAt
      r (hcr.differentiableAt one_ne_zero).hasDerivAt
    have hi' := (hw i).unique ((hasDerivAt_const r (wave B φ i x)).congr_of_eventuallyEq
      (her.mono fun _ h => congrArg (fun z => z.2.1) h))
    have hj' := (hw j).unique ((hasDerivAt_const r (wave B φ j x)).congr_of_eventuallyEq
      (her.mono fun _ h => congrArg (fun z => z.2.2) h))
    intro k
    exact (all_waves_zero hr hm.1 hnr hi' hj' k) ▸ hw k
  obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhds_iff.mp hd
  obtain ⟨r, hr', hrx⟩ := ((frequently_lt_nhds (s x)).and_eventually
    (show ∀ᶠ r in 𝓝 (s x), r ∈ ball (s x) ε from ball_mem_nhds _ hε)).exists
  obtain ⟨hm, hs, -⟩ := hb' hrx
  refine ⟨γ r, hm, hs.trans_lt hr', fun k => ?_⟩
  have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (s x) ε).isPreconnected
    (fun z hz => ((hb' hz).2.2 k).differentiableAt.differentiableWithinAt)
    (fun z hz => ((hb' hz).2.2 k).deriv) hrx (mem_ball_self hε)
  simpa only [Function.comp_apply, h0] using H

end QS.OpenLine
