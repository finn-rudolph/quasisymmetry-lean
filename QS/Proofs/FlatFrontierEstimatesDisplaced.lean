module

public import QS.Statements.FlatFrontierEstimates
import QS.Lib.FrenetCross
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesRotating
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Thickening

/-! Displaced evaluation (closure rule 6). For `f ∘ χ ∈ 𝔏`, `f` smooth with
bounded derivatives near the slab, and a displacement `Δ = g ∘ χ - χ ∈ 𝔏`,
`|f(χ + Δ) - f(χ)| ≤ (|Df(χ)| + C |Δ|) |Δ| ≤ C F^{2-γ}`: `|Df(χ)|` is small by the chart
(bounded inverse differential). Faà di Bruno bounds every derivative uniformly, and the
interpolation estimate for uniform families gives `𝔔`. -/

namespace QS.FlatCollar

open Set Filter Topology Metric Real
open scoped ContDiff Nat

public theorem norm_le_three_mul_d {w : E3} {M : ℝ} (h : ∀ i, |w i| ≤ M) : ‖w‖ ≤ 3 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have h2 : ‖w‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [norm_sq_eq_coords]
    have h0 := sq_le_sq' (abs_le.1 (h 0)).1 (abs_le.1 (h 0)).2
    have h1 := sq_le_sq' (abs_le.1 (h 1)).1 (abs_le.1 (h 1)).2
    have h2 := sq_le_sq' (abs_le.1 (h 2)).1 (abs_le.1 (h 2)).2
    nlinarith
  nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 3 * M), sq_nonneg (‖w‖ + 3 * M)]

/-- A derivative of a physical vector of signals, bounded by those of its complex components. -/
theorem norm_iteratedFDeriv_e3_le {l : ℕ} {F : ℝ × ℝ × ℝ → E3} {y : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ F y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin 3, ‖iteratedFDeriv ℝ l (fun y => (F y i : ℂ)) y‖ ≤ M) :
    ‖iteratedFDeriv ℝ l F y‖ ≤ 3 * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hcomp : ∀ i : Fin 3, |iteratedFDeriv ℝ l F y m i| ≤ M * ∏ k, ‖m k‖ := by
    intro i
    set L : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) with hL
    have hfun : (fun y => (F y i : ℂ)) = L ∘ F := by funext z; simp [hL]
    have hc : iteratedFDeriv ℝ l (fun y => (F y i : ℂ)) y =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ l F y) := by
      rw [hfun]; exact L.iteratedFDeriv_comp_left hf (by simp)
    have h1 := (iteratedFDeriv ℝ l (fun y => (F y i : ℂ)) y).le_opNorm m
    rw [hc] at h1
    have h2 : ‖(L.compContinuousMultilinearMap (iteratedFDeriv ℝ l F y)) m‖ =
        |iteratedFDeriv ℝ l F y m i| := by
      simp [hL]
    rw [h2] at h1
    have h3 := h i
    rw [hc] at h3
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  calc _ ≤ 3 * (M * ∏ k, ‖m k‖) := norm_le_three_mul_d hcomp
    _ = 3 * M * ∏ k, ‖m k‖ := by ring

/-- A Taylor step of order two for a scalar with bounded second derivative. -/
theorem second_order_c {f : E3 → ℂ} {U : Set E3} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x z : E3} {r C₂ : ℝ} (hball : ball x r ⊆ U)
    (hC₂ : ∀ w ∈ U, ‖iteratedFDeriv ℝ 2 f w‖ ≤ C₂) (hz : z ∈ ball x r) :
    ‖f z - f x‖ ≤ (‖fderiv ℝ f x‖ + C₂ * ‖z - x‖) * ‖z - x‖ := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hx : x ∈ ball x r := mem_ball_self hr
  have hC0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ x (hball hx))
  have hsm : ∀ w ∈ ball x r, ContDiffAt ℝ ∞ f w := fun w hw =>
    hf.contDiffAt (hU.mem_nhds (hball hw))
  have step1 : ∀ w ∈ ball x r, ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ C₂ * ‖w - x‖ := fun w hw =>
    (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
      (fun v hv => ((hsm v hv).fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
      (fun v hv => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hC₂ v (hball hv))
      hx hw
  set ρ := ‖z - x‖ with hρ
  have hρr : ρ < r := by rw [hρ, ← dist_eq_norm]; exact hz
  have hcb : closedBall x ρ ⊆ ball x r := closedBall_subset_ball hρr
  have step2 : ∀ w ∈ closedBall x ρ, ‖fderiv ℝ f w‖ ≤ ‖fderiv ℝ f x‖ + C₂ * ρ := by
    intro w hw
    have h1 := step1 w (hcb hw)
    have h2 : ‖w - x‖ ≤ ρ := by rw [← dist_eq_norm]; exact hw
    calc ‖fderiv ℝ f w‖ = ‖fderiv ℝ f x + (fderiv ℝ f w - fderiv ℝ f x)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ f w - fderiv ℝ f x‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ f x‖ + C₂ * ρ := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  have hzb : z ∈ closedBall x ρ := by rw [mem_closedBall, dist_eq_norm]
  exact (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((hsm w (hcb hw)).differentiableAt (by simp))) step2
    (mem_closedBall_self (norm_nonneg _)) hzb

/-- A physical derivative, bounded by the chart derivative and the inverse chart. -/
theorem phys_fderiv_le (d : FlatCollar) (hd : d.Valid) {f : E3 → ℂ} {W : Set E3}
    (hWo : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {p : ℝ × ℝ × ℝ} (hpb : p ∈ d.box)
    (hpW : d.χ p ∈ W) :
    ‖fderiv ℝ f (d.χ p)‖ ≤
      ‖fderiv ℝ (f ∘ d.χ) p‖ * ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p)‖ := by
  have hfd : DifferentiableAt ℝ f (d.χ p) :=
    (hf.contDiffAt (hWo.mem_nhds hpW)).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ d.χ p := (hd.chart p hpb).1.differentiableAt (by simp)
  obtain ⟨e, he⟩ := chart_equiv d hd hpb
  have hcomp : fderiv ℝ (f ∘ d.χ) p = (fderiv ℝ f (d.χ p)).comp (fderiv ℝ d.χ p) :=
    fderiv_comp p hfd hχd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw : fderiv ℝ f (d.χ p) w =
      fderiv ℝ (f ∘ d.χ) p (ContinuousLinearMap.inverse (fderiv ℝ d.χ p) w) := by
    rw [hcomp, ← he, ContinuousLinearMap.inverse_equiv]; simp
  rw [hw]
  calc _ ≤ ‖fderiv ℝ (f ∘ d.χ) p‖ * ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p) w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (f ∘ d.χ) p‖ * (‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p)‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-! ### Rule 6 -/

/-- Rule 6 for a valid collar. -/
public theorem displacedEvaluation_of_valid (d : FlatCollar) (hd : d.Valid) :
    d.DisplacedEvaluation := by
  intro S G hS hG hW
  obtain ⟨W, hWo, hslabW, hfW, hfb⟩ := hW
  have hε := hd.width
  have hF0 := F_nonneg_of_valid d hd
  set Δ : (E3 → E3) → ℝ × ℝ × ℝ → E3 := fun g y => g (d.χ y) - d.χ y with hΔ
  -- the compact core, inside `W` with a margin
  set Q : Set (ℝ × ℝ × ℝ) := Icc 0 (d.ε / 2) ×ˢ (Icc 0 d.L ×ˢ Icc 0 (2 * π)) with hQ
  set Kc : Set E3 := d.χ '' Q with hKcdef
  have hQbox : ∀ y ∈ Q, y ∈ d.box := fun y hy =>
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, trivial⟩
  have hKc : IsCompact Kc :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      fun y hy => ((hd.chart y (hQbox y hy)).1.continuousAt).continuousWithinAt
  have hKW : Kc ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hslabW ⟨y, ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, trivial⟩, rfl⟩
  obtain ⟨r, hr, hrW⟩ := hKc.exists_cthickening_subset_open hWo hKW
  have hballW : ∀ x ∈ Kc, ball x r ⊆ W := fun x hx =>
    (ball_subset_thickening hx r).trans ((thickening_subset_cthickening r Kc).trans hrW)
  -- components of the displacement
  obtain ⟨-, -, ηG, hηG, hsmG⟩ := fin_uniform (ι := Fin 3) hε
    (fun i _ η => ∀ g ∈ G, ∀ y ∈ strip η,
      ContDiffAt ℝ ∞ (fun y => ((g (d.χ y) i - d.χ y i : ℝ) : ℂ)) y)
    (fun i C C' η η' _ _ hη _ h g hg y hy => h g hg y (strip_mono' hη hy))
    (fun i => by
      obtain ⟨η, hη, h⟩ := (hG i).1
      exact ⟨1, one_pos, η, hη, fun g hg y hy => h _ ⟨g, hg, rfl⟩ y hy⟩)
  have hcompG : ∀ (j : ℕ) (γ : ℝ), 0 < γ → γ < 1 → ∃ C > 0, ∃ η ∈ Ioc 0 d.ε,
      ∀ τ ∈ Ioc 0 η, ∀ g ∈ G, ∀ y ∈ strip τ, ∀ l ≤ j, ∀ i : Fin 3,
        ‖iteratedFDeriv ℝ l (fun y => ((g (d.χ y) i - d.χ y i : ℝ) : ℂ)) y‖ ≤
          C * d.F τ ^ (1 - γ) := by
    intro j γ hγ0 hγ1
    obtain ⟨C, hC, η, hη, h⟩ := fin_uniform (ι := Fin 3) hε
      (fun i C η => ∀ τ ∈ Ioc 0 η, ∀ g ∈ G, ∀ y ∈ strip τ, ∀ l ≤ j,
        ‖iteratedFDeriv ℝ l (fun y => ((g (d.χ y) i - d.χ y i : ℝ) : ℂ)) y‖ ≤
          C * d.F τ ^ (1 - γ))
      (fun i C C' η η' hCC _ hηη hηε h τ hτ g hg y hy l hl =>
        (h τ ⟨hτ.1, hτ.2.trans hηη⟩ g hg y hy l hl).trans (mul_le_mul_of_nonneg_right hCC
          (Real.rpow_nonneg (hF0 τ ⟨hτ.1, (hτ.2.trans hηη).trans hηε⟩) _)))
      (fun i => by
        obtain ⟨C, hC, η, hη, h⟩ := (hG i).2 j γ hγ0 hγ1 hγ1
        exact ⟨C, hC, η, hη, fun τ hτ g hg y hy l hl => h τ hτ _ ⟨g, hg, rfl⟩ y hy l hl⟩)
    exact ⟨C, hC, η, hη, fun τ hτ g hg y hy l hl i => h i τ hτ g hg y hy l hl⟩
  have hcoord : ∀ g (i : Fin 3), (fun y => ((Δ g y i : ℝ) : ℂ)) =
      fun y => ((g (d.χ y) i - d.χ y i : ℝ) : ℂ) := fun g i => by
    funext z; simp [hΔ]
  set η₁ := min ηG (d.ε / 2) with hη₁
  have hη₁0 : 0 < η₁ := lt_min hηG.1 (by linarith)
  have hΔs : ∀ g ∈ G, ∀ y ∈ strip η₁, ContDiffAt ℝ ∞ (Δ g) y := by
    intro g hg y hy
    refine contDiffAt_euclidean.2 fun i => ?_
    have h1 := (Complex.reCLM.contDiff.contDiffAt).comp y
      (hsmG i g hg y (strip_mono' (min_le_left _ _) hy))
    have e : (Complex.reCLM ∘ fun y => ((g (d.χ y) i - d.χ y i : ℝ) : ℂ)) =
        fun y => Δ g y i := by
      funext z; simp [hΔ]
    rwa [e] at h1
  have hχs : ∀ y ∈ strip η₁, ContDiffAt ℝ ∞ d.χ y := fun y hy =>
    (hd.chart y (d.mem_box_of_strip hd ((min_le_right _ _).trans (by linarith)) hy)).1
  have hcore : ∀ y ∈ strip η₁, d.χ y ∈ Kc := fun y hy =>
    slab_subset_core d hd (min_le_right _ _) ⟨y, hy, rfl⟩
  have hgχ : ∀ g : E3 → E3, (fun y => g (d.χ y)) = fun y => d.χ y + Δ g y := fun g => by
    funext y; simp [hΔ]
  -- the size of the displacement
  have hΔsize : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C > 0, ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, τ ≤ η₁ →
      ∀ g ∈ G, ∀ y ∈ strip τ, ‖Δ g y‖ ≤ 3 * (C * d.F τ ^ (1 - γ)) := by
    intro γ hγ0 hγ1
    obtain ⟨C, hC, η, hη, H⟩ := hcompG 0 γ hγ0 hγ1
    refine ⟨C, hC, η, hη, fun τ hτ hτ₁ g hg y hy => ?_⟩
    have hFτ := hF0 τ ⟨hτ.1, hτ.2.trans hη.2⟩
    have h1 := norm_iteratedFDeriv_e3_le (l := 0) (hΔs g hg y (strip_mono' hτ₁ hy))
      (mul_nonneg hC.le (Real.rpow_nonneg hFτ _)) fun i => by
        rw [hcoord g i]; exact H τ hτ g hg y hy 0 le_rfl i
    rwa [norm_iteratedFDeriv_zero] at h1
  -- the strip on which the displaced points stay in `W`
  obtain ⟨Cs, hCs, ηs, hηs, Hs⟩ := hΔsize (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cf₁, hCf₁, hFf⟩ := departure_flat_of_valid d hd 1
  set c := min 1 ((r / (6 * Cs)) ^ (2 : ℝ)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  set ε' := min (min η₁ ηs) (c / Cf₁) with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hη₁0 hηs.1) (by positivity)
  have hε'η₁ : ε' ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε'ηs : ε' ≤ ηs := (min_le_left _ _).trans (min_le_right _ _)
  have hε'ε : ε' ≤ d.ε := hε'η₁.trans ((min_le_right _ _).trans (by linarith))
  have hFc : ∀ τ ∈ Ioc 0 ε', d.F τ ≤ c := by
    intro τ hτ
    have h1 := hFf τ ⟨hτ.1, hτ.2.trans hε'ε⟩
    rw [pow_one] at h1
    calc d.F τ ≤ Cf₁ * τ := h1
      _ ≤ Cf₁ * (c / Cf₁) := mul_le_mul_of_nonneg_left (hτ.2.trans (min_le_right _ _)) hCf₁.le
      _ = c := by field_simp
  have hnear : ∀ g ∈ G, ∀ y ∈ strip ε', ‖Δ g y‖ < r := by
    intro g hg y hy
    have hF := hF0 ε' ⟨hε'0, hε'ε⟩
    have h1 := Hs ε' ⟨hε'0, hε'ηs⟩ hε'η₁ g hg y hy
    have h2 : d.F ε' ^ (1 - 1 / 2 : ℝ) ≤ r / (6 * Cs) := by
      have hb : d.F ε' ^ (1 - 1 / 2 : ℝ) ≤ ((r / (6 * Cs)) ^ (2 : ℝ)) ^ (1 - 1 / 2 : ℝ) :=
        Real.rpow_le_rpow hF ((hFc ε' ⟨hε'0, le_rfl⟩).trans (min_le_right _ _)) (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num,
        Real.rpow_one] at hb
    calc ‖Δ g y‖ ≤ 3 * (Cs * d.F ε' ^ (1 - 1 / 2 : ℝ)) := h1
      _ ≤ 3 * (Cs * (r / (6 * Cs))) := by gcongr
      _ = r / 2 := by field_simp; ring
      _ < r := by linarith
  have hmemW : ∀ g ∈ G, ∀ y ∈ strip ε', g (d.χ y) ∈ ball (d.χ y) r := by
    intro g hg y hy
    rw [mem_ball, dist_eq_norm]
    exact hnear g hg y hy
  have hy₁ : ∀ y ∈ strip ε', y ∈ strip η₁ := fun y hy => strip_mono' hε'η₁ hy
  have hχW : ∀ y ∈ strip ε', d.χ y ∈ W := fun y hy => hKW (hcore y (hy₁ y hy))
  have hgW : ∀ g ∈ G, ∀ y ∈ strip ε', g (d.χ y) ∈ W := fun g hg y hy =>
    hballW _ (hcore y (hy₁ y hy)) (hmemW g hg y hy)
  have hgχs : ∀ g ∈ G, ∀ y ∈ strip ε', ContDiffAt ℝ ∞ (fun y => g (d.χ y)) y := by
    intro g hg y hy
    rw [hgχ g]
    exact (hχs y (hy₁ y hy)).add (hΔs g hg y (hy₁ y hy))
  -- smoothness
  have hHs : ∀ h ∈ Set.image2 (fun f g y => f (g (d.χ y)) - f (d.χ y)) S G,
      ∀ y ∈ strip ε', ContDiffAt ℝ ∞ h y := by
    rintro _ ⟨f, hf, g, hg, rfl⟩ y hy
    have h1 : ContDiffAt ℝ ∞ (fun y => f (g (d.χ y))) y :=
      ((hfW f hf).contDiffAt (hWo.mem_nhds (hgW g hg y hy))).comp y (hgχs g hg y hy)
    have h2 : ContDiffAt ℝ ∞ (fun y => f (d.χ y)) y :=
      ((hfW f hf).contDiffAt (hWo.mem_nhds (hχW y hy))).comp y (hχs y (hy₁ y hy))
    exact h1.sub h2
  -- uniformly bounded derivatives (Faà di Bruno)
  choose Cf hCf using hfb
  choose Cχ hCχ using fun l : ℕ =>
    chart_bound d hd isOpen_univ (subset_univ _) (contDiffOn_id (s := univ)) l
  have hHb : ∀ j : ℕ, ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η,
      ∀ h ∈ Set.image2 (fun f g y => f (g (d.χ y)) - f (d.χ y)) S G,
      ∀ y ∈ strip τ, ‖iteratedFDeriv ℝ j h y‖ ≤ C := by
    intro j
    set Af := ∑ l ∈ Finset.range (j + 1), |Cf l| with hAf
    set Aχ := ∑ l ∈ Finset.range (j + 1), |Cχ l| with hAχ
    obtain ⟨Cj, hCj, ηj, hηj, Hj⟩ := hcompG j (1 / 2) (by norm_num) (by norm_num)
    set D := 1 + Aχ + 3 * Cj with hD
    have hAχ0 : 0 ≤ Aχ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hD1 : 1 ≤ D := by rw [hD]; linarith
    have hDpow : ∀ l, 1 ≤ l → D ≤ D ^ l := fun l hl => le_self_pow₀ hD1 (by omega)
    have hAf : ∀ l ≤ j, ∀ f ∈ S, ∀ w ∈ W, ‖iteratedFDeriv ℝ l f w‖ ≤ Af := fun l hl f hf w hw =>
      (hCf l f hf w hw).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |Cf l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
    refine ⟨2 * (j ! * Af * D ^ j), min ηj ε', lt_min hηj.1 hε'0, ?_⟩
    rintro τ hτ _ ⟨f, hf, g, hg, rfl⟩ y hy
    have hτj : τ ∈ Ioc 0 ηj := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hτ' : τ ≤ ε' := hτ.2.trans (min_le_right _ _)
    have hy' : y ∈ strip ε' := strip_mono' hτ' hy
    have hy2 : y ∈ strip (d.ε / 2) := strip_mono' (hε'η₁.trans (min_le_right _ _)) hy'
    have hFτ := hF0 τ ⟨hτ.1, hτ'.trans hε'ε⟩
    have hF12 : d.F τ ^ (1 - 1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hFτ ((hFc τ ⟨hτ.1, hτ'⟩).trans (min_le_left _ _)) (by norm_num)
    have hχl : ∀ l ≤ j, ‖iteratedFDeriv ℝ l d.χ y‖ ≤ Aχ := fun l hl =>
      (hCχ l y hy2).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |Cχ l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
    have hΔl : ∀ l ≤ j, ‖iteratedFDeriv ℝ l (Δ g) y‖ ≤ 3 * Cj := fun l hl =>
      norm_iteratedFDeriv_e3_le (hΔs g hg y (hy₁ y hy')) hCj.le fun i => by
        rw [hcoord g i]
        exact (Hj τ hτj g hg y hy l hl i).trans (mul_le_of_le_one_right hCj.le hF12)
    have hgl : ∀ l, 1 ≤ l → l ≤ j → ‖iteratedFDeriv ℝ l (fun y => g (d.χ y)) y‖ ≤ D ^ l := by
      intro l h1 hl
      rw [hgχ g]
      have hadd : iteratedFDeriv ℝ l (fun y => d.χ y + Δ g y) y =
          iteratedFDeriv ℝ l d.χ y + iteratedFDeriv ℝ l (Δ g) y :=
        iteratedFDeriv_add_apply ((hχs y (hy₁ y hy')).of_le (by simp))
          ((hΔs g hg y (hy₁ y hy')).of_le (by simp))
      rw [hadd]
      calc _ ≤ ‖iteratedFDeriv ℝ l d.χ y‖ + ‖iteratedFDeriv ℝ l (Δ g) y‖ := norm_add_le _ _
        _ ≤ Aχ + 3 * Cj := add_le_add (hχl l hl) (hΔl l hl)
        _ ≤ D := by rw [hD]; linarith
        _ ≤ D ^ l := hDpow l h1
    have k1 := norm_iteratedFDeriv_comp_le_at (g := f) (f := fun y => g (d.χ y)) hWo (hfW f hf)
      (hgχs g hg y hy') (hgW g hg y hy') j (C := Af) (D := D)
      (fun l hl => hAf l hl f hf _ (hgW g hg y hy')) hgl
    have k2 := norm_iteratedFDeriv_comp_le_at (g := f) (f := d.χ) hWo (hfW f hf)
      (hχs y (hy₁ y hy')) (hχW y hy') j (C := Af) (D := D)
      (fun l hl => hAf l hl f hf _ (hχW y hy'))
      (fun l h1 hl => (hχl l hl).trans ((by rw [hD]; linarith [hCj] : Aχ ≤ D).trans
        (hDpow l h1)))
    have hsub : iteratedFDeriv ℝ j (fun y => f (g (d.χ y)) - f (d.χ y)) y =
        iteratedFDeriv ℝ j (f ∘ fun y => g (d.χ y)) y - iteratedFDeriv ℝ j (f ∘ d.χ) y :=
      iteratedFDeriv_sub_apply
        ((((hfW f hf).contDiffAt (hWo.mem_nhds (hgW g hg y hy'))).comp y
          (hgχs g hg y hy')).of_le (by simp))
        ((((hfW f hf).contDiffAt (hWo.mem_nhds (hχW y hy'))).comp y
          (hχs y (hy₁ y hy'))).of_le (by simp))
    show ‖iteratedFDeriv ℝ j (fun y => f (g (d.χ y)) - f (d.χ y)) y‖ ≤ _
    rw [hsub]
    calc _ ≤ ‖iteratedFDeriv ℝ j (f ∘ fun y => g (d.χ y)) y‖ +
          ‖iteratedFDeriv ℝ j (f ∘ d.χ) y‖ := norm_sub_le _ _
      _ ≤ j ! * Af * D ^ j + j ! * Af * D ^ j := add_le_add k1 k2
      _ = 2 * (j ! * Af * D ^ j) := by ring
  -- order zero: `|f(χ + Δ) - f(χ)| ≤ (|Df| + C |Δ|) |Δ|`
  obtain ⟨K, hK⟩ := periodic_bound hd.width hd.length
    (fun y hy => chartInv_smooth d hd (d.mem_box_of_abs_lt hy))
    (fun y hy => by
      rw [fderiv_chart_periodic d _ (fun z hz => chart_add_L d hd (d.mem_box_of_abs_lt hz)) hy])
    (fun y hy => by
      rw [fderiv_chart_periodic d _ (fun z hz => chart_add_two_pi d hd (d.mem_box_of_abs_lt hz))
        hy]) 0
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hH0 : ∀ b : ℝ, 0 < b → b < 2 → ∃ C : ℝ, ∃ η > 0, ∀ τ ∈ Ioc 0 η,
      ∀ h ∈ Set.image2 (fun f g y => f (g (d.χ y)) - f (d.χ y)) S G,
      ∀ y ∈ strip τ, ‖h y‖ ≤ C * d.F τ ^ b := by
    intro b hb0 hb2
    obtain ⟨CΔ, hCΔ, ηΔ, hηΔ, HΔ⟩ := hΔsize (1 - b / 2) (by linarith) (by linarith)
    obtain ⟨C1, hC1, η1, hη1, H1⟩ := hS.2 1 (1 - b / 2) (by linarith) (by linarith)
      (by linarith)
    set C₂ := |Cf 2| with hC₂
    refine ⟨(C1 * K' + C₂ * (3 * CΔ)) * (3 * CΔ), min (min ηΔ η1) ε',
      lt_min (lt_min hηΔ.1 hη1.1) hε'0, ?_⟩
    rintro τ hτ _ ⟨f, hf, g, hg, rfl⟩ y hy
    have hτΔ : τ ∈ Ioc 0 ηΔ := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hτ1 : τ ∈ Ioc 0 η1 := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hτ' : τ ≤ ε' := hτ.2.trans (min_le_right _ _)
    have hy' : y ∈ strip ε' := strip_mono' hτ' hy
    have hy2 : y ∈ strip (d.ε / 2) := strip_mono' (hε'η₁.trans (min_le_right _ _)) hy'
    have hFτ := hF0 τ ⟨hτ.1, hτ'.trans hε'ε⟩
    have hFr : 0 ≤ d.F τ ^ (b / 2) := Real.rpow_nonneg hFτ _
    have hexp : (1 : ℝ) - (1 - b / 2) = b / 2 := by ring
    have hΔy : ‖Δ g y‖ ≤ 3 * CΔ * d.F τ ^ (b / 2) := by
      have := HΔ τ hτΔ (hτ'.trans hε'η₁) g hg y hy
      rw [hexp] at this; linarith
    have hpb : y ∈ d.box := d.mem_box_of_strip hd (by linarith) hy2
    have hDf : ‖fderiv ℝ f (d.χ y)‖ ≤ C1 * K' * d.F τ ^ (b / 2) := by
      have h1 := phys_fderiv_le d hd hWo (hfW f hf) hpb (hχW y hy')
      have h2 := H1 τ hτ1 _ ⟨f, hf, rfl⟩ y hy 1 le_rfl
      rw [norm_iteratedFDeriv_one, hexp] at h2
      have h3 : ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ y)‖ ≤ K' := by
        have := hK y hy2
        rw [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      calc _ ≤ ‖fderiv ℝ (f ∘ d.χ) y‖ * ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ y)‖ := h1
        _ ≤ (C1 * d.F τ ^ (b / 2)) * K' := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = C1 * K' * d.F τ ^ (b / 2) := by ring
    have hC2 : ∀ w ∈ W, ‖iteratedFDeriv ℝ 2 f w‖ ≤ C₂ := fun w hw =>
      (hCf 2 f hf w hw).trans (le_abs_self _)
    have hz : g (d.χ y) ∈ ball (d.χ y) r := hmemW g hg y hy'
    have key := second_order_c hWo (hfW f hf) (hballW _ (hcore y (hy₁ y hy'))) hC2 hz
    have hzx : g (d.χ y) - d.χ y = Δ g y := rfl
    rw [hzx] at key
    have hC₂0 : 0 ≤ C₂ := abs_nonneg _
    have hsq : d.F τ ^ (b / 2) * d.F τ ^ (b / 2) = d.F τ ^ b := by
      rw [← Real.rpow_add' hFτ (by linarith), add_halves]
    calc ‖f (g (d.χ y)) - f (d.χ y)‖
        ≤ (‖fderiv ℝ f (d.χ y)‖ + C₂ * ‖Δ g y‖) * ‖Δ g y‖ := key
      _ ≤ (C1 * K' * d.F τ ^ (b / 2) + C₂ * (3 * CΔ * d.F τ ^ (b / 2))) *
          (3 * CΔ * d.F τ ^ (b / 2)) := by gcongr
      _ = (C1 * K' + C₂ * (3 * CΔ)) * (3 * CΔ) *
          (d.F τ ^ (b / 2) * d.F τ ^ (b / 2)) := by ring
      _ = _ := by rw [hsq]
  exact bound_of_family d hd _ hε'0 hε'ε hHs hHb hH0

end QS.FlatCollar
