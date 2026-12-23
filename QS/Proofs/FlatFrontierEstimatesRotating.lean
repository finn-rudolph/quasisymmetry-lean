module

public import QS.Statements.FlatFrontierEstimates
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesMean
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-! The rotating mean of the departure is quadratic. Along the orbit `Φ_u x` of the generator,
`d/du Q_{-u}(Φ_u x - o) = Q_{-u} v(Φ_u x)`, and the orbit closes after `2π`, so
`∫ Q_{-u} v(Φ_u x) du = 0` exactly (the identity of `ZeroJoinMean`, repeated here without its
setting). For `x` in the slab of width `τ` the rotation orbit `T_u x` stays in the slab, where
`|v| ≤ F_τ`; Grönwall with an exit time keeps `|Φ_u x - T_u x| ≤ G F_τ` inside a compact
thickening where `Z` is Lipschitz. A Taylor step of order two, with `|Dv| ≤ C F_τ^{1-γ}` on
the slab (interpolation and the bounded inverse chart), gives
`|v(Φ_u x) - v(T_u x)| ≤ C F_τ^{2-γ}`. -/

namespace QS.FlatCollar

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff NNReal Interval

/-! ### The exact zero mean along the generator (as in `ZeroJoinMean`) -/

theorem cross_zero_left_r (w : E3) : cross 0 w = 0 := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2]

theorem hasDerivAt_rotateVector_neg_r {e : E3} (he : ‖e‖ = 1) {y : ℝ → E3} {y' : E3} {u : ℝ}
    (hy : HasDerivAt y y' u) :
    HasDerivAt (fun w => rotateVector e (-w) (y w)) (rotateVector e (-u) (y' - cross e (y u))) u := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hform : (fun w => rotateVector e (-w) (y w)) = fun w =>
      cos w • y w - sin w • cross e (y w) + ((1 - cos w) * inner ℝ (y w) e) • e := by
    funext w
    simp only [rotateVector, cos_neg, sin_neg, neg_smul, sub_eq_add_neg]
  rw [hform]
  have h1 := (hasDerivAt_cos u).smul hy
  have h2 := (hasDerivAt_sin u).smul (hasDerivAt_cross (hasDerivAt_const u e) hy)
  have h3 := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_cos u)).mul
    (hy.inner ℝ (hasDerivAt_const u e))).smul_const e
  refine ((h1.sub h2).add h3).congr_deriv ?_
  simp only [rotateVector, cos_neg, sin_neg, cross_sub_right', cross_cross_eq, hee,
    inner_sub_left, inner_cross_self_left, real_inner_comm e (y u), sub_zero,
    cross_zero_left_r, inner_zero_right, add_zero, zero_add, Pi.sub_apply]
  module

theorem continuous_rotateBack {e : E3} {y : ℝ → E3} (hy : Continuous y) :
    Continuous fun u => rotateVector e (-u) (y u) := by
  unfold rotateVector
  have h2 : Continuous fun u => cross e (y u) := continuous_cross continuous_const hy
  have h3 : Continuous fun u => inner ℝ (y u) e := hy.inner continuous_const
  exact (((continuous_cos.comp continuous_neg).smul hy).add
    ((continuous_sin.comp continuous_neg).smul h2)).add
    (((continuous_const.sub (continuous_cos.comp continuous_neg)).mul h3).smul continuous_const)

theorem integral_rotateBack_eq_zero {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) {o e : E3} (he : ‖e‖ = 1) {x : E3} (hx : x ∈ V) :
    ∫ u in (0 : ℝ)..2 * π, rotateVector e (-u) ((K - rotationField o e) (Φ u x)) = 0 := by
  have hmem : ∀ u, Φ u x ∈ V := fun u => act.image_eq u ▸ Set.mem_image_of_mem (Φ u) hx
  have hderiv : ∀ u, HasDerivAt (fun w => rotateVector e (-w) (Φ w x - o))
      (rotateVector e (-u) ((K - rotationField o e) (Φ u x))) u := by
    intro u
    have := hasDerivAt_rotateVector_neg_r he ((act.velocity x hx u).sub_const o)
    convert this using 2
    simp only [Pi.sub_apply, rotationField]
  have hflow : Continuous fun u => Φ u x :=
    continuous_iff_continuousAt.2 fun u => (act.velocity x hx u).continuousAt
  have hcont : Continuous fun u => rotateVector e (-u) ((K - rotationField o e) (Φ u x)) := by
    have hK : Continuous fun u => K (Φ u x) :=
      act.generator_smooth.continuousOn.comp_continuous hflow hmem
    have hR : Continuous fun u => rotationField o e (Φ u x) := by
      unfold rotationField
      exact continuous_cross continuous_const (hflow.sub continuous_const)
    exact continuous_rotateBack (hK.sub hR)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  have hper : Φ (2 * π) x = x := (act.free x hx (2 * π)).2 ⟨1, by simp⟩
  simp only [hper, act.zero x hx, neg_zero, rotateVector_zero]
  simp [rotateVector, cos_neg, sin_neg]

/-! ### Grönwall with an exit time -/

theorem gronwallBound_zero_eq_mul_r (L ε x : ℝ) :
    gronwallBound 0 L ε x = ε * gronwallBound 0 L 1 x := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hL]; ring

theorem gronwallBound_one_mono_r {L : ℝ} (hL : 0 ≤ L) {u w : ℝ} (huw : u ≤ w) :
    gronwallBound 0 L 1 u ≤ gronwallBound 0 L 1 w := by
  rcases hL.eq_or_lt with rfl | hpos
  · simp only [gronwallBound_K0]; linarith
  · simp only [gronwallBound_of_K_ne_0 hpos.ne', zero_mul, zero_add]
    have : exp (L * u) ≤ exp (L * w) := exp_le_exp.2 (mul_le_mul_of_nonneg_left huw hL)
    have : 0 ≤ 1 / L := by positivity
    nlinarith

/-- An approximate trajectory `f` in `D` and an exact one `g` from the same point stay within
`εf G` over one turn, if this is less than the width `δ` of a thickening of `D` on which the
field is Lipschitz: before the first time of distance `δ`, Grönwall applies. -/
theorem orbit_comparison {D : Set E3} {δ : ℝ} {Z : E3 → E3} {Lz : ℝ≥0}
    (hL : LipschitzOnWith Lz Z (cthickening δ D)) {f g f' : ℝ → E3} {εf : ℝ} (hεf : 0 ≤ εf)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hfD : ∀ t, f t ∈ D) (hfb : ∀ t, ‖f' t - Z (f t)‖ ≤ εf)
    (hg : ∀ t, HasDerivAt g (Z (g t)) t) (h0 : f 0 = g 0)
    (hsmall : εf * gronwallBound 0 Lz 1 (2 * π) < δ) :
    ∀ u ∈ Icc 0 (2 * π), dist (f u) (g u) ≤ εf * gronwallBound 0 Lz 1 (2 * π) := by
  set G := gronwallBound 0 (Lz : ℝ) 1 (2 * π) with hG
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have key : ∀ b ∈ Icc 0 (2 * π), (∀ t ∈ Ico 0 b, g t ∈ cthickening δ D) →
      ∀ t ∈ Icc 0 b, dist (f t) (g t) ≤ εf * G := by
    intro b hb hgs t ht
    have h := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => Z)
      (s := fun _ => cthickening δ D) (K := Lz) (a := 0) (b := b)
      (f := f) (f' := f') (g := g) (g' := fun t => Z (g t)) (εf := εf) (εg := 0) (δ := 0)
      (fun _ _ => hL) hfc.continuousOn (fun t _ => (hf t).hasDerivWithinAt)
      (fun t _ => by rw [dist_eq_norm]; exact hfb t)
      (fun t _ => self_subset_cthickening D (hfD t))
      hgc.continuousOn (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => by simp)
      hgs (by rw [h0, dist_self]) t ht
    rw [add_zero, sub_zero, gronwallBound_zero_eq_mul_r] at h
    exact h.trans (mul_le_mul_of_nonneg_left (gronwallBound_one_mono_r Lz.2 (ht.2.trans hb.2)) hεf)
  have hclose : ∀ u ∈ Icc 0 (2 * π), dist (f u) (g u) < δ := by
    by_contra hne
    push Not at hne
    obtain ⟨u, hu, hδu⟩ := hne
    set E := Icc 0 (2 * π) ∩ {u | δ ≤ dist (f u) (g u)} with hE
    have hEc : IsCompact E :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (hfc.dist hgc))
    obtain ⟨u₀, hu₀, hmin⟩ := hEc.exists_isLeast ⟨u, hu, hδu⟩
    have hgs : ∀ t ∈ Ico 0 u₀, g t ∈ cthickening δ D := by
      intro t ht
      have htI : t ∈ Icc 0 (2 * π) := ⟨ht.1, ht.2.le.trans hu₀.1.2⟩
      have hlt : dist (f t) (g t) < δ := by
        by_contra h'
        exact (hmin ⟨htI, not_lt.1 h'⟩).not_gt ht.2
      exact mem_cthickening_of_dist_le (g t) (f t) δ D (hfD t) (by rw [dist_comm]; exact hlt.le)
    have := key u₀ hu₀.1 hgs u₀ ⟨hu₀.1.1, le_rfl⟩
    have h' : δ ≤ dist (f u₀) (g u₀) := hu₀.2
    linarith
  refine key (2 * π) ⟨two_pi_pos.le, le_rfl⟩ (fun t ht => ?_)
  exact mem_cthickening_of_dist_le (g t) (f t) δ D (hfD t)
    (by rw [dist_comm]; exact (hclose t ⟨ht.1, ht.2.le⟩).le)

/-! ### A Taylor step of order two -/

theorem second_order {v : E3 → E3} {U : Set E3} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {y z : E3} {δ : ℝ} {L₂ : ℝ≥0} (hball : ball y δ ⊆ U)
    (hL₂ : LipschitzOnWith L₂ (fderiv ℝ v) (ball y δ)) (hz : z ∈ ball y δ) :
    ‖v z - v y‖ ≤ (‖fderiv ℝ v y‖ + L₂ * ‖z - y‖) * ‖z - y‖ := by
  have hδ : 0 < δ := pos_of_mem_ball hz
  have hy : y ∈ ball y δ := mem_ball_self hδ
  have hC0 : (0 : ℝ) ≤ L₂ := L₂.2
  have hsm : ∀ w ∈ ball y δ, ContDiffAt ℝ ∞ v w := fun w hw =>
    hv.contDiffAt (hU.mem_nhds (hball hw))
  have step1 : ∀ w ∈ ball y δ, ‖fderiv ℝ v w - fderiv ℝ v y‖ ≤ L₂ * ‖w - y‖ := fun w hw =>
    hL₂.norm_sub_le hw hy
  set ρ := ‖z - y‖ with hρ
  have hρδ : ρ < δ := by rw [hρ, ← dist_eq_norm]; exact hz
  have hcb : closedBall y ρ ⊆ ball y δ := closedBall_subset_ball hρδ
  have step2 : ∀ w ∈ closedBall y ρ, ‖fderiv ℝ v w‖ ≤ ‖fderiv ℝ v y‖ + L₂ * ρ := by
    intro w hw
    have h1 := step1 w (hcb hw)
    have h2 : ‖w - y‖ ≤ ρ := by rw [← dist_eq_norm]; exact hw
    calc ‖fderiv ℝ v w‖ = ‖fderiv ℝ v y + (fderiv ℝ v w - fderiv ℝ v y)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ v y‖ + ‖fderiv ℝ v w - fderiv ℝ v y‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ v y‖ + L₂ * ρ := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  have hzb : z ∈ closedBall y ρ := by rw [mem_closedBall, dist_eq_norm]
  exact (convex_closedBall y ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((hsm w (hcb hw)).differentiableAt (by simp))) step2
    (mem_closedBall_self (norm_nonneg _)) hzb

/-! ### The physical first derivative on the slab -/

theorem uniform_fin {ι : Type*} [Fintype ι] [Nonempty ι] {ε : ℝ} (P : ι → ℝ → ℝ → Prop)
    (hmono : ∀ a C C' η η', C ≤ C' → η' ≤ η → η ≤ ε → P a C η → P a C' η')
    (h : ∀ a, ∃ C > 0, ∃ η ∈ Ioc 0 ε, P a C η) : ∃ C > 0, ∃ η ∈ Ioc 0 ε, ∀ a, P a C η := by
  choose C hC η hη hP using h
  refine ⟨∑ a, C a, Finset.sum_pos (fun a _ => hC a) Finset.univ_nonempty,
    Finset.univ.inf' Finset.univ_nonempty η, ⟨(Finset.lt_inf'_iff _).2 fun a _ => (hη a).1,
      (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary ι))).trans (hη _).2⟩, fun a => ?_⟩
  exact hmono a _ _ _ _ (Finset.single_le_sum (fun b _ => (hC b).le) (Finset.mem_univ a))
    (Finset.inf'_le _ (Finset.mem_univ a)) (hη a).2 (hP a)

theorem norm_le_three_mul_r {w : E3} {M : ℝ} (h : ∀ i, |w i| ≤ M) : ‖w‖ ≤ 3 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have h2 : ‖w‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [norm_sq_eq_coords]
    have h0 := sq_le_sq' (abs_le.1 (h 0)).1 (abs_le.1 (h 0)).2
    have h1 := sq_le_sq' (abs_le.1 (h 1)).1 (abs_le.1 (h 1)).2
    have h2 := sq_le_sq' (abs_le.1 (h 2)).1 (abs_le.1 (h 2)).2
    nlinarith
  nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 3 * M), sq_nonneg (‖w‖ + 3 * M)]

/-- The departure bound with one derivative: `|D(v ∘ χ)| ≤ C F_τ^{1-γ}` on the strip. -/
theorem chart_deriv_bound (d : FlatCollar) (hd : d.Valid) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, ∀ p ∈ strip τ,
      ‖fderiv ℝ (fun z => d.departure (d.χ z)) p‖ ≤ C * d.F τ ^ (1 - γ) := by
  have hb := departure_bound_of_valid d hd
  have hF0 := F_nonneg_of_valid d hd
  obtain ⟨C, hC, η, hη, H⟩ := uniform_fin (ι := Fin 3) (ε := d.ε)
    (fun i C η => ∀ τ ∈ Ioc 0 η, ∀ p ∈ strip τ,
      ‖iteratedFDeriv ℝ 1 (fun y => ((d.departure (d.χ y) i : ℝ) : ℂ)) p‖ ≤ C * d.F τ ^ (1 - γ))
    (fun i C C' η η' hCC hηη hηε h τ hτ p hp => (h τ ⟨hτ.1, hτ.2.trans hηη⟩ p hp).trans
      (mul_le_mul_of_nonneg_right hCC
        (Real.rpow_nonneg (hF0 τ ⟨hτ.1, (hτ.2.trans hηη).trans hηε⟩) _)))
    (fun i => by
      obtain ⟨C, hC, η, hη, H⟩ := (hb i).2 1 γ hγ0 hγ1 (by linarith)
      exact ⟨C, hC, η, hη, fun τ hτ p hp => H τ hτ _ rfl p hp 1 le_rfl⟩)
  refine ⟨3 * C, by positivity, η, hη, fun τ hτ p hp => ?_⟩
  have hpb : p ∈ d.box := d.mem_box_of_strip hd (hτ.2.trans hη.2) hp
  have hvd : DifferentiableAt ℝ (fun z => d.departure (d.χ z)) p :=
    (contDiffAt_comp_chart d hd hd.frontier.band.label.isOpen hd.sub (departure_smooth d hd)
      hpb).differentiableAt (by simp)
  set A := fderiv ℝ (fun z => d.departure (d.χ z)) p with hA
  have hF := Real.rpow_nonneg (hF0 τ ⟨hτ.1, hτ.2.trans hη.2⟩) (1 - γ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hcoord : ∀ i : Fin 3, |A w i| ≤ C * d.F τ ^ (1 - γ) * ‖w‖ := by
    intro i
    set Li : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) with hLi
    have hfun : (fun y => ((d.departure (d.χ y) i : ℝ) : ℂ)) =
        Li ∘ fun z => d.departure (d.χ z) := by
      funext z; simp [Li]
    have h1 := H i τ hτ p hp
    rw [norm_iteratedFDeriv_one, hfun, (Li.hasFDerivAt.comp p hvd.hasFDerivAt).fderiv] at h1
    have h2 := (Li.comp A).le_opNorm w
    have h3 : ‖(Li.comp A) w‖ = |A w i| := by simp [Li]
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  calc ‖A w‖ ≤ 3 * (C * d.F τ ^ (1 - γ) * ‖w‖) := norm_le_three_mul_r hcoord
    _ = 3 * C * d.F τ ^ (1 - γ) * ‖w‖ := by ring

/-- The physical derivative of the departure on the slab: `|Dv| ≤ C F_τ^{1-γ}`. -/
theorem phys_deriv_bound (d : FlatCollar) (hd : d.Valid) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, ∀ x ∈ d.slab τ,
      ‖fderiv ℝ d.departure x‖ ≤ C * d.F τ ^ (1 - γ) := by
  have hε := hd.width
  obtain ⟨C, hC, η, hη, H⟩ := chart_deriv_bound d hd hγ0 hγ1
  obtain ⟨K, hK⟩ := periodic_bound hd.width hd.length
    (fun y hy => chartInv_smooth d hd (d.mem_box_of_abs_lt hy))
    (fun y hy => by
      rw [fderiv_chart_periodic d _ (fun z hz => chart_add_L d hd (d.mem_box_of_abs_lt hz)) hy])
    (fun y hy => by
      rw [fderiv_chart_periodic d _ (fun z hz => chart_add_two_pi d hd (d.mem_box_of_abs_lt hz))
        hy]) 0
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C * K', by positivity, min η (d.ε / 2),
    ⟨lt_min hη.1 (by linarith), (min_le_left _ _).trans hη.2⟩, fun τ hτ x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  have hτη : τ ∈ Ioc 0 η := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hp2 : p ∈ strip (d.ε / 2) := strip_mono' (hτ.2.trans (min_le_right _ _)) hp
  have hpb : p ∈ d.box := d.mem_box_of_strip hd (by linarith) hp2
  have hinv : ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p)‖ ≤ K' := by
    have := hK p hp2
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hF := Real.rpow_nonneg (F_nonneg_of_valid d hd τ ⟨hτ.1, hτη.2.trans hη.2⟩) (1 - γ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [fderiv_eq_chart d hd (departure_smooth d hd) hpb w]
  calc _ ≤ ‖fderiv ℝ (fun z => d.departure (d.χ z)) p‖ *
        ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ p) w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * d.F τ ^ (1 - γ)) * (K' * ‖w‖) :=
        mul_le_mul (H τ hτη p hp) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = C * K' * d.F τ ^ (1 - γ) * ‖w‖ := by ring

/-! ### The slabs lie in a compact core -/

public theorem slab_subset_core (d : FlatCollar) (hd : d.Valid) {τ : ℝ} (hτ : τ ≤ d.ε / 2) :
    d.slab τ ⊆ d.χ '' (Icc 0 (d.ε / 2) ×ˢ (Icc 0 d.L ×ˢ Icc 0 (2 * π))) := by
  rintro _ ⟨⟨r, m, θ⟩, ⟨hr, -⟩, rfl⟩
  have hr : r ∈ Icc 0 τ := hr
  have hrb : r ∈ Icc (-d.ε) d.ε := ⟨by linarith [hr.1, hd.width], by linarith [hr.2, hd.width]⟩
  have perm : Function.Periodic (fun m' => d.χ (r, m', θ)) d.L := fun m' => by
    have := chart_add_L d hd (y := (r, m', θ)) ⟨hrb, trivial⟩
    simpa using this
  obtain ⟨m', hm', em⟩ := perm.exists_mem_Ico₀ hd.length m
  have perθ : Function.Periodic (fun θ' => d.χ (r, m', θ')) (2 * π) := fun θ' => by
    have := chart_add_two_pi d hd (y := (r, m', θ')) ⟨hrb, trivial⟩
    simpa using this
  obtain ⟨θ', hθ', eθ⟩ := perθ.exists_mem_Ico₀ two_pi_pos θ
  have em' : d.χ (r, m, θ) = d.χ (r, m', θ) := em
  have eθ' : d.χ (r, m', θ) = d.χ (r, m', θ') := eθ
  refine ⟨(r, m', θ'), ⟨⟨hr.1, hr.2.trans hτ⟩, ⟨hm'.1, hm'.2.le⟩, ⟨hθ'.1, hθ'.2.le⟩⟩, ?_⟩
  rw [em', eθ']

/-! ### Rotating mean -/

/-- The rotating mean of the departure is quadratic in the maximal departure. -/
public theorem rotatingMean_bound_of_valid (d : FlatCollar) (hd : d.Valid) :
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε,
      ∀ τ ∈ Ioc 0 η, ∀ x ∈ d.slab τ, ‖d.rotatingMean x‖ ≤ C * d.F τ ^ (2 - γ) := by
  intro γ hγ
  have hε := hd.width
  have hV : IsOpen d.V := hd.frontier.band.label.isOpen
  have act := hd.frontier.translation.action
  have he := hd.frontier.unit
  have hv : ContDiffOn ℝ ∞ d.departure d.V := departure_smooth d hd
  -- the compact core and its thickening
  set Q : Set (ℝ × ℝ × ℝ) := Icc 0 (d.ε / 2) ×ˢ (Icc 0 d.L ×ˢ Icc 0 (2 * π)) with hQ
  set Kc : Set E3 := d.χ '' Q with hKcdef
  have hQbox : ∀ y ∈ Q, y ∈ d.box := fun y hy =>
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, trivial⟩
  have hKc : IsCompact Kc := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
    fun y hy => ((hd.chart y (hQbox y hy)).1.continuousAt).continuousWithinAt
  have hKW : Kc ⊆ d.W := by
    rintro _ ⟨y, hy, rfl⟩; exact (hd.chart y (hQbox y hy)).2.2.1
  obtain ⟨δ, hδ, hδW⟩ := hKc.exists_cthickening_subset_open hd.op hKW
  have hCc : IsCompact (cthickening δ Kc) := hKc.cthickening
  have hCV : cthickening δ Kc ⊆ d.V := hδW.trans hd.sub
  -- `Z` is Lipschitz there, and `D²v` is bounded there
  obtain ⟨Lz, hLz⟩ : ∃ L, LipschitzOnWith L d.Z (cthickening δ Kc) := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hCc fun x hx => ?_
    have hK1 : ContDiffAt ℝ 1 d.Z x :=
      (act.generator_smooth.contDiffAt (hV.mem_nhds (hCV hx))).of_le (by simp)
    obtain ⟨L', t, ht, hlip⟩ := hK1.exists_lipschitzOnWith
    exact ⟨L', t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, LipschitzOnWith L (fderiv ℝ d.departure) (cthickening δ Kc) := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hCc fun x hx => ?_
    have hK1 : ContDiffAt ℝ 1 (fderiv ℝ d.departure) x :=
      (hv.contDiffAt (hV.mem_nhds (hCV hx))).fderiv_right (m := 1) (by simp)
    obtain ⟨L', t, ht, hlip⟩ := hK1.exists_lipschitzOnWith
    exact ⟨L', t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  -- the first derivative on the slab
  obtain ⟨C₁, hC₁, η₁, hη₁, H₁⟩ := phys_deriv_bound d hd hγ.1 hγ.2
  -- the Grönwall factor
  set G := gronwallBound 0 (Lz : ℝ) 1 (2 * π) with hG
  have hG0 : 0 ≤ G := by
    have := gronwallBound_one_mono_r (L := (Lz : ℝ)) Lz.2 two_pi_pos.le
    rwa [gronwallBound_x0] at this
  -- smallness of `F`
  set c := min 1 (δ / (2 * (G + 1))) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  obtain ⟨Cf, hCf, hFf⟩ := departure_flat_of_valid d hd 1
  set η := min (min η₁ (d.ε / 2)) (c / Cf) with hη
  have hη0 : 0 < η := lt_min (lt_min hη₁.1 (by linarith)) (by positivity)
  have hηε : η ≤ d.ε := (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  set C₂' : ℝ := (L₂ : ℝ) with hC₂'
  refine ⟨C₁ * G + C₂' * G ^ 2 + 1, by positivity, η, ⟨hη0, hηε⟩, fun τ hτ x hx => ?_⟩
  have hτε : τ ∈ Ioc 0 d.ε := ⟨hτ.1, hτ.2.trans hηε⟩
  have hτ2 : τ ≤ d.ε / 2 := hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτη₁ : τ ∈ Ioc 0 η₁ := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hF0 : 0 ≤ d.F τ := F_nonneg_of_valid d hd τ hτε
  have hFc : d.F τ ≤ c := by
    have h1 := hFf τ hτε
    rw [pow_one] at h1
    have h2 : τ ≤ c / Cf := hτ.2.trans (min_le_right _ _)
    calc d.F τ ≤ Cf * τ := h1
      _ ≤ Cf * (c / Cf) := mul_le_mul_of_nonneg_left h2 hCf.le
      _ = c := by field_simp
  have hF1 : d.F τ ≤ 1 := hFc.trans (min_le_left _ _)
  have hsmall : d.F τ * G < δ := by
    have h1 : d.F τ * G ≤ δ / (2 * (G + 1)) * G :=
      mul_le_mul_of_nonneg_right (hFc.trans (min_le_right _ _)) hG0
    have h2 : δ / (2 * (G + 1)) * G < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- the rotation orbit stays in the slab
  have hT : ∀ u, rotatePoint d.o d.e u x ∈ d.slab τ := by
    obtain ⟨p, hp, rfl⟩ := hx
    intro u
    rw [chart_rotate d hd ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ u]
    exact ⟨p + (0, 0, u), ⟨by simpa using hp.1, trivial⟩, rfl⟩
  have hTK : ∀ u, rotatePoint d.o d.e u x ∈ Kc := fun u => slab_subset_core d hd hτ2 (hT u)
  have hTV : ∀ u, rotatePoint d.o d.e u x ∈ d.V := fun u => hd.sub (hKW (hTK u))
  have hxV : x ∈ d.V := by simpa [rotatePoint_zero] using hTV 0
  have hvT : ∀ u, ‖d.departure (rotatePoint d.o d.e u x)‖ ≤ d.F τ := fun u =>
    (hd.maximum τ hτε).2 ⟨_, hT u, rfl⟩
  -- the orbit comparison
  have hcomp := orbit_comparison (D := Kc) hLz (f := fun u => rotatePoint d.o d.e u x)
    (g := fun u => d.Φ u x) (f' := fun u => rotationField d.o d.e (rotatePoint d.o d.e u x))
    hF0 (fun t => hasDerivAt_rotatePoint he x t) hTK
    (fun t => by rw [← norm_neg, neg_sub]; exact hvT t) (fun t => act.velocity x hxV t)
    (by simp [rotatePoint_zero, act.zero x hxV]) hsmall
  -- the pointwise difference
  have hdiff : ∀ u ∈ Icc 0 (2 * π),
      ‖d.departure (rotatePoint d.o d.e u x) - d.departure (d.Φ u x)‖ ≤
        (C₁ * G + C₂' * G ^ 2) * d.F τ ^ (2 - γ) := by
    intro u hu
    set y := rotatePoint d.o d.e u x with hy
    set z := d.Φ u x with hz
    have hρ : ‖z - y‖ ≤ d.F τ * G := by rw [← dist_eq_norm, dist_comm]; exact hcomp u hu
    have hballC : ball y δ ⊆ cthickening δ Kc :=
      (ball_subset_thickening (hTK u) δ).trans (thickening_subset_cthickening δ Kc)
    have hzb : z ∈ ball y δ := by rw [mem_ball, dist_eq_norm]; linarith
    have h2 := second_order hV hv (hballC.trans hCV) (hL₂.mono hballC) hzb
    have hDv : ‖fderiv ℝ d.departure y‖ ≤ C₁ * d.F τ ^ (1 - γ) := H₁ τ hτη₁ y (hT u)
    have hC₂'0 : 0 ≤ C₂' := L₂.2
    have hFr : 0 ≤ d.F τ ^ (1 - γ) := Real.rpow_nonneg hF0 _
    have hpow : d.F τ ^ (2 - γ) = d.F τ ^ (1 - γ) * d.F τ := by
      rw [show (2 : ℝ) - γ = (1 - γ) + 1 by ring, Real.rpow_add' hF0 (by linarith [hγ.2]),
        Real.rpow_one]
    have hsq : d.F τ * d.F τ ≤ d.F τ ^ (2 - γ) := by
      have := Real.rpow_le_rpow_of_exponent_ge_of_imp hF0 hF1 (by linarith [hγ.1] :
        (2 : ℝ) - γ ≤ 2) (fun _ h => absurd h two_ne_zero)
      rwa [Real.rpow_two, sq] at this
    rw [norm_sub_rev]
    calc ‖d.departure z - d.departure y‖
        ≤ (‖fderiv ℝ d.departure y‖ + C₂' * ‖z - y‖) * ‖z - y‖ := h2
      _ ≤ (C₁ * d.F τ ^ (1 - γ) + C₂' * (d.F τ * G)) * (d.F τ * G) := by
          gcongr
      _ = C₁ * G * (d.F τ ^ (1 - γ) * d.F τ) + C₂' * G ^ 2 * (d.F τ * d.F τ) := by ring
      _ ≤ C₁ * G * d.F τ ^ (2 - γ) + C₂' * G ^ 2 * d.F τ ^ (2 - γ) := by
          rw [← hpow]; gcongr
      _ = (C₁ * G + C₂' * G ^ 2) * d.F τ ^ (2 - γ) := by ring
  -- the integral
  have hTc : Continuous fun u => rotatePoint d.o d.e u x :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotatePoint he x t).continuousAt
  have hΦc : Continuous fun u => d.Φ u x :=
    continuous_iff_continuousAt.2 fun t => (act.velocity x hxV t).continuousAt
  have hΦV : ∀ u, d.Φ u x ∈ d.V := fun u => act.image_eq u ▸ Set.mem_image_of_mem (d.Φ u) hxV
  have hc1 : Continuous fun u => rotateVector d.e (-u) (d.departure (rotatePoint d.o d.e u x)) :=
    continuous_rotateBack (hv.continuousOn.comp_continuous hTc hTV)
  have hc2 : Continuous fun u => rotateVector d.e (-u) (d.departure (d.Φ u x)) :=
    continuous_rotateBack (hv.continuousOn.comp_continuous hΦc hΦV)
  have hzero : ∫ u in (0 : ℝ)..2 * π, rotateVector d.e (-u) (d.departure (d.Φ u x)) = 0 :=
    integral_rotateBack_eq_zero act he hxV
  have hsplit : ∫ u in (0 : ℝ)..2 * π,
      rotateVector d.e (-u) (d.departure (rotatePoint d.o d.e u x)) =
      ∫ u in (0 : ℝ)..2 * π, (rotateVector d.e (-u) (d.departure (rotatePoint d.o d.e u x)) -
        rotateVector d.e (-u) (d.departure (d.Φ u x))) := by
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hzero, sub_zero]
  set M := (C₁ * G + C₂' * G ^ 2) * d.F τ ^ (2 - γ) with hM
  have hbound : ∀ u ∈ Ι (0 : ℝ) (2 * π),
      ‖rotateVector d.e (-u) (d.departure (rotatePoint d.o d.e u x)) -
        rotateVector d.e (-u) (d.departure (d.Φ u x))‖ ≤ M := by
    intro u hu
    rw [uIoc_of_le two_pi_pos.le] at hu
    rw [← rotateCLM_apply, ← rotateCLM_apply, ← map_sub, rotateCLM_apply, norm_rotateVector he]
    exact hdiff u ⟨hu.1.le, hu.2⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hFγ : 0 ≤ d.F τ ^ (2 - γ) := Real.rpow_nonneg hF0 _
  unfold rotatingMean
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 two_pi_pos)]
  calc (2 * π)⁻¹ * ‖∫ u in (0 : ℝ)..2 * π, (rotateVector d.e (-u) (d.departure
        (rotatePoint d.o d.e u x)) - rotateVector d.e (-u) (d.departure (d.Φ u x)))‖
      ≤ (2 * π)⁻¹ * (M * |2 * π - 0|) := by gcongr
    _ = M := by
        rw [sub_zero, abs_of_pos two_pi_pos]; field_simp
    _ ≤ (C₁ * G + C₂' * G ^ 2 + 1) * d.F τ ^ (2 - γ) := by
        show (C₁ * G + C₂' * G ^ 2) * d.F τ ^ (2 - γ) ≤ _
        exact mul_le_mul_of_nonneg_right (by linarith) hFγ

end QS.FlatCollar
