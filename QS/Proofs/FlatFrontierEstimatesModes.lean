module

public import QS.Statements.FlatFrontierEstimates
import QS.Lib.ParametricIntegral
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesMean
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Compactness.Compact

/-! Azimuthal Fourier coefficients (closure rule 4). No condition on `F` is needed. In the
rescaled azimuth `φ = 2πτ` a coefficient is a parametric integral over `[0, 1]`, so every
derivative in `(r, m)` passes under the integral sign; `a` integrations by parts in the
periodic azimuth give the weight `|n|^a` and replace `f` by its `a`-th azimuthal derivative,
which is in the same class by closure under differentiation. On the edge `r = 0` the integrand
is smooth only on a neighbourhood of each point: smoothness there is by finite orders and the
tube lemma, the bounds by continuity from `r > 0`. -/

namespace QS.FlatCollar

open Set Filter Topology MeasureTheory Real
open scoped ContDiff Interval Nat

/-! ### Parametric integrals of finite order on a tube -/

section Param

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]

theorem hasFDerivAt_paramIntegral_on {U : Set H} {v : Set ℝ} (hU : IsOpen U) (hv : IsOpen v)
    (hv1 : Icc (0 : ℝ) 1 ⊆ v) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : H × ℝ → F} (hk : ContDiffOn ℝ 1 k (U ×ˢ v)) {p₀ : H} (hp₀ : p₀ ∈ U) :
    HasFDerivAt (fun p => ∫ τ in (0 : ℝ)..1, k (p, τ))
      (∫ τ in (0 : ℝ)..1, paramDeriv k (p₀, τ)) p₀ := by
  have hUU : IsOpen (U ×ˢ v) := hU.prod hv
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  have hsub : Metric.closedBall p₀ (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hI : Ι (0 : ℝ) 1 ⊆ v := fun τ hτ => hv1 (by
    rw [uIoc_of_le zero_le_one] at hτ; exact Ioc_subset_Icc_self hτ)
  have hI' : uIcc (0 : ℝ) 1 ⊆ v := by rw [uIcc_of_le zero_le_one]; exact hv1
  have hcont : ∀ p ∈ U, ContinuousOn (fun τ : ℝ => k (p, τ)) v := fun p hp =>
    hk.continuousOn.comp (by fun_prop) fun τ hτ => ⟨hp, hτ⟩
  have hk' : ContinuousOn (paramDeriv k) (U ×ˢ v) :=
    (hk.continuousOn_fderiv_of_isOpen hUU le_rfl).clm_comp continuousOn_const
  have hcont' : ∀ p ∈ U, ContinuousOn (fun τ : ℝ => paramDeriv k (p, τ)) v := fun p hp =>
    hk'.comp (by fun_prop) fun τ hτ => ⟨hp, hτ⟩
  have hK : IsCompact (Metric.closedBall p₀ (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hk'.mono (prod_mono hsub hv1))
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball p₀ (δ / 2)) (bound := fun _ => C) (Metric.ball_mem_nhds _ (by linarith))
  · filter_upwards [hU.mem_nhds hp₀] with p hp
    exact ((hcont p hp).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact ((hcont p₀ hp₀).mono hI').intervalIntegrable
  · exact ((hcont' p₀ hp₀).mono hI).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun τ hτ p hp => hC _ ⟨Metric.ball_subset_closedBall hp, ?_⟩
    rw [uIoc_of_le zero_le_one] at hτ
    exact Ioc_subset_Icc_self hτ
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun τ hτ p hp => ?_
    have hpU : (p, τ) ∈ U ×ˢ v :=
      ⟨hball (Metric.ball_subset_ball (by linarith) hp), hI hτ⟩
    have hd : DifferentiableAt ℝ k (p, τ) :=
      (hk.contDiffAt (hUU.mem_nhds hpU)).differentiableAt (by simp)
    have hin : HasFDerivAt (fun q : H => (q, τ)) ((ContinuousLinearMap.id ℝ H).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const τ p)
    exact hd.hasFDerivAt.comp p hin

theorem contDiffOn_paramIntegral_on {U : Set H} {v : Set ℝ} (hU : IsOpen U) (hv : IsOpen v)
    (hv1 : Icc (0 : ℝ) 1 ⊆ v) :
    ∀ (N : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {k : H × ℝ → F}, ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) k (U ×ˢ v) →
      ContDiffOn ℝ (N : WithTop ℕ∞) (fun p => ∫ τ in (0 : ℝ)..1, k (p, τ)) U := by
  intro N
  induction N with
  | zero =>
    intro F _ _ _ k hk
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hasFDerivAt_paramIntegral_on hU hv hv1 (by simpa using hk)
      hp).continuousAt.continuousWithinAt
  | succ N ih =>
    intro F _ _ _ k hk
    have hk1 : ContDiffOn ℝ 1 k (U ×ˢ v) :=
      hk.of_le (by exact_mod_cast (by omega : 1 ≤ N + 1 + 1))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp =>
      (hasFDerivAt_paramIntegral_on hU hv hv1 hk1 hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hd : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (paramDeriv k) (U ×ˢ v) :=
      (hk.fderiv_of_isOpen (hU.prod hv) (by exact_mod_cast le_rfl)).clm_comp contDiffOn_const
    refine (ih hd).congr fun p hp => ?_
    exact (hasFDerivAt_paramIntegral_on hU hv hv1 hk1 hp).fderiv

end Param

/-! ### Coefficients as integrals over `[0, 1]` -/

/-- The Fourier weight in the rescaled azimuth. -/
noncomputable def wt (n : ℤ) (τ : ℝ) : ℂ :=
  fourier (-n) ((2 * π * τ : ℝ) : AddCircle (2 * π - 0))

theorem norm_wt (n : ℤ) (τ : ℝ) : ‖wt n τ‖ = 1 := Circle.norm_coe _

theorem contDiff_wt (n : ℤ) : ContDiff ℝ ∞ (wt n) := by
  have h : wt n = fun τ : ℝ => Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) *
      ((2 * π * τ : ℝ) : ℂ) / ((2 * π - 0 : ℝ) : ℂ)) := by
    funext τ; exact fourier_coe_apply
  have hl : (fun τ : ℝ => ((2 * π * τ : ℝ) : ℂ)) = Complex.ofRealCLM ∘ fun τ => 2 * π * τ := by
    funext τ; simp
  rw [h]
  refine Complex.contDiff_exp.comp ?_
  refine ContDiff.div_const ?_ _
  refine contDiff_const.mul ?_
  rw [hl]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)

theorem modesOf_eq (g : Signal) (n : ℤ) (y : ℝ × ℝ) :
    modesOf g n y = ∫ τ in (0 : ℝ)..1, wt n τ * g (y.1, y.2, 2 * π * τ) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => fourier (-n) (x : AddCircle (2 * π - 0)) * g (y.1, y.2, x)) (a := 0) (b := 1)
    (c := 2 * π) (by positivity)
  simp only [mul_zero, mul_one] at h
  show fourierCoeffOn Real.two_pi_pos (fun θ => g (y.1, y.2, θ)) n = _
  rw [fourierCoeffOn_eq_integral _ _ Real.two_pi_pos]
  simp only [wt, smul_eq_mul]
  rw [h]
  congr 1
  rw [sub_zero, one_div]

/-! ### The azimuthal derivative and integration by parts -/

/-- The azimuthal derivative. -/
noncomputable def daz (g : Signal) : Signal := fun y => fderiv ℝ g y (0, 0, 1)

theorem hasDerivAt_slice {g : Signal} {r m θ : ℝ} (hg : DifferentiableAt ℝ g (r, m, θ)) :
    HasDerivAt (fun t => g (r, m, t)) (daz g (r, m, θ)) θ := by
  have hp : HasDerivAt (fun t : ℝ => ((r, m, t) : ℝ × ℝ × ℝ)) ((0, 0, 1) : ℝ × ℝ × ℝ) θ :=
    (hasDerivAt_const θ r).prodMk ((hasDerivAt_const θ m).prodMk (hasDerivAt_id θ))
  exact hg.hasFDerivAt.comp_hasDerivAt θ hp

theorem periodic_daz {g : Signal} {r m : ℝ} (hg : ∀ θ, DifferentiableAt ℝ g (r, m, θ))
    (hp : Function.Periodic (fun t => g (r, m, t)) (2 * π)) :
    Function.Periodic (fun t => daz g (r, m, t)) (2 * π) := by
  intro θ
  have h1 : HasDerivAt (fun t => g (r, m, t + 2 * π)) (daz g (r, m, θ + 2 * π)) θ :=
    (hasDerivAt_slice (hg (θ + 2 * π))).comp_add_const θ (2 * π)
  have he : (fun t => g (r, m, t + 2 * π)) = fun t => g (r, m, t) := funext fun t => hp t
  rw [he] at h1
  exact h1.unique (hasDerivAt_slice (hg θ))

theorem modes_ibp {g : Signal} {n : ℤ} (hn : n ≠ 0) {y : ℝ × ℝ}
    (hg : ∀ θ, ContDiffAt ℝ ∞ g (y.1, y.2, θ))
    (hp : Function.Periodic (fun t => g (y.1, y.2, t)) (2 * π)) :
    modesOf g n y = (Complex.I * n)⁻¹ * modesOf (daz g) n y := by
  have hd : ∀ θ, DifferentiableAt ℝ g (y.1, y.2, θ) := fun θ =>
    (hg θ).differentiableAt (by simp)
  have hc : Continuous fun t => daz g (y.1, y.2, t) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    have h1 : ContinuousAt (fun z => fderiv ℝ g z ((0, 0, 1) : ℝ × ℝ × ℝ)) (y.1, y.2, θ) :=
      (((hg θ).fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := ((0, 0, 1) : ℝ × ℝ × ℝ)))).continuousAt
    exact h1.comp (f := fun t : ℝ => ((y.1, y.2, t) : ℝ × ℝ × ℝ)) (by fun_prop)
  have h := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
    (f := fun t => g (y.1, y.2, t)) (f' := fun t => daz g (y.1, y.2, t))
    (fun x _ => hasDerivAt_slice (hd x)) (hc.intervalIntegrable _ _)
  show fourierCoeffOn Real.two_pi_pos (fun t => g (y.1, y.2, t)) n =
    (Complex.I * n)⁻¹ * fourierCoeffOn Real.two_pi_pos (fun t => daz g (y.1, y.2, t)) n
  rw [h]
  have hper : g (y.1, y.2, 2 * π) = g (y.1, y.2, 0) := by simpa using hp 0
  simp only [hper, sub_self, mul_zero, zero_sub]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  ring

/-! ### Iterates -/

theorem smooth_iter {g : Signal} {η : ℝ} (hg : ∀ y ∈ strip η, ContDiffAt ℝ ∞ g y) :
    ∀ a : ℕ, ∀ y ∈ strip η, ContDiffAt ℝ ∞ (daz^[a] g) y := by
  intro a
  induction a with
  | zero => exact hg
  | succ a ih =>
    intro y hy
    rw [Function.iterate_succ_apply']
    exact ((ih y hy).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0, 0, 1) : ℝ × ℝ × ℝ)))

theorem periodic_iter {g : Signal} {η : ℝ} (hg : ∀ y ∈ strip η, ContDiffAt ℝ ∞ g y)
    (hp : ∀ r ∈ Icc 0 η, ∀ m : ℝ, Function.Periodic (fun t => g (r, m, t)) (2 * π)) :
    ∀ a : ℕ, ∀ r ∈ Icc 0 η, ∀ m : ℝ,
      Function.Periodic (fun t => (daz^[a] g) (r, m, t)) (2 * π) := by
  intro a
  induction a with
  | zero => exact hp
  | succ a ih =>
    intro r hr m
    rw [Function.iterate_succ_apply']
    exact periodic_daz (fun θ => (smooth_iter hg a (r, m, θ) ⟨hr, trivial⟩).differentiableAt
      (by simp)) (ih r hr m)

theorem modes_iter {g : Signal} {η : ℝ} (hg : ∀ y ∈ strip η, ContDiffAt ℝ ∞ g y)
    (hp : ∀ r ∈ Icc 0 η, ∀ m : ℝ, Function.Periodic (fun t => g (r, m, t)) (2 * π))
    {n : ℤ} (hn : n ≠ 0) :
    ∀ a : ℕ, ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 η →
      modesOf g n y = (Complex.I * n)⁻¹ ^ a * modesOf (daz^[a] g) n y := by
  intro a
  induction a with
  | zero => intro y _; simp
  | succ a ih =>
    intro y hy
    rw [ih y hy, modes_ibp hn (fun θ => smooth_iter hg a (y.1, y.2, θ) ⟨hy, trivial⟩)
      (periodic_iter hg hp a y.1 hy y.2), Function.iterate_succ_apply', pow_succ]
    ring

/-! ### Smoothness of the coefficients up to the edge -/

public theorem modes_smooth {g : Signal} {η : ℝ} (hg : ∀ y ∈ strip η, ContDiffAt ℝ ∞ g y) (n : ℤ)
    (y : ℝ × ℝ) (hy : y.1 ∈ Icc 0 η) : ContDiffAt ℝ ∞ (modesOf g n) y := by
  have he : modesOf g n = fun q => ∫ τ in (0 : ℝ)..1, wt n τ * g (q.1, q.2, 2 * π * τ) :=
    funext fun q => modesOf_eq g n q
  rw [he, contDiffAt_infty]
  intro N
  set O : Set (ℝ × ℝ × ℝ) :=
    {z | ∃ u ∈ 𝓝 z, ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) g u} with hO
  have hOo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨u, hu, hcu⟩ => ?_
    filter_upwards [interior_mem_nhds.2 hu] with w hw
    exact ⟨u, mem_interior_iff_mem_nhds.1 hw, hcu⟩
  have hgO : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) g O := fun z ⟨u, hu, hcu⟩ =>
    (hcu.contDiffAt hu).contDiffWithinAt
  have hsO : strip η ⊆ O := fun z hz =>
    (contDiffAt_infty.mp (hg z hz) (N + 1)).contDiffOn le_rfl (by simp)
  set Ω : Set ((ℝ × ℝ) × ℝ) := {p | ((p.1.1, p.1.2, 2 * π * p.2) : ℝ × ℝ × ℝ) ∈ O} with hΩ
  have hΩo : IsOpen Ω := hOo.preimage (by fun_prop)
  have hsub : ({y} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨q, τ⟩ ⟨hq, -⟩
    rw [mem_singleton_iff] at hq
    subst hq
    exact hsO ⟨hy, trivial⟩
  obtain ⟨u, v, hu, hv, hyu, hIv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩo hsub
  have hk : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => wt n p.2 * g (p.1.1, p.1.2, 2 * π * p.2)) (u ×ˢ v) :=
    ((contDiff_infty.1 (contDiff_wt n) (N + 1)).comp contDiff_snd).contDiffOn.mul
      (hgO.comp (by fun_prop : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞)
        fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2, 2 * π * p.2) : ℝ × ℝ × ℝ)).contDiffOn
        fun p hp => huv hp)
  exact (contDiffOn_paramIntegral_on hu hv hIv N hk).contDiffAt (hu.mem_nhds (hyu rfl))

/-! ### Derivatives of an azimuthal slice -/

theorem norm_iteratedFDeriv_azslice_le (c : ℝ) {l : ℕ} (hl : 1 ≤ l) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ l (fun q : ℝ × ℝ => ((q.1, q.2, c) : ℝ × ℝ × ℝ)) q‖ ≤ 1 := by
  have h1 : ∀ L : ℝ × ℝ →L[ℝ] ℝ, ‖L‖ ≤ 1 → ‖iteratedFDeriv ℝ l (⇑L) q‖ ≤ 1 := by
    intro L hL
    have e : iteratedFDeriv ℝ l (⇑L) q =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ l id q) :=
      L.iteratedFDeriv_comp_left (f := id)
        (contDiffAt_id : ContDiffAt ℝ ∞ (id : ℝ × ℝ → ℝ × ℝ) q) (by simp)
    rw [e]
    calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ l id q‖ := L.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * 1 := mul_le_mul hL (norm_iteratedFDeriv_id_le hl q) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hp : iteratedFDeriv ℝ l (fun q : ℝ × ℝ => ((q.1, q.2, c) : ℝ × ℝ × ℝ)) q =
      (iteratedFDeriv ℝ l (fun q : ℝ × ℝ => q.1) q).prod
        (iteratedFDeriv ℝ l (fun q : ℝ × ℝ => ((q.2, c) : ℝ × ℝ)) q) :=
    iteratedFDeriv_prodMk (contDiffAt_fst : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1) q)
      ((contDiffAt_snd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2) q).prodMk contDiffAt_const)
      (by simp)
  have hp2 : iteratedFDeriv ℝ l (fun q : ℝ × ℝ => ((q.2, c) : ℝ × ℝ)) q =
      (iteratedFDeriv ℝ l (fun q : ℝ × ℝ => q.2) q).prod
        (iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => c) q) :=
    iteratedFDeriv_prodMk (contDiffAt_snd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2) q)
      contDiffAt_const (by simp)
  have hf : ‖iteratedFDeriv ℝ l (fun q : ℝ × ℝ => q.1) q‖ ≤ 1 := by
    have := h1 (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
    rwa [ContinuousLinearMap.coe_fst'] at this
  have hs : ‖iteratedFDeriv ℝ l (fun q : ℝ × ℝ => q.2) q‖ ≤ 1 := by
    have := h1 (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
    rwa [ContinuousLinearMap.coe_snd'] at this
  rw [hp, hp2, ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod,
    iteratedFDeriv_const_of_ne (by omega : l ≠ 0), Pi.zero_apply, norm_zero]
  exact max_le hf (max_le hs zero_le_one)

/-! ### Rule 4 -/

/-- Rule 4 for every class exponent. -/
public theorem modes_of_bound (d : FlatCollar) (k : ℝ) (S : Set Signal) (hS : d.Bound k S)
    (hper : ∀ f ∈ S, ∀ r ∈ Icc 0 d.ε, ∀ m : ℝ,
      Function.Periodic (fun θ => f (r, m, θ)) (2 * π)) :
    d.ModeBound k (modesOf '' S) := by
  have hfam : ∀ a : ℕ, d.Bound k ((daz^[a]) '' S) := by
    intro a
    induction a with
    | zero => simpa using hS
    | succ a ih =>
      have e : (daz^[a + 1]) '' S = (fun f y => fderiv ℝ f y (0, 0, 1)) '' ((daz^[a]) '' S) := by
        rw [Set.image_image]
        congr 1
        funext f
        exact Function.iterate_succ_apply' daz a f
      rw [e]
      exact bound_diff d k _ ih (0, 0, 1)
  obtain ⟨⟨η₀, hη₀, hs₀⟩, -⟩ := hS
  have hp₀ : ∀ f ∈ S, ∀ r ∈ Icc 0 η₀, ∀ m : ℝ,
      Function.Periodic (fun t => f (r, m, t)) (2 * π) := fun f hf r hr m =>
    hper f hf r ⟨hr.1, hr.2.trans hη₀.2⟩ m
  refine ⟨⟨η₀ / 2, ⟨by linarith [hη₀.1], by linarith [hη₀.2, hη₀.1]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ n _ y hy
    exact modes_smooth (hs₀ f hf) n y ⟨hy.1, by linarith [hy.2, hη₀.1]⟩
  intro a j γ hγ0 hγ1 hγk
  obtain ⟨C, hC, η, hη, H⟩ := (hfam a).2 j γ hγ0 hγ1 hγk
  refine ⟨j ! * C, by positivity, min η (η₀ / 2),
    ⟨lt_min hη.1 (by linarith [hη₀.1]), (min_le_left _ _).trans hη.2⟩, ?_⟩
  rintro τ hτ _ ⟨f, hf, rfl⟩ n hn y hy i hi
  have hτη : τ ≤ η := hτ.2.trans (min_le_left _ _)
  have hτη₀ : τ ≤ η₀ / 2 := hτ.2.trans (min_le_right _ _)
  set G := daz^[a] f with hG
  have hGs : ∀ z ∈ strip η₀, ContDiffAt ℝ ∞ G z := smooth_iter (hs₀ f hf) a
  set X := C * d.F τ ^ (k - γ) with hX
  have hHG : ∀ z ∈ strip τ, ∀ l ≤ j, ‖iteratedFDeriv ℝ l G z‖ ≤ X := fun z hz l hl =>
    H τ ⟨hτ.1, hτη⟩ G ⟨f, hf, rfl⟩ z hz l hl
  have hX0 : 0 ≤ X := (norm_nonneg _).trans
    (hHG (0, 0, 0) ⟨⟨le_rfl, hτ.1.le⟩, trivial⟩ 0 (Nat.zero_le _))
  set O' : Set (ℝ × ℝ × ℝ) := {z | z.1 ∈ Ioo 0 η₀} with hO'
  have hO'o : IsOpen O' := isOpen_Ioo.preimage continuous_fst
  have hGO' : ContDiffOn ℝ ∞ G O' := fun z hz =>
    (hGs z ⟨Ioo_subset_Icc_self hz, trivial⟩).contDiffWithinAt
  set U' : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo 0 η₀} with hU'
  have hU'o : IsOpen U' := isOpen_Ioo.preimage continuous_fst
  have hkU : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => wt n p.2 * G (p.1.1, p.1.2, 2 * π * p.2))
      (U' ×ˢ univ) :=
    ((contDiff_wt n).comp contDiff_snd).contDiffOn.mul
      (hGO'.comp (by fun_prop : ContDiff ℝ ∞
        fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2, 2 * π * p.2) : ℝ × ℝ × ℝ)).contDiffOn
        fun p hp => hp.1)
  have hqU : ∀ q : ℝ × ℝ, q.1 ∈ Ioc 0 τ → q ∈ U' := fun q hq =>
    ⟨hq.1, by linarith [hq.2, hη₀.1]⟩
  -- the bound for the `a`-th azimuthal derivative, in the open part of the slab
  have hint : ∀ q : ℝ × ℝ, q.1 ∈ Ioc 0 τ → ‖iteratedFDeriv ℝ i (modesOf G n) q‖ ≤ i ! * X := by
    intro q hq
    have he : modesOf G n = fun q => ∫ t in (0 : ℝ)..1, wt n t * G (q.1, q.2, 2 * π * t) :=
      funext fun q => modesOf_eq G n q
    rw [he]
    refine norm_iteratedFDeriv_paramIntegral_le hU'o i hkU (hqU q hq) fun t _ => ?_
    show ‖iteratedFDeriv ℝ i (fun q' : ℝ × ℝ => wt n t * G (q'.1, q'.2, 2 * π * t)) q‖ ≤ i ! * X
    have hsl : ContDiffAt ℝ ∞ (fun q' : ℝ × ℝ => ((q'.1, q'.2, 2 * π * t) : ℝ × ℝ × ℝ)) q := by
      fun_prop
    have hslO : ((q.1, q.2, 2 * π * t) : ℝ × ℝ × ℝ) ∈ O' := hqU q hq
    have hcomp : ContDiffAt ℝ ∞ (fun q' : ℝ × ℝ => G (q'.1, q'.2, 2 * π * t)) q :=
      (hGO'.contDiffAt (hO'o.mem_nhds hslO)).comp q hsl
    have hfun : (fun q' : ℝ × ℝ => wt n t * G (q'.1, q'.2, 2 * π * t)) =
        wt n t • (fun q' : ℝ × ℝ => G (q'.1, q'.2, 2 * π * t)) := by
      funext q'; simp
    have hsm : iteratedFDeriv ℝ i (fun q' : ℝ × ℝ => wt n t * G (q'.1, q'.2, 2 * π * t)) q =
        wt n t • iteratedFDeriv ℝ i (fun q' : ℝ × ℝ => G (q'.1, q'.2, 2 * π * t)) q := by
      rw [hfun]; exact iteratedFDeriv_const_smul_apply (hcomp.of_le (by simp))
    have hfdb := norm_iteratedFDeriv_comp_le_at (g := G)
      (f := fun q' : ℝ × ℝ => ((q'.1, q'.2, 2 * π * t) : ℝ × ℝ × ℝ)) hO'o hGO' hsl hslO i
      (C := X) (D := 1) (fun l hl => hHG _ ⟨⟨hq.1.le, hq.2⟩, trivial⟩ l (hl.trans hi))
      (fun l h1 _ => by rw [one_pow]; exact norm_iteratedFDeriv_azslice_le _ h1 q)
    rw [one_pow, mul_one] at hfdb
    rw [hsm, norm_smul, norm_wt, one_mul]
    exact hfdb
  have hc : ‖(Complex.I * n)⁻¹‖ = |(n : ℝ)|⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hn0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have hint2 : ∀ q : ℝ × ℝ, q.1 ∈ Ioc 0 τ →
      |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (modesOf f n) q‖ ≤ j ! * X := by
    intro q hq
    have hev : modesOf f n =ᶠ[𝓝 q] (Complex.I * n)⁻¹ ^ a • modesOf G n := by
      filter_upwards [hU'o.mem_nhds (hqU q hq)] with q' hq'
      rw [Pi.smul_apply, smul_eq_mul]
      exact modes_iter (hs₀ f hf) (hp₀ f hf) hn a q' (Ioo_subset_Icc_self hq')
    have hGsm : ContDiffAt ℝ ∞ (modesOf G n) q :=
      modes_smooth hGs n q (Ioo_subset_Icc_self (hqU q hq))
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds,
      iteratedFDeriv_const_smul_apply (hGsm.of_le (by simp)), norm_smul, norm_pow, hc]
    calc |(n : ℝ)| ^ a * (|(n : ℝ)|⁻¹ ^ a * ‖iteratedFDeriv ℝ i (modesOf G n) q‖)
        = ‖iteratedFDeriv ℝ i (modesOf G n) q‖ := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn0.ne', one_pow, one_mul]
      _ ≤ i ! * X := hint q hq
      _ ≤ j ! * X := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hX0
  have key : |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (modesOf f n) y‖ ≤ j ! * X := by
    rcases eq_or_lt_of_le hy.1 with h0 | hpos
    · have hcont : ContinuousAt
          (fun q => |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (modesOf f n) q‖) y :=
        continuousAt_const.mul
          (((modes_smooth (hs₀ f hf) n y ⟨hy.1, by linarith [hy.2, hη₀.1]⟩).iteratedFDeriv_right
            (m := 0) (i := i) (by simp)).continuousAt.norm)
      have hpath : Tendsto (fun t : ℝ => ((y.1 + t, y.2) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 y) := by
        have hc' : Continuous (fun t : ℝ => ((y.1 + t, y.2) : ℝ × ℝ)) := by fun_prop
        have h := hc'.tendsto 0
        simp only [add_zero, Prod.mk.eta] at h
        exact tendsto_nhdsWithin_of_tendsto_nhds h
      refine le_of_tendsto (hcont.tendsto.comp hpath) ?_
      filter_upwards [Ioc_mem_nhdsGT hτ.1] with t ht
      exact hint2 _ ⟨show 0 < y.1 + t by linarith [ht.1], show y.1 + t ≤ τ by linarith [ht.2]⟩
    · exact hint2 y ⟨hpos, hy.2⟩
  calc _ ≤ j ! * X := key
    _ = _ := by rw [hX]; ring

end QS.FlatCollar
