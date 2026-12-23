module

public import QS.Lib.CauchyKovalevskayaDefs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-! Uniqueness of analytic solution germs for uₜₜ = F(jet u) (`CK.germUniqueness`).

Let u, v be analytic solution germs at (0,s) with the same Cauchy data. By induction on m, the
time derivatives ∂ₜⁱu(0,r) and ∂ₜⁱv(0,r) agree for i ≤ m and r near s. In the step, the
tangential derivatives of these coefficients agree too, so along each vertical line the two jets
differ by O(tᵐ). F is Lipschitz near the initial jet, so uₜₜ − vₜₜ = F(jet u) − F(jet v) is
O(tᵐ) there, and its first m Taylor coefficients vanish (analytic order). That gives order m+1.
Finally, on each vertical line u − v is analytic with all derivatives zero at t = 0. -/

public section

namespace QS

open Filter Topology Set Asymptotics Metric
open scoped ContDiff

namespace CK

/-! ### One variable -/

/-- Vanishing Taylor coefficients below m give a bound O(tᵐ). -/
private theorem isBigO_pow_of_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {m : ℕ}
    (h : ∀ i < m, iteratedDeriv i f 0 = 0) : f =O[𝓝 0] fun t => t ^ m := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2 h)
  have hb : g =O[𝓝 0] fun _ => (1 : ℝ) := hg.continuousAt.tendsto.isBigO_one ℝ
  have h1 : (fun z : ℝ => (z - 0) ^ m • g z) =O[𝓝 0] fun t => t ^ m := by
    have := (isBigO_refl (fun t : ℝ => t ^ m) (𝓝 0)).mul hb
    simpa only [sub_zero, smul_eq_mul, mul_one] using this
  exact h1.congr' (hfg.mono fun z hz => hz.symm) EventuallyEq.rfl

/-- A bound O(tᵐ) makes the Taylor coefficients below m vanish. -/
private theorem iteratedDeriv_of_isBigO_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {m : ℕ}
    (h : f =O[𝓝 0] fun t => t ^ m) : ∀ i < m, iteratedDeriv i f 0 = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  by_cases htop : analyticOrderAt f 0 = ⊤
  · simp [htop]
  rw [← Nat.cast_analyticOrderNatAt htop, Nat.cast_le]
  by_contra hlt
  rw [not_le] at hlt
  have hθ := hf.isTheta_pow_sub htop
  have h2 : (fun z : ℝ => z ^ analyticOrderNatAt f 0) =O[𝓝 0] fun t => t ^ m := by
    have := hθ.symm.isBigO.trans h
    simpa only [sub_zero] using this
  have h3 := h2.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) hlt)
  refine isLittleO_irrefl ?_ h3
  have : ∀ᶠ z in 𝓝[≠] (0 : ℝ), z ^ analyticOrderNatAt f 0 ≠ 0 :=
    eventually_nhdsWithin_of_forall fun z hz => pow_ne_zero _ hz
  exact (this.frequently).filter_mono nhdsWithin_le_nhds

/-- Composition with a C¹ map preserves a bound O(tᵐ), m ≥ 1, on the difference. -/
private theorem comp_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {φ ψ : ℝ → E} {m : ℕ} (hm : 1 ≤ m) (hF : ContDiffAt ℝ 1 F (φ 0))
    (hφ : ContinuousAt φ 0) (hψ : ContinuousAt ψ 0)
    (h : (fun t => φ t - ψ t) =O[𝓝 0] fun t => t ^ m) :
    (fun t => F (φ t) - F (ψ t)) =O[𝓝 0] fun t => t ^ m := by
  have h0 : φ 0 = ψ 0 := by
    have hz : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    exact sub_eq_zero.1 (h.eq_zero_imp.self_of_nhds hz)
  obtain ⟨K, U, hU, hL⟩ := hF.exists_lipschitzOnWith
  have e1 : ∀ᶠ t in 𝓝 0, φ t ∈ U := hφ.preimage_mem_nhds hU
  have e2 : ∀ᶠ t in 𝓝 0, ψ t ∈ U := hψ.preimage_mem_nhds (h0 ▸ hU)
  refine IsBigO.trans ?_ h
  refine IsBigO.of_bound K ?_
  filter_upwards [e1, e2] with t h1 h2
  have := hL.dist_le_mul _ h1 _ h2
  rw [dist_eq_norm, dist_eq_norm] at this
  exact this

/-! ### Partial derivatives -/

/-- The time derivative of an analytic function is analytic. -/
theorem analyticAt_d₁ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : AnalyticAt ℝ f q) :
    AnalyticAt ℝ (d₁ f) q :=
  (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _ |>.comp hf.fderiv

/-- The tangential derivative of an analytic function is analytic. -/
theorem analyticAt_d₂ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : AnalyticAt ℝ f q) :
    AnalyticAt ℝ (d₂ f) q :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _ |>.comp hf.fderiv

private theorem analyticOnNhd_iterate_d₁ {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hf : AnalyticOnNhd ℝ f U) : ∀ i, AnalyticOnNhd ℝ (d₁^[i] f) U
  | 0 => hf
  | i + 1 => fun q hq => by
    rw [Function.iterate_succ_apply']
    exact analyticAt_d₁ (analyticOnNhd_iterate_d₁ hf i q hq)

/-- The time derivative is local. -/
theorem d₁_eventuallyEq {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (huv : u =ᶠ[𝓝 q] v) :
    d₁ u =ᶠ[𝓝 q] d₁ v :=
  (huv.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [d₁, hy]

/-- The tangential derivative is local. -/
theorem d₂_eventuallyEq {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (huv : u =ᶠ[𝓝 q] v) :
    d₂ u =ᶠ[𝓝 q] d₂ v :=
  (huv.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [d₂, hy]

/-- The time derivative is the derivative along t ↦ (t, r). -/
theorem hasDerivAt_row {f : ℝ × ℝ → ℝ} {t r : ℝ} (hf : DifferentiableAt ℝ f (t, r)) :
    HasDerivAt (fun t => f (t, r)) (d₁ f (t, r)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))

/-- The tangential derivative is the derivative along r ↦ (t, r). -/
theorem hasDerivAt_col {f : ℝ × ℝ → ℝ} {t r : ℝ} (hf : DifferentiableAt ℝ f (t, r)) :
    HasDerivAt (fun r => f (t, r)) (d₂ f (t, r)) r := by
  exact hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))

/-- Restriction of an analytic function to t ↦ (t, r). -/
theorem analyticAt_row {f : ℝ × ℝ → ℝ} {t r : ℝ} (hf : AnalyticAt ℝ f (t, r)) :
    AnalyticAt ℝ (fun t => f (t, r)) t :=
  AnalyticAt.comp (g := f) (f := fun t : ℝ => (t, r)) hf (analyticAt_id.prod analyticAt_const)

/-- The two first derivatives commute on analytic functions. -/
theorem d₂_d₁ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : AnalyticAt ℝ f q) :
    d₂ (d₁ f) q = d₁ (d₂ f) q := by
  have hs := (hf.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q := hf.fderiv.differentiableAt
  show fderiv ℝ (fun y => fderiv ℝ f y ((1 : ℝ), (0 : ℝ))) q ((0 : ℝ), (1 : ℝ)) =
    fderiv ℝ (fun y => fderiv ℝ f y ((0 : ℝ), (1 : ℝ))) q ((1 : ℝ), (0 : ℝ))
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs _ _

private theorem d₂_iterate_d₁ {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) : ∀ i, ∀ q ∈ U, d₂ (d₁^[i] f) q = d₁^[i] (d₂ f) q
  | 0 => fun _ _ => rfl
  | i + 1 => fun q hq => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      d₂_d₁ (analyticOnNhd_iterate_d₁ hf i q hq)]
    apply (d₁_eventuallyEq _).eq_of_nhds
    filter_upwards [hU.mem_nhds hq] with y hy using d₂_iterate_d₁ hU hf i y hy

/-- Iterated time derivatives along a vertical line are the iterated partials. -/
private theorem iteratedDeriv_row {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) (r : ℝ) :
    ∀ i, ∀ t, (t, r) ∈ U → iteratedDeriv i (fun t => f (t, r)) t = d₁^[i] f (t, r)
  | 0 => fun t _ => by simp
  | i + 1 => fun t ht => by
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv i (fun t => f (t, r)) =ᶠ[𝓝 t] fun t => d₁^[i] f (t, r) := by
      have : {t | (t, r) ∈ U} ∈ 𝓝 t :=
        (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds ht
      filter_upwards [this] with y hy using iteratedDeriv_row hU hf r i y hy
    rw [hev.deriv_eq]
    exact (hasDerivAt_row (analyticOnNhd_iterate_d₁ hf i _ ht).differentiableAt).deriv

/-- Functions agreeing on an initial segment have the same tangential derivative there. -/
private theorem d₂_line_congr {a b : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {r : ℝ} (hr : r ∈ I)
    (ha : DifferentiableAt ℝ a (0, r)) (hb : DifferentiableAt ℝ b (0, r))
    (hab : ∀ r' ∈ I, a (0, r') = b (0, r')) : d₂ a (0, r) = d₂ b (0, r) := by
  rw [← (hasDerivAt_col ha).deriv, ← (hasDerivAt_col hb).deriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hI.mem_nhds hr] with r' hr' using hab r' hr'

/-! ### The jet -/

private theorem continuousAt_jet {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : AnalyticAt ℝ f q) :
    ContinuousAt (jet f) q :=
  continuousAt_id.prodMk (hf.continuousAt.prodMk
    (((analyticAt_d₁ hf).continuousAt.prodMk (analyticAt_d₂ hf).continuousAt).prodMk
      ((analyticAt_d₂ (analyticAt_d₁ hf)).continuousAt.prodMk
        (analyticAt_d₂ (analyticAt_d₂ hf)).continuousAt)))

/-- The jet of a solution germ on the initial line is the prescribed jet. -/
private theorem jet_initial {F : Args → ℝ} {g h : ℝ → ℝ} {s : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : SolutionAt F g h s u) : jet u (0, s) = initialJet g h s := by
  obtain ⟨ha, -, hd⟩ := hu
  have hev : ∀ᶠ r in 𝓝 s, AnalyticAt ℝ u (0, r) :=
    ((continuous_const.prodMk continuous_id).tendsto s).eventually ha.eventually_analyticAt
  have d2 : ∀ᶠ r in 𝓝 s, d₂ u (0, r) = deriv g r := by
    filter_upwards [hev, hd.eventually_nhds] with r hr hdr
    rw [← (hasDerivAt_col hr.differentiableAt).deriv]
    exact Filter.EventuallyEq.deriv_eq (hdr.mono fun r' h => h.1)
  simp only [jet, initialJet]
  rw [hd.self_of_nhds.1, hd.self_of_nhds.2, d2.self_of_nhds,
    ← (hasDerivAt_col (analyticAt_d₁ ha).differentiableAt).deriv,
    ← (hasDerivAt_col (analyticAt_d₂ ha).differentiableAt).deriv,
    Filter.EventuallyEq.deriv_eq (hd.mono fun r h => h.2), Filter.EventuallyEq.deriv_eq d2]

/-! ### Uniqueness -/

/-- The inductive step: agreement of the time derivatives through order m ≥ 1 on the
initial segment gives agreement at order m + 1. -/
private theorem step {F : Args → ℝ} {u v : ℝ × ℝ → ℝ} {s ρ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hu : AnalyticOnNhd ℝ u (ball (0, s) ρ)) (hv : AnalyticOnNhd ℝ v (ball (0, s) ρ))
    (equ : ∀ q ∈ ball ((0 : ℝ), s) ρ, d₁ (d₁ u) q = F (jet u q))
    (eqv : ∀ q ∈ ball ((0 : ℝ), s) ρ, d₁ (d₁ v) q = F (jet v q))
    (hF : ∀ r ∈ ball s ρ, AnalyticAt ℝ F (jet u (0, r)))
    (hc : ∀ i ≤ m, ∀ r ∈ ball s ρ, d₁^[i] u (0, r) = d₁^[i] v (0, r)) :
    ∀ r ∈ ball s ρ, d₁^[m + 1] u (0, r) = d₁^[m + 1] v (0, r) := by
  intro r hr
  have hB : IsOpen (ball ((0 : ℝ), s) ρ) := isOpen_ball
  have hρ : 0 < ρ := pos_of_mem_ball hr
  have mem : ∀ t ∈ ball (0 : ℝ) ρ, (t, r) ∈ ball ((0 : ℝ), s) ρ := fun t ht => by
    rw [← ball_prod_same]; exact ⟨ht, hr⟩
  have mem0 : ((0 : ℝ), r) ∈ ball ((0 : ℝ), s) ρ := mem 0 (mem_ball_self hρ)
  have nh : ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := ball_mem_nhds _ hρ
  -- a component bound from agreement of its time derivatives
  have comp : ∀ a b : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ a (ball (0, s) ρ) →
      AnalyticOnNhd ℝ b (ball (0, s) ρ) → (∀ i < m, d₁^[i] a (0, r) = d₁^[i] b (0, r)) →
      (fun t => a (t, r) - b (t, r)) =O[𝓝 0] fun t => t ^ m := by
    intro a b ha hb hab
    have ra : AnalyticAt ℝ (fun t => a (t, r)) 0 := analyticAt_row (ha _ mem0)
    have rb : AnalyticAt ℝ (fun t => b (t, r)) 0 := analyticAt_row (hb _ mem0)
    refine isBigO_pow_of_iteratedDeriv (ra.sub rb) fun i hi => ?_
    have e := iteratedDeriv_sub (n := i) (ra.contDiffAt) (rb.contDiffAt)
    rw [e, iteratedDeriv_row hB ha r i 0 mem0, iteratedDeriv_row hB hb r i 0 mem0, hab i hi,
      sub_self]
  have an1 := analyticOnNhd_iterate_d₁ hu
  have an2 := analyticOnNhd_iterate_d₁ hv
  have dA : ∀ {f : ℝ × ℝ → ℝ}, AnalyticOnNhd ℝ f (ball (0, s) ρ) →
      AnalyticOnNhd ℝ (d₁ f) (ball (0, s) ρ) := fun hf q hq => analyticAt_d₁ (hf q hq)
  have dB : ∀ {f : ℝ × ℝ → ℝ}, AnalyticOnNhd ℝ f (ball (0, s) ρ) →
      AnalyticOnNhd ℝ (d₂ f) (ball (0, s) ρ) := fun hf q hq => analyticAt_d₂ (hf q hq)
  -- tangential derivatives of the agreeing coefficients agree
  have memr : ∀ r' ∈ ball s ρ, ((0 : ℝ), r') ∈ ball ((0 : ℝ), s) ρ := fun r' hr' => by
    rw [← ball_prod_same]; exact ⟨mem_ball_self hρ, hr'⟩
  have tan : ∀ i ≤ m, ∀ r' ∈ ball s ρ, d₂ (d₁^[i] u) (0, r') = d₂ (d₁^[i] v) (0, r') :=
    fun i hi r' hr' => d₂_line_congr isOpen_ball hr' (an1 i _ (memr r' hr')).differentiableAt
      (an2 i _ (memr r' hr')).differentiableAt (hc i hi)
  have tan2 : ∀ i ≤ m, d₂ (d₂ (d₁^[i] u)) (0, r) = d₂ (d₂ (d₁^[i] v)) (0, r) := by
    intro i hi
    exact d₂_line_congr isOpen_ball hr (dB (an1 i) _ mem0).differentiableAt
      (dB (an2 i) _ mem0).differentiableAt (tan i hi)
  -- the jets differ by O(tᵐ) along the line
  have hjet : (fun t => jet u (t, r) - jet v (t, r)) =O[𝓝 0] fun t => t ^ m := by
    have c0 := comp u v hu hv fun i hi => hc i hi.le r hr
    have c1 := comp (d₁ u) (d₁ v) (dA hu) (dA hv) fun i hi => by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
      exact hc (i + 1) hi r hr
    have c2 := comp (d₂ u) (d₂ v) (dB hu) (dB hv) fun i hi => by
      rw [← d₂_iterate_d₁ hB hu i _ mem0, ← d₂_iterate_d₁ hB hv i _ mem0]
      exact tan i hi.le r hr
    have c3 := comp (d₂ (d₁ u)) (d₂ (d₁ v)) (dB (dA hu)) (dB (dA hv)) fun i hi => by
      rw [← d₂_iterate_d₁ hB (dA hu) i _ mem0, ← d₂_iterate_d₁ hB (dA hv) i _ mem0,
        ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
      exact tan (i + 1) hi r hr
    have c4 := comp (d₂ (d₂ u)) (d₂ (d₂ v)) (dB (dB hu)) (dB (dB hv)) fun i hi => by
      rw [← d₂_iterate_d₁ hB (dB hu) i _ mem0, ← d₂_iterate_d₁ hB (dB hv) i _ mem0]
      have eu : d₁^[i] (d₂ u) =ᶠ[𝓝 ((0 : ℝ), r)] d₂ (d₁^[i] u) := by
        filter_upwards [hB.mem_nhds mem0] with q hq using (d₂_iterate_d₁ hB hu i q hq).symm
      have ev : d₁^[i] (d₂ v) =ᶠ[𝓝 ((0 : ℝ), r)] d₂ (d₁^[i] v) := by
        filter_upwards [hB.mem_nhds mem0] with q hq using (d₂_iterate_d₁ hB hv i q hq).symm
      simp only [d₂] at eu ev ⊢
      rw [(eu.fderiv (𝕜 := ℝ)).eq_of_nhds, (ev.fderiv (𝕜 := ℝ)).eq_of_nhds]
      have := tan2 i hi.le
      simpa only [d₂] using this
    have c00 : (fun t : ℝ => ((t, r) : ℝ × ℝ) - (t, r)) =O[𝓝 0] fun t => t ^ m := by
      simp only [sub_self]; exact isBigO_zero _ _
    have := c00.prod_left (c0.prod_left ((c1.prod_left c2).prod_left (c3.prod_left c4)))
    refine this.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    simp only [jet, Prod.mk_sub_mk]
  -- the second time derivatives differ by O(tᵐ)
  have hrow : ∀ f : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ f (ball (0, s) ρ) →
      ContinuousAt (fun t => jet f (t, r)) 0 := fun f hf =>
    ContinuousAt.comp (g := jet f) (f := fun t : ℝ => (t, r)) (continuousAt_jet (hf _ mem0))
      (continuousAt_id.prodMk continuousAt_const)
  have hFF := comp_isBigO hm ((hF r hr).contDiffAt) (hrow u hu) (hrow v hv) hjet
  have htt : (fun t => d₁ (d₁ u) (t, r) - d₁ (d₁ v) (t, r)) =O[𝓝 0] fun t => t ^ m := by
    refine hFF.congr' ?_ EventuallyEq.rfl
    filter_upwards [nh] with t ht
    rw [equ _ (mem t ht), eqv _ (mem t ht)]
  -- read off the Taylor coefficient of order m - 1
  have r1 : AnalyticAt ℝ (fun t => d₁ (d₁ u) (t, r)) 0 := analyticAt_row (dA (dA hu) _ mem0)
  have r2 : AnalyticAt ℝ (fun t => d₁ (d₁ v) (t, r)) 0 := analyticAt_row (dA (dA hv) _ mem0)
  have z := iteratedDeriv_of_isBigO_pow (r1.sub r2) htt (m - 1) (by omega)
  have e := iteratedDeriv_sub (n := m - 1) (r1.contDiffAt) (r2.contDiffAt)
  rw [e, iteratedDeriv_row hB (dA (dA hu)) r _ 0 mem0, iteratedDeriv_row hB (dA (dA hv)) r _ 0 mem0,
    sub_eq_zero] at z
  simp only [← Function.iterate_succ_apply] at z
  have hm' : (m - 1).succ.succ = m + 1 := by omega
  rwa [hm'] at z

/-- Uniqueness of analytic solution germs at one initial point. -/
theorem germUniqueness {F : Args → ℝ} {g h : ℝ → ℝ} {s : ℝ} {u v : ℝ × ℝ → ℝ}
    (hF : AnalyticAt ℝ F (initialJet g h s)) (hu : SolutionAt F g h s u)
    (hv : SolutionAt F g h s v) : u =ᶠ[𝓝 ((0, s) : ℝ × ℝ)] v := by
  have hFu : ∀ᶠ r in 𝓝 s, AnalyticAt ℝ F (jet u (0, r)) := by
    have hc : ContinuousAt (fun r => jet u (0, r)) s :=
      ContinuousAt.comp (g := jet u) (f := fun r : ℝ => ((0 : ℝ), r)) (continuousAt_jet hu.1)
        (continuousAt_const.prodMk continuousAt_id)
    have := hF.eventually_analyticAt
    rw [← jet_initial hu] at this
    exact hc.eventually this
  have lift : ∀ {P : ℝ → Prop}, (∀ᶠ r in 𝓝 s, P r) → ∀ᶠ q in 𝓝 ((0 : ℝ), s), P q.2 :=
    fun hP => (continuous_snd.tendsto ((0 : ℝ), s)).eventually hP
  have all := (hu.1.eventually_analyticAt.and hv.1.eventually_analyticAt).and
    ((hu.2.1.and hv.2.1).and ((lift hu.2.2).and ((lift hv.2.2).and (lift hFu))))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 all
  have memq : ∀ r ∈ ball s ρ, ((0 : ℝ), r) ∈ ball ((0 : ℝ), s) ρ := fun r hr => by
    rw [← ball_prod_same]; exact ⟨mem_ball_self hρ, hr⟩
  have Au : AnalyticOnNhd ℝ u (ball (0, s) ρ) := fun q hq => (hball q hq).1.1
  have Av : AnalyticOnNhd ℝ v (ball (0, s) ρ) := fun q hq => (hball q hq).1.2
  have equ : ∀ q ∈ ball ((0 : ℝ), s) ρ, d₁ (d₁ u) q = F (jet u q) :=
    fun q hq => (hball q hq).2.1.1
  have eqv : ∀ q ∈ ball ((0 : ℝ), s) ρ, d₁ (d₁ v) q = F (jet v q) :=
    fun q hq => (hball q hq).2.1.2
  have du : ∀ r ∈ ball s ρ, u (0, r) = g r ∧ d₁ u (0, r) = h r :=
    fun r hr => (hball _ (memq r hr)).2.2.1
  have dv : ∀ r ∈ ball s ρ, v (0, r) = g r ∧ d₁ v (0, r) = h r :=
    fun r hr => (hball _ (memq r hr)).2.2.2.1
  have hF' : ∀ r ∈ ball s ρ, AnalyticAt ℝ F (jet u (0, r)) :=
    fun r hr => (hball _ (memq r hr)).2.2.2.2
  -- all time derivatives agree on the initial segment
  have hc : ∀ m, ∀ i ≤ m + 1, ∀ r ∈ ball s ρ, d₁^[i] u (0, r) = d₁^[i] v (0, r) := by
    intro m
    induction m with
    | zero =>
      intro i hi r hr
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp only [Function.iterate_zero, id]; rw [(du r hr).1, (dv r hr).1]
      · simp only [Function.iterate_one]; rw [(du r hr).2, (dv r hr).2]
    | succ m ih =>
      intro i hi r hr
      rcases Nat.lt_or_ge i (m + 2) with hlt | hge
      · exact ih i (by omega) r hr
      · have : i = m + 1 + 1 := by omega
        subst this
        exact step (by omega) Au Av equ eqv hF' ih r hr
  -- conclude along each vertical line
  have B : ball ((0 : ℝ), s) ρ ∈ 𝓝 ((0 : ℝ), s) := ball_mem_nhds _ hρ
  filter_upwards [B] with q hq
  obtain ⟨t, r⟩ := q
  rw [← ball_prod_same] at hq
  obtain ⟨ht, hr⟩ := hq
  have mem : ∀ t' ∈ ball (0 : ℝ) ρ, (t', r) ∈ ball ((0 : ℝ), s) ρ := fun t' ht' => by
    rw [← ball_prod_same]; exact ⟨ht', hr⟩
  have an : AnalyticOnNhd ℝ (fun t' => u (t', r) - v (t', r)) (ball 0 ρ) := fun t' ht' =>
    (analyticAt_row (Au _ (mem t' ht'))).sub (analyticAt_row (Av _ (mem t' ht')))
  have top : analyticOrderAt (fun t' => u (t', r) - v (t', r)) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (an 0 (mem_ball_self hρ))]
    intro i _
    have ra : AnalyticAt ℝ (fun t' => u (t', r)) 0 := analyticAt_row (Au _ (mem 0 (mem_ball_self hρ)))
    have rb : AnalyticAt ℝ (fun t' => v (t', r)) 0 := analyticAt_row (Av _ (mem 0 (mem_ball_self hρ)))
    have e := iteratedDeriv_sub (n := i) (ra.contDiffAt) (rb.contDiffAt)
    show iteratedDeriv i ((fun t' => u (t', r)) - fun t' => v (t', r)) 0 = 0
    rw [e, iteratedDeriv_row isOpen_ball Au r i 0 (mem 0 (mem_ball_self hρ)),
      iteratedDeriv_row isOpen_ball Av r i 0 (mem 0 (mem_ball_self hρ)),
      hc i i (by omega) r hr, sub_self]
  have z := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self hρ) (analyticOrderAt_eq_top.1 top) ht
  exact sub_eq_zero.1 z

end CK

end QS
