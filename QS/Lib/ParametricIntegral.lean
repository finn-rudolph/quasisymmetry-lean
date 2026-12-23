module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Smooth dependence of integrals over `[0, 1]` on a parameter. If `k` is smooth on `U × ℝ` with `U`
open, then `p ↦ ∫₀¹ k (p, τ) dτ` is smooth on `U`. The proof iterates
`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`. -/

@[expose] public section

namespace QS

open scoped ContDiff Topology
open MeasureTheory

universe u

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]

/-- The partial differential of `k` in the parameter. -/
noncomputable def paramDeriv {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : H × ℝ → F) (x : H × ℝ) : H →L[ℝ] F :=
  (fderiv ℝ k x).comp ((ContinuousLinearMap.id ℝ H).prod 0)

theorem hasFDerivAt_paramIntegral {U : Set H} (hU : IsOpen U) {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : H × ℝ → F}
    (hk : ContDiffOn ℝ ∞ k (U ×ˢ Set.univ)) {p₀ : H} (hp₀ : p₀ ∈ U) :
    HasFDerivAt (fun p => ∫ τ in (0 : ℝ)..1, k (p, τ))
      (∫ τ in (0 : ℝ)..1, paramDeriv k (p₀, τ)) p₀ := by
  have hUU : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  have hsub : Metric.closedBall p₀ (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcont : ∀ p ∈ U, Continuous fun τ : ℝ => k (p, τ) := fun p hp =>
    continuousOn_univ.1 (hk.continuousOn.comp (by fun_prop) fun τ _ => ⟨hp, trivial⟩)
  have hk' : ContinuousOn (paramDeriv k) (U ×ˢ Set.univ) :=
    (hk.continuousOn_fderiv_of_isOpen hUU (by simp)).clm_comp continuousOn_const
  have hcont' : ∀ p ∈ U, Continuous fun τ : ℝ => paramDeriv k (p, τ) := fun p hp =>
    continuousOn_univ.1 (hk'.comp (by fun_prop) fun τ _ => ⟨hp, trivial⟩)
  have hK : IsCompact (Metric.closedBall p₀ (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hk'.mono (Set.prod_mono hsub (Set.subset_univ _)))
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball p₀ (δ / 2)) (bound := fun _ => C) (Metric.ball_mem_nhds _ (by linarith))
  · filter_upwards [hU.mem_nhds hp₀] with p hp
    exact (hcont p hp).aestronglyMeasurable
  · exact (hcont p₀ hp₀).intervalIntegrable _ _
  · exact (hcont' p₀ hp₀).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun τ hτ p hp => hC _ ⟨Metric.ball_subset_closedBall hp, ?_⟩
    rw [Set.uIoc_of_le zero_le_one] at hτ
    exact Set.Ioc_subset_Icc_self hτ
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun τ _ p hp => ?_
    have hpU : (p, τ) ∈ U ×ˢ (Set.univ : Set ℝ) :=
      ⟨hball (Metric.ball_subset_ball (by linarith) hp), trivial⟩
    have hd : DifferentiableAt ℝ k (p, τ) :=
      (hk.contDiffAt (hUU.mem_nhds hpU)).differentiableAt (by simp)
    have hin : HasFDerivAt (fun q : H => (q, τ)) ((ContinuousLinearMap.id ℝ H).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const τ p)
    exact hd.hasFDerivAt.comp p hin

omit [ProperSpace H] in
theorem contDiffOn_paramDeriv {U : Set H} (hU : IsOpen U) {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : H × ℝ → F} (hk : ContDiffOn ℝ ∞ k (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (paramDeriv k) (U ×ˢ Set.univ) :=
  (hk.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_comp contDiffOn_const

/-- Smoothness of a parametric integral over `[0, 1]`. -/
theorem contDiffOn_paramIntegral {U : Set H} (hU : IsOpen U) :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {k : H × ℝ → F}, ContDiffOn ℝ ∞ k (U ×ˢ Set.univ) →
      ContDiffOn ℝ n (fun p => ∫ τ in (0 : ℝ)..1, k (p, τ)) U := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ k hk
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hasFDerivAt_paramIntegral hU hk hp).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ _ k hk
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hasFDerivAt_paramIntegral hU hk hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine (ih (contDiffOn_paramDeriv hU hk)).congr fun p hp => ?_
    exact (hasFDerivAt_paramIntegral hU hk hp).fderiv

theorem contDiffOn_paramIntegral_infty {U : Set H} (hU : IsOpen U) {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : H × ℝ → F}
    (hk : ContDiffOn ℝ ∞ k (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun p => ∫ τ in (0 : ℝ)..1, k (p, τ)) U :=
  contDiffOn_infty.2 fun n => contDiffOn_paramIntegral hU n hk

end QS
