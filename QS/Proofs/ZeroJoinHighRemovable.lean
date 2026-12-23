module

public import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness

/-! A quotient of analytic functions on the line with analytic derivative
off its denominator zeros has only removable singularities. A pole would
give its derivative a strictly negative meromorphic order. -/

public section

namespace QS.Meridian.High

open Set Filter Topology

theorem removable {n d a : ℝ → ℝ} (hn : ∀ t, AnalyticAt ℝ n t)
    (hd : ∀ t, AnalyticAt ℝ d t) (ha : ∀ t, AnalyticAt ℝ a t)
    (h₀ : d 0 ≠ 0) (h : ∀ t, d t ≠ 0 → deriv (n/d) t = a t) :
    ∃ g : ℝ → ℝ, (∀ t, HasDerivAt g (a t) t) ∧ ∀ t, d t ≠ 0 → g t = (n/d) t := by
  let f := n/d
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun t _ => (hn t).meromorphicAt.div (hd t).meromorphicAt
  have hg (t) : g =ᶠ[𝓝[≠] t] f := hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ t)
  have he (t) : deriv g =ᶠ[𝓝[≠] t] a := by
    refine (hg t).nhdsNE_deriv.trans ?_
    have hd' : ∀ᶠ r in 𝓝[≠] t, d r ≠ 0 := by
      rcases (hd t).eventually_eq_zero_or_eventually_ne_zero with hz|hz
      · have han : AnalyticOnNhd ℝ d univ := fun x _ => hd x
        have he : d = fun _ => 0 := han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz
        exact (h₀ (congrFun he 0)).elim
      · exact hz
    exact hd'.mono h
  have han (t) : AnalyticAt ℝ g t := by
    have hm : MeromorphicNFAt g t := meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ t)
    apply hm.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_contra! hneg
    have htop : meromorphicOrderAt g t ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hneg le_top)
    lift meromorphicOrderAt g t to ℤ using htop with k hk
    have hk' : k < 0 := by exact_mod_cast hneg
    have eq := meromorphicOrderAt_deriv_eq_sub_one
      (show (k:ℝ) ≠ 0 by exact_mod_cast hk'.ne) hk.symm
    rw [meromorphicOrderAt_congr (he t)] at eq
    have hle := (ha t).meromorphicOrderAt_nonneg
    rw [eq] at hle
    have : 0 ≤ k-1 := by exact_mod_cast hle
    omega
  refine ⟨g,fun t => ?_,fun t ht => ?_⟩
  · have eq : deriv g t = a t :=
      tendsto_nhds_unique ((han t).deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((ha t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he t).symm)
    rw [← eq]
    exact (han t).differentiableAt.hasDerivAt
  · exact tendsto_nhds_unique ((han t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((((hn t).div (hd t) ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hg t).symm)

end QS.Meridian.High
