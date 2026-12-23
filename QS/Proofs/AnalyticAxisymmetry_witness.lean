module

public import QS.Statements.AnalyticAxisymmetry_witness
import QS.Proofs.AnalyticIntervalRigidity_witness
import QS.Proofs.FillingExampleFillings
import QS.Proofs.CoreExampleRelabel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-! # The witness of the axisymmetry theorem

The varying-pressure filling with the label `h ∘ s`, where `h` is smooth
and increasing with positive derivative, but not analytic at an attained
value. The surfaces and the field are the same, so the hypotheses hold
with a label that is smooth and not analytic. -/

namespace QS

open Filter Topology FillingExample
open scoped ContDiff

/-- The levels and enclosed sets are unchanged. The second Boozer row on each old
level is divided by the positive derivative of the relabelling there. -/
private theorem relabel_varying {p₀ : ℝ} (hN : IsNestedEquilibrium U Γ varying (pressure p₀) s)
    (hQ : ∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) varying s)
    {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h) (hm : StrictMono h) (hd : ∀ t, 0 < deriv h t)
    (hz : h 0 = 0) :
    IsNestedEquilibrium U Γ varying (pressure p₀) (h ∘ s) ∧
    IsBandInterval ((h ∘ s) '' (U \ Γ)) (Set.Ioo 0 (h (1 / 4))) ∧
    ∀ t ∈ Set.Ioo 0 (h (1 / 4)), IsQuasisymmetricOn (leaf (U \ Γ) (h ∘ s) t) varying (h ∘ s) := by
  have hL := hN.label
  have hgrad (x : E3) : gradient (h ∘ s) x = deriv h (s x) • gradient s x :=
    CoreExample.gradient_comp_real ((hc.differentiable (by simp) _).hasDerivAt)
      ((contDiff_s 1).differentiable one_ne_zero x)
  have heq (t : ℝ) : leaf (U \ Γ) (h ∘ s) (h t) = leaf (U \ Γ) s t := by
    ext x
    simp only [leaf, Set.mem_ofPred, Function.comp_apply, hm.injective.eq_iff]
  have henc (t : ℝ) : inside U Γ (h ∘ s) (h t) = inside U Γ s t := by
    simp only [inside, Function.comp_apply, hm.le_iff_le]
  have hj : h '' I = Set.Ioo 0 (h (1 / 4)) := by
    rw [I, hc.continuous.image_Ioo_of_strictMono hm, hz]
  have hσ : IsFluxLabel U Γ varying (h ∘ s) := by
    refine ⟨(hc.comp (contDiff_s ∞)).contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hz ▸ hm (hL.pos x hx)
    · obtain ⟨c, hbound⟩ := hL.bounded
      exact ⟨h c, fun x hx => hm.monotone (hbound x hx)⟩
    · intro x hx
      rw [hgrad]
      exact smul_ne_zero (hd _).ne' (hL.regular x hx)
    · intro x hx
      rw [hgrad, real_inner_smul_right, hL.tangent x hx, mul_zero]
    · rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, heq]
      exact hL.compact _ ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, heq]
      exact hL.connected _ ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, henc]
      exact hL.enclosed _ ⟨x, hx, rfl⟩
    · intro ε hε
      have hh : ∀ᶠ t in 𝓝 (0 : ℝ), h t < ε :=
        hc.continuous.continuousAt.eventually (gt_mem_nhds (hz.trans_lt hε))
      obtain ⟨δ, hδ, ht⟩ := Metric.eventually_nhds_iff.mp hh
      obtain ⟨x, hx, hsmall⟩ := hL.small δ hδ
      exact ⟨x, hx, ht (by rw [Real.dist_eq, sub_zero, abs_of_pos (hL.pos x hx)]; exact hsmall)⟩
    · intro W hW hΓ
      obtain ⟨ε, hε, hshrink⟩ := hL.shrinking W hW hΓ
      exact ⟨h ε, hz ▸ hm hε, fun x hx hlt => hshrink x hx (hm.lt_iff_lt.mp hlt)⟩
  refine ⟨⟨hN.solid, hN.equilibrium, hN.nonzero, hN.axis, hσ⟩, ?_, ?_⟩
  · rw [Set.image_comp, image_s, hj]
    exact ⟨Set.Subset.rfl, isOpen_Ioo, Set.ordConnected_Ioo,
      Set.nonempty_Ioo.mpr (hz ▸ hm (by norm_num : (0 : ℝ) < 1 / 4))⟩
  · rw [← hj]
    rintro _ ⟨t, ht, rfl⟩
    rw [heq]
    obtain ⟨X, M, N, b, hX, hb⟩ := hQ t ht
    refine ⟨X, M, N, b, CoreExample.jointChart_scale (k := deriv h t) hX ?_, hb⟩
    intro x hx
    rw [hgrad, hx.2]

/-- Restrict to the vertical segment over (1,0) and apply the identity theorem. -/
private theorem nonanalytic_relabel :
    ¬ AnalyticOnNhd ℝ ((fun t : ℝ => t + expNegInvGlue (t - 1 / 8)) ∘ s) (U \ Γ) := by
  intro ha
  let L : ℝ → E3 := fun z => !₂[1, 0, 0] + z • north
  have hL : AnalyticOnNhd ℝ L (Set.Ioo 0 (1 / 2)) :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hval (z : ℝ) : s (L z) = z ^ 2 := by simp [L, s, q, north]
  have hmem : Set.MapsTo L (Set.Ioo 0 (1 / 2)) (U \ Γ) := by
    intro z hz
    have hz' := sq_mem_I hz.1 hz.2
    have h : L z ∈ leaf (U \ Γ) s (z ^ 2) := by rw [leaf_eq hz']; exact hval z
    exact h.1
  have h := ha.comp hL hmem
  have hg : AnalyticOnNhd ℝ (fun z : ℝ => z ^ 2) (Set.Ioo 0 (1 / 2)) :=
    fun _ _ => analyticAt_id.pow 2
  have h0 : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by constructor <;> norm_num
  have h1 : (3 / 8 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by constructor <;> norm_num
  have heq := h.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioo h0 (by
    have hlt : ∀ᶠ z : ℝ in 𝓝 (1 / 4), z ^ 2 < 1 / 8 :=
      (continuous_id.pow 2).continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlt] with z hz
    simp only [Function.comp_apply, hval, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz.le),
      add_zero]) h1
  norm_num [hval] at heq

public theorem AnalyticAxisymmetry_witness.proof : AnalyticAxisymmetry_witness := by
  let g : ℝ → ℝ := fun t => expNegInvGlue (t - 1 / 8)
  have hg : ContDiff ℝ ∞ g :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hgmono : Monotone g := fun _ _ h => expNegInvGlue.monotone (sub_le_sub h le_rfl)
  let h : ℝ → ℝ := fun t => t + g t
  have hc : ContDiff ℝ ∞ h := contDiff_id.add hg
  have hm : StrictMono h := fun _ _ hlt => add_lt_add_of_lt_of_le hlt (hgmono hlt.le)
  have hd (t : ℝ) : 0 < deriv h t := by
    have hd' : HasDerivAt h (1 + deriv g t) t :=
      (hasDerivAt_id' t).add ((hg.differentiable (by simp) t).hasDerivAt)
    rw [hd'.deriv]
    exact add_pos_of_pos_of_nonneg one_pos hgmono.deriv_nonneg
  intro p₀
  obtain ⟨hN, hB, _, _, hQ, hp⟩ := AnalyticIntervalRigidity_witness.proof p₀
  obtain ⟨hN', hI, hQ'⟩ := relabel_varying hN hQ hc hm hd (by norm_num [h, g])
  exact ⟨hN', hB, nonanalytic_relabel, hI, hQ', hp⟩

end QS
