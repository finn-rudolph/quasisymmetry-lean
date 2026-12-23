module

public import QS.Proofs.FlatFrontierActive
import QS.Proofs.FiniteOrderCommonLine
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! The primitive phases on the two punctured sides have the same normalized
slope, witnessed by an orbit difference of a single jet of log-strength. -/

public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar
open scoped ContDiff

variable {d : FlatCollar} {t : ℝ} {k : ℤ × ℤ}

private theorem of_phase {M N : ℤ} {b : ℝ → ℝ} (hb : HasPrimitivePhase d.B (d.X t) M N b)
    {v : ℝ × ℝ} (hv : (M : ℝ) * v.1 - N * v.2 = 0) : Invariant d t v := by
  intro u a
  unfold strengthSq
  rw [hb.2.2.2, hb.2.2.2]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination a * hv

private theorem rational_slope (d : FlatCollar) (k : ℤ × ℤ) {M N : ℤ}
    (hne : (M : ℝ) * d.zDir.1 - N * d.zDir.2 ≠ 0) :
    ∃ r : ℚ, (M : ℝ) * (d.slopeDir k r).1 - N * (d.slopeDir k r).2 = 0 := by
  refine ⟨-((M : ℚ) * k.1 - N * k.2) / ((M : ℚ) * d.N - N * d.M), ?_⟩
  simp only [slopeDir, zDir, intVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at *
  push_cast
  field_simp
  ring

private theorem uniq_aux {f : ℝ × ℝ → ℝ} {r s : ℝ} {u : ℝ × ℝ} {a : ℝ}
    (hne : f (u + a • d.zDir) ≠ f u)
    (hr : ∀ u (b : ℝ), f (u + b • d.slopeDir k r) = f u)
    (hs : ∀ u (b : ℝ), f (u + b • d.slopeDir k s) = f u) : r = s := by
  by_contra hn
  let b := a / (r-s)
  have he : b * (r-s) = a := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  have hu : u + b • d.slopeDir k r + (-b) • d.slopeDir k s = u + a • d.zDir := by
    conv_rhs => rw [← he]
    unfold slopeDir
    module
  apply hne
  rw [← hu, hs, hr]

variable (hv : d.Valid)
include hv

theorem side (ht : t ∈ d.I) (hvary : Varies d t) (k : ℤ × ℤ)
    {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J) (hJ : J ⊆ d.I)
    (hnear : ∀ ε > 0, ∃ z, 0 < |z - t| ∧ |z - t| < ε ∧ z ∈ J)
    (hvar : ∀ z ∈ J, ∃ u v, strengthSq d.B (d.X z u) ≠ strengthSq d.B (d.X z v)) :
    ∃ r : ℚ, ∀ z ∈ J, Invariant d z (d.slopeDir k r) := by
  have hX := hv.frontier.translation.family
  have hF := frameHyp_of_band hv.frontier.band
  have hX' : IsJointFamily d.V d.B d.s J d.X :=
    ⟨hX.smooth.mono (Set.prod_mono hJ subset_rfl), fun z hz => hX.chart z (hJ hz)⟩
  have hex : ∀ z ∈ J, ∃ (M N : ℤ) (b : ℝ → ℝ), HasPrimitivePhase d.B (d.X z) M N b := by
    intro z hz
    obtain ⟨u, v, huv⟩ := hvar z hz
    exact CommonLine.leaf_phase hF (hv.frontier.band.label.compact z (hJ hz))
      (hX.chart z (hJ hz)) (hv.frontier.quasisymmetric _ (hJ hz)) huv
  obtain ⟨z₀, -, -, hz₀⟩ := hnear 1 one_pos
  obtain ⟨M, N, hm⟩ := CommonLine.common_pair hF ho hc hz₀ hX' hex
  have hn : (M : ℝ) * d.zDir.1 - N * d.zDir.2 ≠ 0 := by
    intro hn
    obtain ⟨n, u, a, hne⟩ := hvary
    apply hne
    refine invariant_jets hv ht ?_ _ _ _
    intro ε hε
    obtain ⟨z, hz, hz', hzJ⟩ := hnear ε hε
    obtain ⟨b, hb⟩ := hm z hzJ
    exact ⟨z, hz, hz', of_phase hb hn⟩
  obtain ⟨r, hr⟩ := rational_slope d k hn
  refine ⟨r, fun z hz => ?_⟩
  obtain ⟨b, hb⟩ := hm z hz
  exact of_phase hb hr

omit hv in
theorem line_unique (hvary : Varies d t) {r s : ℝ}
    (hr : Line d k t r) (hs : Line d k t s) : r = s := by
  obtain ⟨n, u, a, hne⟩ := hvary
  have aux {r : ℝ} (h : Line d k t r) (v : ℝ × ℝ) (b : ℝ) :
      logJet d n t (v + b • d.slopeDir k r) = logJet d n t v := by
    have he : (fun z => logField d (d.X z (v + b • d.slopeDir k r))) =ᶠ[𝓝 t]
        (fun z => logField d (d.X z v)) := h.mono fun _ hz => congrArg Real.log (hz v b)
    exact he.iteratedDeriv_eq n
  exact uniq_aux hne (aux hr) (aux hs)

theorem local_line (ht : t ∈ d.I) (hvary : Varies d t) (k : ℤ × ℤ) :
    ∃ r : ℚ, Line d k t r := by
  obtain ⟨δ, hδ, hsub, hvar⟩ := varying_punctured hv ht hvary
  have hl : ∀ ε > 0, ∃ z, 0 < |z - t| ∧ |z - t| < ε ∧ z ∈ Ioo (t-δ) t :=
    CommonLine.close_below (I := Ioo (t-δ) (t+δ)) isOpen_Ioo
      ⟨by linarith, by linarith⟩ (fun _ hz hz' => ⟨hz.1, hz'⟩)
  have hr : ∀ ε > 0, ∃ z, 0 < |z - t| ∧ |z - t| < ε ∧ z ∈ Ioo t (t+δ) :=
    CommonLine.close_above hδ (fun _ h1 h2 => ⟨h1,h2⟩)
  have hleft : Ioo (t-δ) t ⊆ Ioo (t-δ) (t+δ) :=
    fun _ hz => ⟨hz.1, hz.2.trans (by linarith)⟩
  have hright : Ioo t (t+δ) ⊆ Ioo (t-δ) (t+δ) :=
    fun _ hz => ⟨lt_trans (by linarith) hz.1, hz.2⟩
  obtain ⟨r, h1⟩ := side hv ht hvary k isOpen_Ioo isPreconnected_Ioo (hleft.trans hsub) hl
    (fun z hz => hvar z (hleft hz) hz.2.ne)
  obtain ⟨s, h2⟩ := side hv ht hvary k isOpen_Ioo isPreconnected_Ioo (hright.trans hsub) hr
    (fun z hz => hvar z (hright hz) hz.1.ne')
  have hl' : ∀ ε > 0, ∃ z, 0 < |z - t| ∧ |z - t| < ε ∧ Invariant d z (d.slopeDir k r) := by
    intro ε hε
    obtain ⟨z, h, h', hz⟩ := hl ε hε
    exact ⟨z, h, h', h1 z hz⟩
  have hr' : ∀ ε > 0, ∃ z, 0 < |z - t| ∧ |z - t| < ε ∧ Invariant d z (d.slopeDir k s) := by
    intro ε hε
    obtain ⟨z, h, h', hz⟩ := hr ε hε
    exact ⟨z, h, h', h2 z hz⟩
  have he : (r : ℝ) = s := by
    obtain ⟨n,u,a,hne⟩ := hvary
    exact uniq_aux hne (fun u b => invariant_jets hv ht hl' u b n)
      (fun u b => invariant_jets hv ht hr' u b n)
  refine ⟨r, ?_⟩
  filter_upwards [Ioo_mem_nhds (show t - δ < t by linarith)
    (show t < t + δ by linarith)] with z hz
  rcases lt_trichotomy z t with h|heq|h
  · exact h1 _ ⟨hz.1, h⟩
  · subst z
    intro u b
    have hc (v) : ContinuousAt (fun z => strengthSq d.B (d.X z v)) t :=
      (CommonLine.contDiffOn_strength hv.frontier.band.equilibrium.field_smooth
        hv.frontier.translation.family v).continuousOn.continuousAt
          (hv.frontier.band.label.interval_open.mem_nhds ht)
    by_contra hne
    obtain ⟨ε, hε, hne'⟩ := Metric.eventually_nhds_iff.mp
      (((hc (u + b • d.slopeDir k r)).sub (hc u)).eventually_ne (sub_ne_zero.mpr hne))
    obtain ⟨z, -, hz', hi⟩ := hl' ε hε
    exact hne' (by rwa [Real.dist_eq]) (sub_eq_zero.mpr (hi u b))
  · rw [he]
    exact h2 _ ⟨h, hz.2⟩

end QS.FrontierJets
