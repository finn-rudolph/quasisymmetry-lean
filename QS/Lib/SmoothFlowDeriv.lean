module

public import QS.Lib.SmoothFlowBasic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! The variational equation (general ODE theory).

Let `ψ` be a continuous flow of a `C¹` field `W` on `(a, b) × N` (`IsFlow`), and let `M` solve
the variational equation `∂τ M = DW(ψ) ∘ M`, `M(0, x) = 1`, along each trajectory. Then

* `hasFDerivAt_flow_snd`: `M (τ, x)` is the derivative of `x ↦ ψ (τ, x)` (Grönwall's
  inequality for approximate trajectories, with a uniform first-order Taylor bound of `W` near
  the compact trajectory);
* `hasFDerivAt_flow`: if moreover `M` is continuous, `ψ` is differentiable in `(τ, x)` with
  derivative `(s, v) ↦ s • W (ψ (τ, x)) + M (τ, x) v` (`hasStrictFDerivAt_uncurry_coprod`). -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric Filter Asymptotics
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gronwallBound_zero_eq (K e x : ℝ) :
    gronwallBound 0 K e x = e * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- The variational equation along a flow (hypothesis format). -/
def IsVariation (W : E → E) (ψ : ℝ × E → E) (M : ℝ × E → E →L[ℝ] E) (a b : ℝ) (N : Set E) :
    Prop :=
  ∀ x ∈ N, M (0, x) = 1 ∧ ∀ τ ∈ Ioo a b,
    HasDerivAt (fun τ => M (τ, x)) ((fderiv ℝ W (ψ (τ, x))).comp (M (τ, x))) τ

/-- Forward times. -/
theorem hasFDerivAt_flow_snd_of_nonneg [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : E → E} (hW : ContDiffOn ℝ 1 W Ω) {ψ : ℝ × E → E} {M : ℝ × E → E →L[ℝ] E} {a b : ℝ}
    {N : Set E} (hN : IsOpen N) (ha : a < 0) (hψ : IsFlow W Ω ψ a b N)
    (hM : IsVariation W ψ M a b N) (hcont : ContinuousOn ψ (Ioo a b ×ˢ N)) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (h0 : 0 ≤ t₁) {x₁ : E} (hx₁ : x₁ ∈ N) :
    HasFDerivAt (fun x => ψ (t₁, x)) (M (t₁, x₁)) x₁ := by
  have hIcc : Icc 0 t₁ ⊆ Ioo a b := fun τ hτ => ⟨ha.trans_le hτ.1, hτ.2.trans_lt ht₁.2⟩
  have hγ : ∀ τ ∈ Icc 0 t₁, HasDerivAt (fun τ => ψ (τ, x₁)) (W (ψ (τ, x₁))) τ := fun τ hτ =>
    ((hψ x₁ hx₁).2 τ (hIcc hτ)).2
  have hγc : ContinuousOn (fun τ => ψ (τ, x₁)) (Icc 0 t₁) := fun τ hτ =>
    (hγ τ hτ).continuousAt.continuousWithinAt
  set C₀ := (fun τ => ψ (τ, x₁)) '' Icc 0 t₁ with hC₀def
  have hC₀ : IsCompact C₀ := isCompact_Icc.image_of_continuousOn hγc
  have hC₀Ω : C₀ ⊆ Ω := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact ((hψ x₁ hx₁).2 τ (hIcc hτ)).1
  obtain ⟨ρ, hρ, hρΩ⟩ := hC₀.exists_cthickening_subset_open hΩ hC₀Ω
  set K := cthickening ρ C₀ with hKdef
  have hK : IsCompact K := hC₀.cthickening
  have hWat : ∀ x ∈ Ω, ContDiffAt ℝ 1 W x := fun x hx => hW.contDiffAt (hΩ.mem_nhds hx)
  obtain ⟨Lw, hLw⟩ := exists_lipschitzOnWith_of_compact hWat hK hρΩ
  have hDWc : ContinuousOn (fderiv ℝ W) Ω := hW.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hUC := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hDWc.mono hρΩ))
  have hMd : ∀ τ ∈ Icc 0 t₁, HasDerivAt (fun τ => M (τ, x₁))
      ((fderiv ℝ W (ψ (τ, x₁))).comp (M (τ, x₁))) τ := fun τ hτ => (hM x₁ hx₁).2 τ (hIcc hτ)
  have hMc : ContinuousOn (fun τ => M (τ, x₁)) (Icc 0 t₁) := fun τ hτ =>
    (hMd τ hτ).continuousAt.continuousWithinAt
  obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hMc
  have hCM0 : 0 ≤ CM := (norm_nonneg _).trans (hCM 0 ⟨le_rfl, h0⟩)
  -- the trajectories from nearby points stay uniformly close on `[0, t₁]`
  have hclose : ∀ᶠ x in 𝓝 x₁, ∀ τ ∈ Icc 0 t₁, dist (ψ (τ, x)) (ψ (τ, x₁)) < ρ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro τ hτ
    have hU : (τ, x₁) ∈ Ioo a b ×ˢ N := ⟨hIcc hτ, hx₁⟩
    have hca : ContinuousAt ψ (τ, x₁) := hcont.continuousAt ((isOpen_Ioo.prod hN).mem_nhds hU)
    have h1 : ContinuousAt (fun z : E × ℝ => ψ (z.2, z.1)) (x₁, τ) :=
      hca.comp_of_eq continuous_swap.continuousAt rfl
    have h2 : ContinuousAt (fun z : E × ℝ => ψ (z.2, x₁)) (x₁, τ) :=
      hca.comp_of_eq (continuous_snd.prodMk continuous_const).continuousAt rfl
    exact (h1.dist h2).eventually_lt continuousAt_const (by simpa using hρ)
  -- uniform first-order Taylor bound of `W` along the trajectory
  have hkey : ∀ ε' > 0, ∃ η > 0, ∀ τ ∈ Icc 0 t₁, ∀ k : E, ‖k‖ < min η ρ →
      ‖W (ψ (τ, x₁) + k) - W (ψ (τ, x₁)) - fderiv ℝ W (ψ (τ, x₁)) k‖ ≤ ε' * ‖k‖ := by
    intro ε' hε'
    obtain ⟨η, hη, hUCη⟩ := hUC ε' hε'
    refine ⟨η, hη, fun τ hτ k hk => ?_⟩
    have hyC : ψ (τ, x₁) ∈ C₀ := ⟨τ, hτ, rfl⟩
    have hball : closedBall (ψ (τ, x₁)) ‖k‖ ⊆ K :=
      (closedBall_subset_closedBall (hk.le.trans (min_le_right _ _))).trans
        (closedBall_subset_cthickening hyC ρ)
    have hy : ψ (τ, x₁) ∈ closedBall (ψ (τ, x₁)) ‖k‖ := mem_closedBall_self (norm_nonneg _)
    have hyk : ψ (τ, x₁) + k ∈ closedBall (ψ (τ, x₁)) ‖k‖ := by
      simp [mem_closedBall, dist_eq_norm]
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := W) (f' := fderiv ℝ W)
      (φ := fderiv ℝ W (ψ (τ, x₁))) (s := closedBall (ψ (τ, x₁)) ‖k‖) (C := ε')
      (fun z hz => ((hWat z (hρΩ (hball hz))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by
        have h := hUCη z (hball hz) _ (hball hy)
          (lt_of_le_of_lt (mem_closedBall.mp hz) (hk.trans_le (min_le_left _ _)))
        rw [dist_eq_norm] at h
        exact h.le)
      (convex_closedBall _ _) hy hyk
    simpa using this
  have hT : Tendsto (fun h : E => x₁ + h) (𝓝 0) (𝓝 x₁) := by
    simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : E)))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set G := gronwallBound 0 Lw 1 t₁ with hGdef
  have hG : 0 ≤ G := by
    have := gronwallBound_mono (δ := 0) (K := Lw) (ε := 1) le_rfl zero_le_one Lw.2 h0
    simpa [G, gronwallBound_x0] using this
  set ε' := c / ((CM + 1) * (G + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨η, hη, hTay⟩ := hkey ε' hε'
  have hsmall : ∀ᶠ h in 𝓝 (0 : E), (CM + 1) * ‖h‖ < min η ρ := by
    have : ContinuousAt (fun h : E => (CM + 1) * ‖h‖) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp [hη, hρ])
  filter_upwards [hT.eventually hclose, hT.eventually (hN.mem_nhds hx₁), hsmall] with h hcl hN' hsm
  show ‖ψ (t₁, x₁ + h) - ψ (t₁, x₁) - M (t₁, x₁) h‖ ≤ c * ‖h‖
  have hf : ∀ τ ∈ Icc 0 t₁, HasDerivAt (fun τ => ψ (τ, x₁ + h)) (W (ψ (τ, x₁ + h))) τ :=
    fun τ hτ => ((hψ _ hN').2 τ (hIcc hτ)).2
  have hMh' : ∀ τ ∈ Icc 0 t₁, HasDerivAt (fun τ => M (τ, x₁) h)
      ((fderiv ℝ W (ψ (τ, x₁))) (M (τ, x₁) h)) τ := by
    intro τ hτ
    have := (hMd τ hτ).clm_apply (hasDerivAt_const τ h)
    simpa using this
  have hMh : ∀ τ ∈ Icc 0 t₁, ‖M (τ, x₁) h‖ < min η ρ := fun τ hτ =>
    lt_of_le_of_lt ((M (τ, x₁)).le_of_opNorm_le (hCM τ hτ) h)
      (lt_of_le_of_lt (by nlinarith [norm_nonneg h]) hsm)
  have hMh2 : ∀ τ ∈ Icc 0 t₁, ‖M (τ, x₁) h‖ ≤ CM * ‖h‖ := fun τ hτ =>
    (M (τ, x₁)).le_of_opNorm_le (hCM τ hτ) h
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => W) (s := fun _ => K)
    (K := Lw) (f := fun τ => ψ (τ, x₁ + h)) (g := fun τ => ψ (τ, x₁) + M (τ, x₁) h)
    (f' := fun τ => W (ψ (τ, x₁ + h)))
    (g' := fun τ => W (ψ (τ, x₁)) + fderiv ℝ W (ψ (τ, x₁)) (M (τ, x₁) h))
    (εf := 0) (εg := ε' * (CM * ‖h‖)) (δ := 0) (a := 0) (b := t₁)
    (fun _ _ => hLw)
    (fun τ hτ => (hf τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hf τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (fun τ hτ => by simp)
    (fun τ hτ => mem_cthickening_of_dist_le _ _ _ _ ⟨τ, Ico_subset_Icc_self hτ, rfl⟩
      (hcl τ (Ico_subset_Icc_self hτ)).le)
    (fun τ hτ => ((hγ τ hτ).add (hMh' τ hτ)).continuousAt.continuousWithinAt)
    (fun τ hτ => ((hγ τ (Ico_subset_Icc_self hτ)).add
      (hMh' τ (Ico_subset_Icc_self hτ))).hasDerivWithinAt)
    (fun τ hτ => by
      have hτ' := Ico_subset_Icc_self hτ
      rw [dist_eq_norm, ← norm_neg]
      calc ‖-(W (ψ (τ, x₁)) + fderiv ℝ W (ψ (τ, x₁)) (M (τ, x₁) h)
              - W (ψ (τ, x₁) + M (τ, x₁) h))‖
          = ‖W (ψ (τ, x₁) + M (τ, x₁) h) - W (ψ (τ, x₁))
              - fderiv ℝ W (ψ (τ, x₁)) (M (τ, x₁) h)‖ := by congr 1; abel
        _ ≤ ε' * ‖M (τ, x₁) h‖ := hTay τ hτ' _ (hMh τ hτ')
        _ ≤ ε' * (CM * ‖h‖) := by gcongr; exact hMh2 τ hτ')
    (fun τ hτ => mem_cthickening_of_dist_le _ _ _ _ ⟨τ, Ico_subset_Icc_self hτ, rfl⟩ (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (hMh τ (Ico_subset_Icc_self hτ)).le.trans (min_le_right _ _)))
    (by simp [(hψ _ hN').1, (hψ x₁ hx₁).1, (hM x₁ hx₁).1])
    t₁ ⟨h0, le_rfl⟩
  rw [dist_eq_norm, zero_add, sub_zero, gronwallBound_zero_eq] at hgr
  have hc' : ε' * CM * G ≤ c := by
    have h1 : c = ε' * ((CM + 1) * (G + 1)) := by
      rw [hε'def]; field_simp
    rw [h1]
    have h2 : CM * G ≤ (CM + 1) * (G + 1) := by nlinarith
    nlinarith
  calc ‖ψ (t₁, x₁ + h) - ψ (t₁, x₁) - M (t₁, x₁) h‖
      = ‖ψ (t₁, x₁ + h) - (ψ (t₁, x₁) + M (t₁, x₁) h)‖ := by rw [sub_sub]
    _ ≤ ε' * (CM * ‖h‖) * G := hgr
    _ = (ε' * CM * G) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hc' (norm_nonneg h)

/-- **Variational equation**: the solution `M` of `∂τ M = DW(ψ) ∘ M`, `M(0, x) = 1`, is the
derivative of the flow in the initial point. -/
theorem hasFDerivAt_flow_snd [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : E → E} (hW : ContDiffOn ℝ 1 W Ω) {ψ : ℝ × E → E} {M : ℝ × E → E →L[ℝ] E} {a b : ℝ}
    {N : Set E} (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) (hψ : IsFlow W Ω ψ a b N)
    (hM : IsVariation W ψ M a b N) (hcont : ContinuousOn ψ (Ioo a b ×ˢ N)) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) {x₁ : E} (hx₁ : x₁ ∈ N) :
    HasFDerivAt (fun x => ψ (t₁, x)) (M (t₁, x₁)) x₁ := by
  rcases le_or_gt 0 t₁ with h0 | h0
  · exact hasFDerivAt_flow_snd_of_nonneg hΩ hW hN hab.1 hψ hM hcont ht₁ h0 hx₁
  · have hrev := hasFDerivAt_flow_snd_of_nonneg (W := -W) (ψ := fun q => ψ (-q.1, q.2))
      (M := fun q => M (-q.1, q.2)) (a := -b) (b := -a) hΩ hW.neg hN (by linarith [hab.2])
      hψ.neg_time ?_ ?_ (t₁ := -t₁) ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith) hx₁
    · simpa using hrev
    · intro x hx
      refine ⟨by simpa using (hM x hx).1, fun τ hτ => ?_⟩
      have hτ' : -τ ∈ Ioo a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have := ((hM x hx).2 (-τ) hτ').scomp τ (hasDerivAt_neg τ)
      rw [fderiv_neg]
      simpa [Function.comp_def] using this
    · refine hcont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn ?_
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      exact ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hx⟩

/-- The derivative of the flow in time and initial point together. -/
theorem hasFDerivAt_flow [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : E → E} (hW : ContDiffOn ℝ 1 W Ω) {ψ : ℝ × E → E} {M : ℝ × E → E →L[ℝ] E} {a b : ℝ}
    {N : Set E} (hN : IsOpen N) (hab : (0 : ℝ) ∈ Ioo a b) (hψ : IsFlow W Ω ψ a b N)
    (hM : IsVariation W ψ M a b N) (hcont : ContinuousOn ψ (Ioo a b ×ˢ N))
    (hMc : ContinuousOn M (Ioo a b ×ˢ N)) {q : ℝ × E} (hq : q ∈ Ioo a b ×ˢ N) :
    HasFDerivAt ψ (((1 : ℝ →L[ℝ] ℝ).smulRight (W (ψ q))).coprod (M q)) q := by
  have hU : IsOpen (Ioo a b ×ˢ N) := isOpen_Ioo.prod hN
  have hev : ∀ᶠ v in 𝓝 q, v ∈ Ioo a b ×ˢ N := hU.mem_nhds hq
  have hWψ : ContDiffOn ℝ 0 (fun v => W (ψ v)) (Ioo a b ×ˢ N) := by
    rw [contDiffOn_zero]
    exact hW.continuousOn.comp hcont (fun v hv => ((hψ v.2 hv.2).2 v.1 hv.1).1)
  have h1 : ContDiffOn ℝ 0 (fun v => (1 : ℝ →L[ℝ] ℝ).smulRight (W (ψ v))) (Ioo a b ×ˢ N) :=
    contDiffOn_const.smulRight hWψ
  have hstrict := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q) (f := fun t x => ψ (t, x))
    (f₁ := fun t x => (1 : ℝ →L[ℝ] ℝ).smulRight (W (ψ (t, x)))) (f₂ := fun t x => M (t, x))
    (hev.mono fun v hv => ((hψ v.2 hv.2).2 v.1 hv.1).2.hasFDerivAt)
    (hev.mono fun v hv => hasFDerivAt_flow_snd hΩ hW hN hab hψ hM hcont hv.1 hv.2)
    ((contDiffOn_zero.mp h1).continuousAt (hU.mem_nhds hq))
    (hMc.continuousAt (hU.mem_nhds hq))
  exact hstrict.hasFDerivAt

end QS.SmoothFlow
