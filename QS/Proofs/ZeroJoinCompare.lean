module

public import QS.Proofs.ZeroJoinEstimates
import QS.Lib.FrenetCross
import QS.Proofs.ZeroJoinFacts
import QS.Proofs.ZeroJoinLeaves
import QS.Proofs.ZeroJoinShrink
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). Comparison of orbits for the zero mode.

For `x ∈ D_ε` the rotation orbit `T_u x` stays in `D_ε`, where `|v| ≤ 3M`; it is an approximate
trajectory of `K`, and `Φ_u x` an exact one. Both stay in a fixed compact collar (the `K`-orbit
on the full leaf through `x`, by leaf continuity), where `K` is Lipschitz, so Grönwall gives
`|T_u x - Φ_u x| ≤ G · 3M` over one turn. Replacing `M` by `min(3M, β)`, with `β` a bound of
`|v|` near `S`, keeps the two points within a ball where `|Dv| ≤ η₁`, and the mean value
inequality gives `|v(T_u x) - v(Φ_u x)| ≤ η M`. Only orders 0 and 1 of the flat agreement are
used to obtain the `o(F)` estimate. -/

public section

namespace QS

open Set Metric Real Filter Topology
open scoped ContDiff NNReal

/-- A componentwise bound gives a norm bound. -/
theorem norm_le_three_mul_of_abs_le {w : E3} {M : ℝ} (h : ∀ i, |w i| ≤ M) : ‖w‖ ≤ 3 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have h2 : ‖w‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [norm_sq_eq_coords]
    have h0 := sq_le_sq' (abs_le.1 (h 0)).1 (abs_le.1 (h 0)).2
    have h1 := sq_le_sq' (abs_le.1 (h 1)).1 (abs_le.1 (h 1)).2
    have h2 := sq_le_sq' (abs_le.1 (h 2)).1 (abs_le.1 (h 2)).2
    nlinarith
  nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 3 * M), sq_nonneg (‖w‖ + 3 * M)]

/-- With zero initial gap, the Grönwall bound is linear in the error. -/
theorem gronwallBound_zero_eq_mul (L ε x : ℝ) :
    gronwallBound 0 L ε x = ε * gronwallBound 0 L 1 x := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hL]; ring

/-- For a nonnegative constant, the Grönwall bound with zero gap increases with time. -/
theorem gronwallBound_one_mono {L : ℝ} (hL : 0 ≤ L) {u w : ℝ} (huw : u ≤ w) :
    gronwallBound 0 L 1 u ≤ gronwallBound 0 L 1 w := by
  rcases hL.eq_or_lt with rfl | hpos
  · simp only [gronwallBound_K0]; linarith
  · simp only [gronwallBound_of_K_ne_0 hpos.ne', zero_mul, zero_add]
    have : exp (L * u) ≤ exp (L * w) := exp_le_exp.2 (mul_le_mul_of_nonneg_left huw hL)
    have : 0 ≤ 1 / L := by positivity
    nlinarith

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- **Orbit comparison for the zero mode.** Over one turn, `v = K - R`
takes values on the `K`-orbit `Φ_u x` and on the rotation orbit `T_u x` that differ by
`o(F_ε)`, uniformly for `x ∈ D_ε`. -/
theorem JoinSetting.orbit_comparison (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) {c : ℝ}
    (hc : ∀ x ∈ leaf V s t₀, Ψ x = c) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
        (∀ y ∈ joinSlab (leaf V s t₀) o e Ψ c r τ ε, ∀ i,
          |(K - rotationField o e) y i| ≤ M) →
        ∀ x ∈ joinSlab (leaf V s t₀) o e Ψ c r τ ε, ∀ u ∈ Icc 0 (2 * π),
          ‖(K - rotationField o e) (rotatePoint o e u x) - (K - rotationField o e) (Φ u x)‖ ≤
            η * M := by
  set S := leaf V s t₀ with hSdef
  set v := K - rotationField o e with hvdef
  have hV : IsOpen V := h.band.label.isOpen
  have hScpt : IsCompact S := h.band.label.compact t₀ h.mem
  have hSinv : ∀ x ∈ S, ∀ φ, rotatePoint o e φ x ∈ S := rotatePoint_mem_leaf h.action.action
    h.unit h.action.label_invariant (eqOn_of_matchesRotationToAllOrders h.flat)
  obtain ⟨r₀, hr₀, hr₀V, hshrink⟩ := h.joinSlab_subset hc
  -- `K` is Lipschitz on the compact collar
  have hCc : IsCompact (cthickening r₀ S) := hScpt.cthickening
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L K (cthickening r₀ S) := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hCc fun x hx => ?_
    have hK1 : ContDiffAt ℝ 1 K x :=
      (h.action.action.generator_smooth.contDiffAt (hV.mem_nhds (hr₀V hx))).of_le (by simp)
    obtain ⟨L', t, ht, hlip⟩ := hK1.exists_lipschitzOnWith
    exact ⟨L', t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  refine ⟨r₀, hr₀, fun r hr τ hτ η hη => ?_⟩
  -- constants
  set G := gronwallBound 0 (L : ℝ) 1 (2 * π) with hGdef
  have hG0 : 0 ≤ G := by
    have := gronwallBound_one_mono (L := (L : ℝ)) L.2 two_pi_pos.le
    rwa [gronwallBound_x0] at this
  set η₁ := η / (3 * G + 1) with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨U₁, hU₁o, hSU₁, hU₁V, hU₁⟩ := h.departure_small_near_leaf hη₁
  obtain ⟨ρ₂, hρ₂, hρ₂U⟩ := hScpt.exists_cthickening_subset_open hU₁o hSU₁
  set ρ := ρ₂ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set β := ρ / (3 * G + 1) with hβdef
  have hβ : 0 < β := by positivity
  obtain ⟨U₂, hU₂o, hSU₂, hU₂V, hU₂⟩ := h.departure_small_near_leaf hβ
  obtain ⟨δl, hδl, hleaf⟩ := leaves_subset_of_open h.band h.mem (isOpen_thickening (δ := r₀))
    (self_subset_thickening hr₀ S)
  have hscont : ContinuousOn s V := h.band.label.smooth.continuousOn
  set U := thickening ρ S ∩ U₂ ∩ (V ∩ s ⁻¹' ball t₀ δl) with hUdef
  have hUo : IsOpen U :=
    (isOpen_thickening.inter hU₂o).inter (hscont.isOpen_inter_preimage hV isOpen_ball)
  have hSU : S ⊆ U := fun x hx => ⟨⟨self_subset_thickening hρ S hx, hSU₂ hx⟩, hx.1, by
    simp only [mem_preimage, hx.2, mem_ball, dist_self, hδl]⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := hshrink r hr τ hτ U hUo hSU
  refine ⟨ε₁, hε₁, fun ε hε M hM x hx u hu => ?_⟩
  have hD : ∀ t, rotatePoint o e t x ∈ joinSlab S o e Ψ c r τ ε := fun t =>
    rotatePoint_mem_joinSlab h.unit hSinv hx t
  have hDU : ∀ t, rotatePoint o e t x ∈ U := fun t => hsub ε hε (hD t)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx 0)
  set M₃ := min (3 * M) β with hM₃def
  have hM₃0 : 0 ≤ M₃ := le_min (by linarith) hβ.le
  have hvT : ∀ t, ‖v (rotatePoint o e t x)‖ ≤ M₃ := fun t =>
    le_min (norm_le_three_mul_of_abs_le (hM _ (hD t))) (hU₂ _ (hDU t).1.2).1.le
  have hxV : x ∈ V := (hDU 0 |> fun h' => by rw [rotatePoint_zero] at h'; exact h'.2.1)
  have hxs : |s x - t₀| < δl := by
    have h' := hDU 0
    rw [rotatePoint_zero] at h'
    have := h'.2.2
    rwa [mem_preimage, mem_ball, Real.dist_eq] at this
  -- the `K`-orbit stays on the leaf through `x`, inside the collar
  have hgC : ∀ t, Φ t x ∈ cthickening r₀ S := by
    intro t
    have hmem : Φ t x ∈ leaf V s (s x) :=
      ⟨h.action.action.image_eq t ▸ mem_image_of_mem (Φ t) hxV, h.action.label_invariant x hxV t⟩
    exact thickening_subset_cthickening r₀ S (hleaf (s x) hxs hmem)
  have hfC : ∀ t, rotatePoint o e t x ∈ cthickening r₀ S := fun t =>
    cthickening_mono hr.2 S (hD t).1
  -- Grönwall over `[0, 2π]`
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => K)
    (s := fun _ => cthickening r₀ S) (K := L) (a := 0) (b := 2 * π)
    (f := fun t => rotatePoint o e t x) (f' := fun t => rotationField o e (rotatePoint o e t x))
    (g := fun t => Φ t x) (g' := fun t => K (Φ t x)) (εf := M₃) (εg := 0) (δ := 0)
    (fun _ _ => hL)
    (continuous_rotatePoint_angle o e x).continuousOn
    (fun t _ => (hasDerivAt_rotatePoint h.unit x t).hasDerivWithinAt)
    (fun t _ => by
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      exact hvT t)
    (fun t _ => hfC t)
    (continuous_iff_continuousAt.2 fun t =>
      (h.action.action.velocity x hxV t).continuousAt).continuousOn
    (fun t _ => (h.action.action.velocity x hxV t).hasDerivWithinAt)
    (fun t _ => by simp)
    (fun t _ => hgC t)
    (by simp [rotatePoint_zero, h.action.action.zero x hxV])
    u hu
  rw [add_zero, sub_zero, gronwallBound_zero_eq_mul] at hgr
  have hdist : dist (rotatePoint o e u x) (Φ u x) ≤ M₃ * G :=
    hgr.trans (mul_le_mul_of_nonneg_left (gronwallBound_one_mono L.2 hu.2) hM₃0)
  have hρlt : M₃ * G < ρ := by
    have h1 : M₃ * G ≤ β * G := mul_le_mul_of_nonneg_right (min_le_right _ _) hG0
    have h2 : β * G < ρ := by
      rw [hβdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- mean value inequality on a ball around `T_u x`
  set y := rotatePoint o e u x
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 (hDU u).1.1
  have hball : ball y ρ ⊆ U₁ := fun w hw =>
    hρ₂U (thickening_subset_cthickening ρ₂ S (mem_thickening_iff.2 ⟨z, hz, by
      have := dist_triangle w y z
      rw [mem_ball] at hw
      linarith⟩))
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := v) (C := η₁)
    (fun w hw => (h.contDiffOn_departure.contDiffAt
      (hV.mem_nhds (hU₁V (hball hw)))).differentiableAt (by simp))
    (fun w hw => (hU₁ w (hball hw)).2.le) (convex_ball y ρ)
    (show Φ u x ∈ ball y ρ by rw [mem_ball, dist_comm]; exact hdist.trans_lt hρlt)
    (mem_ball_self hρ)
  calc ‖v y - v (Φ u x)‖ ≤ η₁ * ‖y - Φ u x‖ := hmv
    _ ≤ η₁ * (M₃ * G) := by
      rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hdist hη₁.le
    _ ≤ η₁ * (3 * M * G) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hG0) hη₁.le
    _ = η * M * (3 * G / (3 * G + 1)) := by rw [hη₁def]; field_simp
    _ ≤ η * M * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
    _ = η * M := mul_one _

end QS
