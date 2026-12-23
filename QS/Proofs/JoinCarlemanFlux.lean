module

public import QS.Proofs.JoinCarlemanTrack
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
/-! Exact weighted divergence identities can be combined with signed multipliers.
No positivity of the coefficients is required until estimates are taken. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


def Flux (r φ : Scalar) (o : E3) (F : ℝ → Scalar) : Prop :=
  ∃ V : ℝ → Field, Safe r o V ∧
    ∀ᶠ x in 𝓝 o, ∀ s, F s x = wd φ s (V s) x

variable {W : Set E3} {o x : E3} {r φ u : Scalar} {F G : ℝ → Scalar} {V : Field}

theorem Flux.of_fixed (hW : IsOpen W) (ho : o ∈ W) (hV : ContDiffOn ℝ ∞ V W)
    (hv : Vanishes r o V) (he : ∀ x ∈ W, ∀ s, F s x = wd φ s V x) :
    Flux r φ o F := by
  refine ⟨fun _ => V, ⟨?_, ?_, ?_⟩, eventually_of_mem (hW.mem_nhds ho) he⟩
  · exact (hV.continuousOn.continuousAt (hW.mem_nhds ho)).comp'
      (f := Prod.snd) (x := ((0 : ℝ), o)) continuousAt_snd
  · filter_upwards [hW.mem_nhds ho] with y hy s
    exact (hV.contDiffAt (hW.mem_nhds hy)).of_le (by simp)
  · filter_upwards [hv] with y hy h _
    exact hy h

theorem Flux.add (h : Flux r φ o F) (k : Flux r φ o G) :
    Flux r φ o (fun s x => F s x + G s x) := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨Z, hZ, k⟩ := k
  refine ⟨_, hV.add hZ, ?_⟩
  filter_upwards [h, k, hV.smooth, hZ.smooth] with y hy ky hv hz s
  rw [wd_add ((hv s).differentiableAt (by simp)) ((hz s).differentiableAt (by simp)), hy, ky]

theorem Flux.scale (h : Flux r φ o F) (a : ℝ → ℝ) (ha : ContinuousAt a 0) :
    Flux r φ o (fun s x => a s * F s x) := by
  obtain ⟨V, hV, h⟩ := h
  refine ⟨_, hV.scale ha, ?_⟩
  filter_upwards [h, hV.smooth] with y hy hv s
  rw [wd_scale ((hv s).differentiableAt (by simp)), hy]

theorem Flux.gain (h : Flux r φ o F)
    (hle : ∀ᶠ p : ℝ × E3 in 𝓝 (0, o), 0 < p.1 → G p.1 p.2 ≤ F p.1 p.2) :
    Gain r φ o G := by
  obtain ⟨V, hV, h⟩ := h
  refine ⟨V, hV, ?_⟩
  filter_upwards [hle, continuousAt_snd.eventually h] with p hp h' hs
  exact (hp hs).trans_eq (h' p.1)

theorem Vanishes.grad (hv : Vanishes r o u) (hr : ContDiffOn ℝ ∞ r W)
    (hW : IsOpen W) (ho : o ∈ W) : Vanishes r o (gradient u) := by
  filter_upwards [hv.deriv_zero hr hW ho] with y hy h
  ext i
  rw [gradient_apply, hy h]
  rfl

theorem symm_hess (hu : ContDiffAt ℝ 2 u x) (v w : E3) :
    inner ℝ (fderiv ℝ (gradient u) x v) w = inner ℝ (fderiv ℝ (gradient u) x w) v := by
  apply sub_eq_zero.1
  rw [inner_fderiv_sub_inner_fderiv, curl_gradient_eq_zero hu, cross_zero_left, inner_zero_left]

theorem wd_smul {a : Scalar} (ha : DifferentiableAt ℝ a x)
    (hV : DifferentiableAt ℝ V x) (φ : Scalar) (s : ℝ) :
    wd φ s (fun y => a y • V y) x = s * (along V a x + a x * divergence V x) +
      2 * a x * inner ℝ (gradient φ x) (V x) := by
  rw [wd, divergence_smul ha hV, map_smul, smul_eq_mul, fderiv_eq_inner_gradient φ]
  unfold along
  ring

theorem grad_inner (u : Scalar) (x : E3) (v : E3) :
    inner ℝ (gradient u x) v = fderiv ℝ u x v := (fderiv_eq_inner_gradient ..).symm

end QS.JoinCarleman
