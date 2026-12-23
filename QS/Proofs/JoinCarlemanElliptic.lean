module

public import QS.Proofs.JoinCarlemanRellich
public import QS.Proofs.JoinCarlemanHessian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! The elliptic Carleman estimate. Its hypotheses are local and quantitative.
The constant K bounds the negative part of the Hessian, M bounds |∇φ|².
Only the Hessian along ∇φ must be large. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


variable {W : Set E3} {o : E3} {r φ u : Scalar} {M K A : ℝ}

def target (A M K : ℝ) := 2 * K * M + 2 * (A + 2 * K + 2) * M + 1

private theorem norm_aux (s a : ℝ) (w g : E3) :
    ‖s • w + a • g‖ ^ 2 ≤ 2 * (s ^ 2 * ‖w‖ ^ 2 + a ^ 2 * ‖g‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (s • w) (a • g)) 2
  refine h.trans ?_
  rw [norm_smul, norm_smul]
  have e₁ : (‖s‖ * ‖w‖) ^ 2 = s ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]
  have e₂ : (‖a‖ * ‖g‖) ^ 2 = a ^ 2 * ‖g‖ ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← e₁, ← e₂]
  linarith only [sq_nonneg (‖s‖ * ‖w‖ - ‖a‖ * ‖g‖)]

private theorem squares_ge {s c d G W a D f h hG : ℝ} (hs : 0 < s) (hW : 0 ≤ W)
    (hA : 0 < A) (hK : 0 ≤ K) (hg : 0 ≤ G) (hm : G ≤ M)
    (h₁ : A + 2 * K ≤ c - d/2) (h₂ : c - d/2 ≤ A + 2 * K + 2)
    (hc : s * c ^ 2 ≤ 1)
    (hh : -(2 * K * (s ^ 2 * W + a ^ 2 * G)) ≤ h)
    (hhG : target A M K ≤ hG) :
    A * s ^ 3 * W - s ^ 4 * D ^ 2 ≤ squares s c a D f G W d h hG := by
  have h₃ : 2 * K * G + 2 * (c - d/2) * G + s * c ^ 2 ≤ hG := by
    unfold target at hhG
    linear_combination 2 * G * h₂ + (2 * K + 2 * (A + 2 * K + 2)) * hm + hc + hhG
  have h₄ : A * s ^ 2 * W ≤ h + hG * a ^ 2 +
      (c - d / 2) * (s ^ 2 * W - 2 * G * a ^ 2) - s * c ^ 2 * a ^ 2 := by
    linear_combination hh + a ^ 2 * h₃ + s ^ 2 * W * h₁
  unfold squares
  have ht : 0 ≤ A * s ^ 3 * W := by positivity
  linear_combination 4 * s * h₄ + 3 * ht +
    sq_nonneg (s ^ 2 * D + 2 * (s * f + G * a) + 2 * s * c * a) +
    4 * sq_nonneg (s * f + G * a)

private theorem correction (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (A K : ℝ) : ∃ c : ℝ, ∀ᶠ p : ℝ × E3 in 𝓝 (0, o),
      A + 2 * K ≤ c - lap φ p.2 / 2 ∧ c - lap φ p.2 / 2 ≤ A + 2 * K + 2 ∧
      p.1 * c ^ 2 ≤ 1 := by
  let c := lap φ o / 2 + A + 2 * K + 1
  refine ⟨c, ?_⟩
  have hd : ContinuousAt (lap φ) o :=
    (smooth_div hW (contDiffOn_gradient hφ hW)).continuousOn.continuousAt (hW.mem_nhds ho)
  have h : ContinuousAt (fun y => c - lap φ y / 2) o :=
    continuousAt_const.sub (hd.div_const _)
  have h₁ : ∀ᶠ y in 𝓝 o, A + 2 * K < c - lap φ y / 2 :=
    h.eventually (lt_mem_nhds (by dsimp [c]; linarith))
  have h₂ : ∀ᶠ y in 𝓝 o, c - lap φ y / 2 < A + 2 * K + 2 :=
    h.eventually (gt_mem_nhds (by dsimp [c]; linarith))
  have h₃ : ∀ᶠ s : ℝ in 𝓝 0, s * c ^ 2 < 1 :=
    (show ContinuousAt (fun s => s * c ^ 2) 0 by fun_prop).eventually (gt_mem_nhds (by simp))
  filter_upwards [continuousAt_snd.eventually h₁, continuousAt_snd.eventually h₂,
    continuousAt_fst.eventually h₃] with p hp hq hr
  exact ⟨hp.le, hq.le, hr.le⟩

/-- The first derivative estimate with freely prescribed large constant A. -/
theorem gradient_gain (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hu : ContDiffOn ℝ ∞ u W) (hr : ContDiffOn ℝ ∞ r W) (hv : Vanishes r o u)
    (hA : 0 < A) (hK : 0 ≤ K)
    (hm : ∀ᶠ x in 𝓝 o, ‖gradient φ x‖ ^ 2 ≤ M)
    (hh : ∀ᶠ x in 𝓝 o, ∀ v, -(K * ‖v‖ ^ 2) ≤ Hess φ x v v)
    (hhG : ∀ᶠ x in 𝓝 o, target A M K ≤ Hess φ x (gradient φ x) (gradient φ x)) :
    Gain r φ o (fun s x => A * s ^ 3 * ‖gradient u x‖ ^ 2 - s ^ 4 * lap u x ^ 2) := by
  obtain ⟨c, hc⟩ := correction hW ho hφ A K
  apply (squares_flux hW ho hφ hu hr hv c).gain
  filter_upwards [hc, continuousAt_snd.eventually hm, continuousAt_snd.eventually hh,
    continuousAt_snd.eventually hhG] with p ht hM h hG hs
  apply squares_ge hs (sq_nonneg _) hA hK (sq_nonneg _) hM ht.1 ht.2.1 ht.2.2 _ hG
  refine le_trans ?_ (h _)
  apply neg_le_neg
  rw [mul_assoc (2 : ℝ) K, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_aux _ _ _ _) hK

def gradTarget (A M : ℝ) := 2 * A * (6 * M + 1)

private theorem combine {s G H D : ℝ} (hA : 0 < A) (hs : 0 < s) (hG : 0 ≤ G)
    (h₁ : s ^ 2 ≤ 1) (h₂ : 4 * A * s ≤ 1/2) (M : ℝ) :
    A * s ^ 5 * (G + H) - s ^ 4 * D ^ 2 ≤
      1/2 * (gradTarget A M * s ^ 3 * G - s ^ 4 * D ^ 2) +
      A * s ^ 3 * (s ^ 2 * H - (4 * s ^ 2 * D ^ 2 + 6 * M * G)) := by
  unfold gradTarget
  linear_combination A * s ^ 3 * G * h₁ + s ^ 4 * D ^ 2 * h₂

/-- The elliptic Carleman estimate in squared form, before the final integration.
Only gradient and Hessian terms are needed in the direct transport formulation. -/
theorem elliptic_gain (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hu : ContDiffOn ℝ ∞ u W) (hr : ContDiffOn ℝ ∞ r W) (hv : Vanishes r o u)
    (hA : 0 < A) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hm : ∀ᶠ x in 𝓝 o, ‖gradient φ x‖ ^ 2 ≤ M)
    (hh : ∀ᶠ x in 𝓝 o, ∀ v, -(K * ‖v‖ ^ 2) ≤ Hess φ x v v)
    (hhG : ∀ᶠ x in 𝓝 o, target (gradTarget A M) M K ≤
      Hess φ x (gradient φ x) (gradient φ x)) :
    Gain r φ o (fun s x => A * s ^ 5 * energy u x - s ^ 4 * lap u x ^ 2) := by
  have ht : 0 < gradTarget A M := by unfold gradTarget; positivity
  have a := (gradient_gain hW ho hφ hu hr hv ht hK hm hh hhG).scale (fun _ => 1/2)
    continuousAt_const (fun _ _ => by norm_num)
  have b := (hessian_gain hW ho hu hr hv hm).scale (fun s => A * s ^ 3)
    (by fun_prop) (fun _ hs => by positivity)
  apply (a.add b).mono
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, s ^ 2 < 1 :=
    (show ContinuousAt (fun s : ℝ => s ^ 2) 0 by fun_prop).eventually (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ s : ℝ in 𝓝 0, 4 * A * s < 1/2 :=
    (show ContinuousAt (fun s : ℝ => 4 * A * s) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [continuousAt_fst.eventually h₁, continuousAt_fst.eventually h₂]
    with p hp hq hs
  exact combine hA hs (sq_nonneg _) hp.le hq.le M

end QS.JoinCarleman
