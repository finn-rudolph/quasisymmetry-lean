module

public import QS.Proofs.JoinCarlemanFlux
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! Hessian estimate. The flux D²u ∇u − Δu ∇u trades the Hessian square for
the Laplacian square, with a first-order cost from the weight. -/

public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


variable {W : Set E3} {o x : E3} {r φ u : Scalar}

private theorem comm_grad (hu : ContDiffAt ℝ 2 u x) :
    comm (gradient u) (gradient u) x = hessSq u x := by
  have h (i : Fin 3) :
      along (col (gradient u) i) (gradient u) x i = ‖col (gradient u) i x‖ ^ 2 := by
    have h' := symm_hess hu (col (gradient u) i x) (e i)
    rw [show fderiv ℝ (gradient u) x (e i) = col (gradient u) i x from rfl,
      real_inner_self_eq_norm_sq] at h'
    simpa only [along, e, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using h'
  simp only [comm, h, hessSq, Fin.sum_univ_three]

private theorem hess_apply (hu : ContDiffAt ℝ 2 u x) (v : E3) :
    ‖fderiv ℝ (gradient u) x v‖ ^ 2 ≤ hessSq u x * ‖v‖ ^ 2 := by
  have h (i : Fin 3) :
      (fderiv ℝ (gradient u) x v i) ^ 2 ≤ ‖col (gradient u) i x‖ ^ 2 * ‖v‖ ^ 2 := by
    have h' := symm_hess hu v (e i)
    have a := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (fderiv ℝ (gradient u) x (e i)) v) 2
    rw [← h', sq_abs, mul_pow] at a
    simpa only [col, e, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using a
  rw [norm_sq_eq_sum3, hessSq, Fin.sum_univ_three, add_mul, add_mul]
  exact add_le_add (add_le_add (h 0) (h 1)) (h 2)

private theorem hess_flux (hW : IsOpen W) (ho : o ∈ W)
    (hu : ContDiffOn ℝ ∞ u W) (hr : ContDiffOn ℝ ∞ r W) (hv : Vanishes r o u) (φ : Scalar) :
    Flux r φ o (fun s x => s * (hessSq u x - lap u x ^ 2) +
      2 * (inner ℝ (gradient φ x) (along (gradient u) (gradient u) x) -
        lap u x * inner ℝ (gradient φ x) (gradient u x))) := by
  let w := gradient u
  have hw : ContDiffOn ℝ ∞ w W := contDiffOn_gradient hu hW
  have hd := smooth_div hW hw
  have ha := smooth_along hW hw hw
  have hb : ContDiffOn ℝ ∞ (fun x => (-divergence w x) • w x) W := hd.neg.smul hw
  apply Flux.of_fixed hW ho (V := fun x => along w w x + (-divergence w x) • w x) (ha.add hb)
  · filter_upwards [hv.grad hr hW ho] with y hy h
    have hy' : w y = 0 := hy h
    simp [along, hy']
  intro y hy s
  have hd' := diff hW hd hy
  have hn : DifferentiableAt ℝ (fun x => -divergence w x) y := hd'.neg
  have hc : comm w w y = hessSq u y := comm_grad ((hu.contDiffAt (hW.mem_nhds hy)).of_le (by simp))
  rw [wd, divergence_add (diff hW ha hy) (diff hW hb hy), div_along hW hw hw hy,
    hc, divergence_smul hn (diff hW hw hy), fderiv_fun_neg, fderiv_eq_inner_gradient φ,
    inner_add_right, real_inner_smul_right]
  simp only [along, w, lap, neg_apply]
  ring

private theorem hess_arith {s H D G W a b : ℝ} (hs : 0 < s) (hH : 0 ≤ H)
    (hG : 0 ≤ G) (hW : 0 ≤ W) (ha : a ^ 2 ≤ G * (H * W)) (hb : b ^ 2 ≤ G * W) :
    s ^ 2 * H - (4 * s ^ 2 * D ^ 2 + 6 * G * W) ≤
    2 * s * (s * (H - D ^ 2) + 2 * (a - D * b)) := by
  have h₁ : -(4 * s * a) ≤ s ^ 2 * H + 4 * G * W := by
    apply le_of_sq_le_sq _ (by positivity)
    linear_combination 16 * s ^ 2 * ha + sq_nonneg (s ^ 2 * H - 4 * G * W)
  linear_combination h₁ + 2 * hb + 2 * sq_nonneg (s * D - b)

theorem hessian_gain (hW : IsOpen W) (ho : o ∈ W)
    (hu : ContDiffOn ℝ ∞ u W) (hr : ContDiffOn ℝ ∞ r W) (hv : Vanishes r o u)
    {M : ℝ} (hM : ∀ᶠ y in 𝓝 o, ‖gradient φ y‖ ^ 2 ≤ M) :
    Gain r φ o (fun s x => s ^ 2 * hessSq u x -
      (4 * s ^ 2 * lap u x ^ 2 + 6 * M * ‖gradient u x‖ ^ 2)) := by
  apply ((hess_flux hW ho hu hr hv φ).scale (fun s => 2 * s) (by fun_prop)).gain
  filter_upwards [continuousAt_snd.eventually hM,
    continuousAt_snd.eventually (hW.mem_nhds ho)] with p hm hx hs
  have h (v : E3) : inner ℝ (gradient φ p.2) v ^ 2 ≤ M * ‖v‖ ^ 2 := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradient φ p.2) v) 2
    rw [sq_abs, mul_pow] at a
    exact a.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  have hm' : 0 ≤ M := (sq_nonneg _).trans hm
  have hess := hess_apply ((hu.contDiffAt (hW.mem_nhds hx)).of_le (by simp)) (gradient u p.2)
  exact hess_arith hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm' (sq_nonneg _)
    ((h _).trans (mul_le_mul_of_nonneg_left hess hm')) (h _)

end QS.JoinCarleman
