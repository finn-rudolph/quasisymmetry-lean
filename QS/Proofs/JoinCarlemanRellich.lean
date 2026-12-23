module

public import QS.Proofs.JoinCarlemanFlux
import Mathlib.Tactic.Linarith
/-! A local Carleman identity in the original unknown, obtained from the
Rellich multiplier and three lower-order divergence terms. The correction c is
spatially constant, so the estimate will need only the Hessian of φ. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


variable {W : Set E3} {o x : E3} {r φ u : Scalar} {A D : Field}

def Hess (φ : Scalar) (x v w : E3) := inner ℝ (fderiv ℝ (gradient φ) x v) w

private theorem flux_congr {F G : ℝ → Scalar} (h : Flux r φ o F)
    (he : ∀ x ∈ W, ∀ s, F s x = G s x) (hW : IsOpen W) (ho : o ∈ W) :
    Flux r φ o G := by
  obtain ⟨V, hv, h⟩ := h
  refine ⟨V, hv, ?_⟩
  filter_upwards [h, hW.mem_nhds ho] with y hy hyW s
  exact (he y hyW s).symm.trans (hy s)

private theorem inner_dir (hA : DifferentiableAt ℝ A x) (hD : DifferentiableAt ℝ D x)
    (Y : Field) :
    along Y (fun y => inner ℝ (A y) (D y)) x =
      inner ℝ (along Y A x) (D x) + inner ℝ (along Y D x) (A x) := by
  unfold along
  rw [fderiv_inner_apply ℝ hA hD, real_inner_comm _ (A x), add_comm]

private theorem mul_dir {a b : Scalar} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (Y : Field) :
    along Y (fun y => a y * b y) x = along Y a x * b x + a x * along Y b x := by
  unfold along
  rw [fderiv_fun_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem rellich (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hu : ContDiffOn ℝ ∞ u W) (hv : Vanishes r o (gradient u)) :
    Flux r φ o (fun s x => s * (Hess φ x (gradient u x) (gradient u x) +
        inner ℝ (gradient φ x) (gradient u x) * lap u x -
        ‖gradient u x‖ ^ 2 / 2 * lap φ x) +
      2 * inner ℝ (gradient φ x) (gradient u x) ^ 2 -
        ‖gradient u x‖ ^ 2 * ‖gradient φ x‖ ^ 2) := by
  let g := gradient φ
  let w := gradient u
  have hg : ContDiffOn ℝ ∞ g W := contDiffOn_gradient hφ hW
  have hw : ContDiffOn ℝ ∞ w W := contDiffOn_gradient hu hW
  let a : Scalar := fun y => inner ℝ (g y) (w y)
  let b : Scalar := fun y => inner ℝ (w y) (w y)
  have ha : ContDiffOn ℝ ∞ a W := hg.inner ℝ hw
  have hb : ContDiffOn ℝ ∞ b W := hw.inner ℝ hw
  have h₁ : Flux r φ o (fun s y => wd φ s (fun z => a z • w z) y) := by
    apply Flux.of_fixed hW ho (V := fun z => a z • w z) (ha.smul hw) _ (fun _ _ _ => rfl)
    filter_upwards [hv] with y hy h
    simp [w, hy h]
  have h₂ : Flux r φ o (fun s y => wd φ s (fun z => b z • g z) y) := by
    apply Flux.of_fixed hW ho (V := fun z => b z • g z) (hb.smul hg) _ (fun _ _ _ => rfl)
    filter_upwards [hv] with y hy h
    simp [b, w, hy h]
  refine flux_congr (h₁.add (h₂.scale (fun _ => -1/2) continuousAt_const)) ?_ hW ho
  intro y hy s
  have hw' := diff hW hw hy
  have hg' := diff hW hg hy
  have hsym : inner ℝ (along w w y) (g y) = inner ℝ (along g w y) (w y) :=
    symm_hess ((hu.contDiffAt (hW.mem_nhds hy)).of_le (by simp)) _ _
  rw [wd_smul (diff hW ha hy) hw', wd_smul (diff hW hb hy) hg']
  unfold a b
  rw [inner_dir hg' hw', inner_dir hw' hw', hsym, real_inner_self_eq_norm_sq,
    show inner ℝ (gradient φ y) (g y) = ‖gradient φ y‖ ^ 2 from real_inner_self_eq_norm_sq _]
  simp only [Hess, lap, along, g, w]
  ring

private theorem weight_first (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hu : ContDiffOn ℝ ∞ u W) (hv : Vanishes r o u) :
    Flux r φ o (fun s x =>
      s * (2 * Hess φ x (gradient u x) (gradient φ x) * u x +
        ‖gradient φ x‖ ^ 2 * ‖gradient u x‖ ^ 2 + ‖gradient φ x‖ ^ 2 * u x * lap u x) +
      2 * (‖gradient φ x‖ ^ 2 * u x) * inner ℝ (gradient φ x) (gradient u x)) := by
  let g := gradient φ
  let w := gradient u
  let a : Scalar := fun y => inner ℝ (g y) (g y)
  have hg : ContDiffOn ℝ ∞ g W := contDiffOn_gradient hφ hW
  have hw : ContDiffOn ℝ ∞ w W := contDiffOn_gradient hu hW
  have ha : ContDiffOn ℝ ∞ a W := hg.inner ℝ hg
  have hb : ContDiffOn ℝ ∞ (fun x => a x * u x) W := ha.mul hu
  apply Flux.of_fixed hW ho (V := fun x => (a x * u x) • w x) (hb.smul hw)
  · filter_upwards [hv] with y hy h
    simp [hy h]
  intro y hy s
  rw [wd_smul (diff hW hb hy) (diff hW hw hy), mul_dir (diff hW ha hy) (diff hW hu hy)]
  unfold a
  rw [inner_dir (diff hW hg hy) (diff hW hg hy)]
  simp only [Hess, lap, along, g, w, fderiv_eq_inner_gradient u, real_inner_self_eq_norm_sq]
  ring

private theorem weight_zero (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hu : ContDiffOn ℝ ∞ u W) (hv : Vanishes r o u) :
    Flux r φ o (fun s x =>
      s * (2 * Hess φ x (gradient φ x) (gradient φ x) * u x ^ 2 +
        2 * ‖gradient φ x‖ ^ 2 * u x * inner ℝ (gradient φ x) (gradient u x) +
        ‖gradient φ x‖ ^ 2 * u x ^ 2 * lap φ x) +
      2 * (‖gradient φ x‖ ^ 2 * u x ^ 2) * ‖gradient φ x‖ ^ 2) := by
  let g := gradient φ
  let a : Scalar := fun y => inner ℝ (g y) (g y)
  let b : Scalar := fun y => u y * u y
  have hg : ContDiffOn ℝ ∞ g W := contDiffOn_gradient hφ hW
  have ha : ContDiffOn ℝ ∞ a W := hg.inner ℝ hg
  have hb : ContDiffOn ℝ ∞ b W := hu.mul hu
  have hc : ContDiffOn ℝ ∞ (fun y => a y * b y) W := ha.mul hb
  apply Flux.of_fixed hW ho (V := fun y => (a y * b y) • g y) (hc.smul hg)
  · filter_upwards [hv] with y hy h
    simp [b, hy h]
  intro y hy s
  rw [wd_smul (diff hW hc hy) (diff hW hg hy), mul_dir (diff hW ha hy) (diff hW hb hy)]
  unfold a b
  rw [inner_dir (diff hW hg hy) (diff hW hg hy), mul_dir (diff hW hu hy) (diff hW hu hy)]
  simp only [Hess, lap, along, g, fderiv_eq_inner_gradient u, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (gradient φ y) (gradient u y)]
  ring

private theorem energy_flux (hW : IsOpen W) (ho : o ∈ W)
    (hu : ContDiffOn ℝ ∞ u W) (hv : Vanishes r o u) (φ : Scalar) :
    Flux r φ o (fun s x => s * (‖gradient u x‖ ^ 2 + u x * lap u x) +
      2 * u x * inner ℝ (gradient φ x) (gradient u x)) := by
  have hw := contDiffOn_gradient hu hW
  apply Flux.of_fixed hW ho (V := fun x => u x • gradient u x) (hu.smul hw)
  · filter_upwards [hv] with y hy h
    simp [hy h]
  intro y hy s
  rw [wd_smul (diff hW hu hy) (diff hW hw hy)]
  simp only [lap, along, fderiv_eq_inner_gradient u, real_inner_self_eq_norm_sq]

/-- The completed squares. Here D is Δu, f is ⟨∇φ,∇u⟩, W and G are
the squared gradient norms of u and φ, and d is Δφ. -/
def squares (s c u D f G W d h hG : ℝ) : ℝ :=
  (s ^ 2 * D + 2 * (s * f + G * u) + 2 * s * c * u) ^ 2 +
    4 * (s * f + G * u) ^ 2 +
    4 * s * (h + hG * u ^ 2 + (c - d / 2) * (s ^ 2 * W - 2 * G * u ^ 2) -
      s * c ^ 2 * u ^ 2) - s ^ 4 * D ^ 2

private theorem squares_eq (s c u D f G W d hW hWG hG : ℝ) :
    4 * (s ^ 2 * (s * (hW + f * D - W / 2 * d) + 2 * f ^ 2 - W * G) +
      s * (s * (2 * hWG * u + G * W + G * u * D) + 2 * (G * u) * f) +
      (s * (2 * hG * u ^ 2 + 2 * G * u * f + G * u ^ 2 * d) + 2 * (G * u ^ 2) * G) +
      s ^ 2 * c * (s * (W + u * D) + 2 * u * f)) =
    squares s c u D f G W d (s ^ 2 * hW + 2 * s * u * hWG + u ^ 2 * hG) hG := by
  unfold squares
  ring

private theorem hess_expand (hφ : ContDiffAt ℝ 2 φ x) (w g : E3) (s a : ℝ) :
    Hess φ x (s • w + a • g) (s • w + a • g) =
      s ^ 2 * Hess φ x w w + 2 * s * a * Hess φ x w g + a ^ 2 * Hess φ x g g := by
  simp only [Hess, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, symm_hess hφ g w]
  ring

/-- The local multiplier identity. The flux before the factor 4 is
s²(⟨g,w⟩ w − |w|²g/2) + s |g|² u w + |g|² u² g + s² c u w,
where g = ∇φ and w = ∇u. -/
theorem squares_flux (hW : IsOpen W) (ho : o ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hu : ContDiffOn ℝ ∞ u W) (hr : ContDiffOn ℝ ∞ r W) (hv : Vanishes r o u) (c : ℝ) :
    Flux r φ o (fun s x => squares s c (u x) (lap u x) (inner ℝ (gradient φ x) (gradient u x))
      (‖gradient φ x‖ ^ 2) (‖gradient u x‖ ^ 2) (lap φ x)
      (Hess φ x (s • gradient u x + u x • gradient φ x) (s • gradient u x + u x • gradient φ x))
      (Hess φ x (gradient φ x) (gradient φ x))) := by
  have a := (rellich hW ho hφ hu (hv.grad hr hW ho)).scale (fun s => s ^ 2) (by fun_prop)
  have b := (weight_first hW ho hφ hu hv).scale (fun s => s) continuousAt_id
  have d := weight_zero hW ho hφ hu hv
  have e' := (energy_flux hW ho hu hv φ).scale (fun s => s ^ 2 * c) (by fun_prop)
  refine flux_congr ((((a.add b).add d).add e').scale (fun _ => 4) continuousAt_const) ?_ hW ho
  intro y hy s
  rw [hess_expand ((hφ.contDiffAt (hW.mem_nhds hy)).of_le (by simp))]
  exact squares_eq ..

end QS.JoinCarleman
