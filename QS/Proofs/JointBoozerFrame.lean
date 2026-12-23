module

public import QS.Defs.RegularBand
public import QS.Proofs.FillingExampleCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The tangent frame dual to the two Boozer forms on a regular leaf.
For `B ≠ 0`, `B ⊥ ∇s` and `w ⊥ ∇s`, the vector `w` is determined by `b(w) = B·w` and
`c(w) = ∇s·(B×w)/|∇s|²`: `w = (b(w) B + c(w) ∇s×B)/|B|²`. We use the component lemmas of
`QS.Proofs.FillingExampleCalculus`. -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff
open FillingExample (ext3 cross_apply0 cross_apply1 cross_apply2 inner_eq3 norm_sq_eq3)

/-- The tangent field on which the forms `b, c` take the constant values `β, γ`. -/
noncomputable def frameField (B : E3 → E3) (s : E3 → ℝ) (β γ : ℝ) (x : E3) : E3 :=
  (‖B x‖ ^ 2)⁻¹ • (β • B x + γ • cross (gradient s x) (B x))

/-- The second Boozer form at `x`. -/
noncomputable def cForm (B : E3 → E3) (s : E3 → ℝ) (x w : E3) : ℝ :=
  inner ℝ (gradient s x) (cross (B x) w) / ‖gradient s x‖ ^ 2

private theorem key0 (b0 b1 b2 n0 n1 n2 w0 w1 w2 : ℝ) (h2 : b0 * n0 + b1 * n1 + b2 * n2 = 0)
    (h1 : n0 * w0 + n1 * w1 + n2 * w2 = 0) :
    (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * w0 =
      (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (b0 * w0 + b1 * w1 + b2 * w2) * b0 +
      (n0 * (b1 * w2 - b2 * w1) + n1 * (b2 * w0 - b0 * w2) + n2 * (b0 * w1 - b1 * w0)) *
        (n1 * b2 - n2 * b1) := by
  linear_combination ((b0 * n0 + b1 * n1 + b2 * n2) * w0 - (n0 * w0 + n1 * w1 + n2 * w2) * b0 -
    (b0 * w0 + b1 * w1 + b2 * w2) * n0) * h2 + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * n0 * h1

private theorem key1 (b0 b1 b2 n0 n1 n2 w0 w1 w2 : ℝ) (h2 : b0 * n0 + b1 * n1 + b2 * n2 = 0)
    (h1 : n0 * w0 + n1 * w1 + n2 * w2 = 0) :
    (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * w1 =
      (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (b0 * w0 + b1 * w1 + b2 * w2) * b1 +
      (n0 * (b1 * w2 - b2 * w1) + n1 * (b2 * w0 - b0 * w2) + n2 * (b0 * w1 - b1 * w0)) *
        (n2 * b0 - n0 * b2) := by
  linear_combination ((b0 * n0 + b1 * n1 + b2 * n2) * w1 - (n0 * w0 + n1 * w1 + n2 * w2) * b1 -
    (b0 * w0 + b1 * w1 + b2 * w2) * n1) * h2 + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * n1 * h1

private theorem key2 (b0 b1 b2 n0 n1 n2 w0 w1 w2 : ℝ) (h2 : b0 * n0 + b1 * n1 + b2 * n2 = 0)
    (h1 : n0 * w0 + n1 * w1 + n2 * w2 = 0) :
    (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * w2 =
      (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (b0 * w0 + b1 * w1 + b2 * w2) * b2 +
      (n0 * (b1 * w2 - b2 * w1) + n1 * (b2 * w0 - b0 * w2) + n2 * (b0 * w1 - b1 * w0)) *
        (n0 * b1 - n1 * b0) := by
  linear_combination ((b0 * n0 + b1 * n1 + b2 * n2) * w2 - (n0 * w0 + n1 * w1 + n2 * w2) * b2 -
    (b0 * w0 + b1 * w1 + b2 * w2) * n2) * h2 + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * n2 * h1

/-- A vector tangent to the level is determined by its two Boozer values. -/
theorem eq_frameField {B : E3 → E3} {s : E3 → ℝ} {x w : E3} (hB : B x ≠ 0)
    (hBn : inner ℝ (B x) (gradient s x) = 0) (hn : gradient s x ≠ 0)
    (hw : inner ℝ (gradient s x) w = 0) :
    w = frameField B s (inner ℝ (B x) w) (cForm B s x w) x := by
  unfold frameField cForm
  have hb2 : (B x) 0 ^ 2 + (B x) 1 ^ 2 + (B x) 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  have hn2 : (gradient s x) 0 ^ 2 + (gradient s x) 1 ^ 2 + (gradient s x) 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  rw [inner_eq3] at hBn hw
  have k0 := key0 _ _ _ _ _ _ (w 0) (w 1) (w 2) hBn hw
  have k1 := key1 _ _ _ _ _ _ (w 0) (w 1) (w 2) hBn hw
  have k2 := key2 _ _ _ _ _ _ (w 0) (w 1) (w 2) hBn hw
  apply ext3 <;>
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply0, cross_apply1,
    cross_apply2, inner_eq3, norm_sq_eq3] <;>
  field_simp
  · linear_combination k0
  · linear_combination k1
  · linear_combination k2

/-- The value of the first form on the frame field. -/
theorem inner_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3} (hB : B x ≠ 0) (β γ : ℝ) :
    inner ℝ (B x) (frameField B s β γ x) = β := by
  unfold frameField
  have hb2 : (B x) 0 ^ 2 + (B x) 1 ^ 2 + (B x) 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  simp only [inner_eq3, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply0, cross_apply1,
    cross_apply2, norm_sq_eq3]
  field_simp
  ring

/-- The frame field is tangent to the level: `∇s · W(β, γ) = 0` (so `K s = 0` in
`RegularAngularAction`). -/
theorem inner_gradient_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3}
    (hBn : inner ℝ (B x) (gradient s x) = 0) (β γ : ℝ) :
    inner ℝ (gradient s x) (frameField B s β γ x) = 0 := by
  unfold frameField
  rw [inner_eq3] at hBn
  simp only [inner_eq3, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply0, cross_apply1,
    cross_apply2, norm_sq_eq3]
  linear_combination ((B x 0 ^ 2 + B x 1 ^ 2 + B x 2 ^ 2)⁻¹ * β) * hBn

/-- `B × W(β, γ) = γ ∇s` (the identity `∇Ψ = B × K = a(s) ∇s` of `RegularAngularAction`). -/
theorem cross_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3} (hB : B x ≠ 0)
    (hBn : inner ℝ (B x) (gradient s x) = 0) (β γ : ℝ) :
    cross (B x) (frameField B s β γ x) = γ • gradient s x := by
  unfold frameField
  have hb2 : (B x) 0 ^ 2 + (B x) 1 ^ 2 + (B x) 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq3]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  have key := mul_inv_cancel₀ hb2
  rw [inner_eq3] at hBn
  apply ext3 <;>
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply0, cross_apply1,
    cross_apply2, norm_sq_eq3]
  · linear_combination (γ * gradient s x 0) * key -
      ((B x 0 ^ 2 + B x 1 ^ 2 + B x 2 ^ 2)⁻¹ * γ * B x 0) * hBn
  · linear_combination (γ * gradient s x 1) * key -
      ((B x 0 ^ 2 + B x 1 ^ 2 + B x 2 ^ 2)⁻¹ * γ * B x 1) * hBn
  · linear_combination (γ * gradient s x 2) * key -
      ((B x 0 ^ 2 + B x 1 ^ 2 + B x 2 ^ 2)⁻¹ * γ * B x 2) * hBn

/-- `|B|² W(β, γ) = β B + γ ∇s × B` (the identity `F K = A B + a ∇s × B` of `RegularAngularAction`). -/
theorem normSq_smul_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3} (hB : B x ≠ 0) (β γ : ℝ) :
    ‖B x‖ ^ 2 • frameField B s β γ x = β • B x + γ • cross (gradient s x) (B x) := by
  unfold frameField
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hB)), one_smul]

/-! ### Smoothness -/

theorem contDiffAt_cross {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f g : H → E3}
    {x : H} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => cross (f y) (g y)) x := by
  have hf' := (contDiffAt_piLp 2).1 hf
  have hg' := (contDiffAt_piLp 2).1 hg
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · have : (fun y => (cross (f y) (g y)).ofLp 0) = fun y => (f y) 1 * (g y) 2 - (f y) 2 * (g y) 1 :=
      funext fun y => cross_apply0 _ _
    simp only [Fin.zero_eta, Fin.isValue]
    rw [this]; exact ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · have : (fun y => (cross (f y) (g y)).ofLp 1) = fun y => (f y) 2 * (g y) 0 - (f y) 0 * (g y) 2 :=
      funext fun y => cross_apply1 _ _
    simp only [Fin.mk_one, Fin.isValue]
    rw [this]; exact ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · have : (fun y => (cross (f y) (g y)).ofLp 2) = fun y => (f y) 0 * (g y) 1 - (f y) 1 * (g y) 0 :=
      funext fun y => cross_apply2 _ _
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [this]; exact ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

theorem gradient_apply (s : E3 → ℝ) (x : E3) (i : Fin 3) :
    (gradient s x) i = fderiv ℝ s x (EuclideanSpace.single i 1) := by
  rw [gradient, ← InnerProductSpace.toDual_symm_apply, real_inner_comm,
    EuclideanSpace.inner_single_left]
  simp

theorem contDiffAt_gradient {s : E3 → ℝ} {x : E3} {n : WithTop ℕ∞} (hs : ContDiffAt ℝ (n + 1) s x) :
    ContDiffAt ℝ n (gradient s) x := by
  refine (contDiffAt_piLp 2).2 fun i => ?_
  have : (fun y => (gradient s y).ofLp i) = fun y => fderiv ℝ s y (EuclideanSpace.single i 1) :=
    funext fun y => gradient_apply s y i
  rw [this]
  exact (hs.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem contDiffAt_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3} {n : WithTop ℕ∞}
    (hB : ContDiffAt ℝ n B x) (hs : ContDiffAt ℝ (n + 1) s x) (hB0 : B x ≠ 0) (β γ : ℝ) :
    ContDiffAt ℝ n (frameField B s β γ) x := by
  unfold frameField
  have hN : ContDiffAt ℝ n (fun y => ‖B y‖ ^ 2) x := hB.norm_sq ℝ
  have hNi : ContDiffAt ℝ n (fun y => (‖B y‖ ^ 2)⁻¹) x :=
    hN.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hB0))
  have h1 : ContDiffAt ℝ n (fun y => β • B y) x := hB.const_smul β
  have h2 : ContDiffAt ℝ n (fun y => γ • cross (gradient s y) (B y)) x :=
    (contDiffAt_cross (contDiffAt_gradient hs) hB).const_smul γ
  have h3 : ContDiffAt ℝ n (fun y => β • B y + γ • cross (gradient s y) (B y)) x := h1.add h2
  convert hNi.smul h3 using 1

theorem contDiff_cross : ContDiff ℝ ∞ (fun p : E3 × E3 => cross p.1 p.2) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_cross contDiffAt_fst contDiffAt_snd

theorem continuous_cross : Continuous (fun p : E3 × E3 => cross p.1 p.2) :=
  contDiff_cross.continuous

end QS.JointBoozer
