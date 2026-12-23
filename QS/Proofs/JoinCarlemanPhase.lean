module

public import QS.Proofs.JoinCarlemanElliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! The phase φ = q + b r², where q(x) = −r(x) − |x−o|².
The magnetic second derivative is fixed at o for every b under the single
pointwise condition Br(o) = 0. Neighbourhoods may shrink after b is chosen. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


variable {W : Set E3} {o x : E3} {r q u φ : Scalar} {B L : Field}

def basePhase (o : E3) (r : Scalar) (y : E3) : ℝ := -r y - inner ℝ (y - o) (y - o)

def convexify (q r : Scalar) (b : ℝ) (y : E3) := q y + b * (r y * r y)

private theorem base_smooth (hr : ContDiffOn ℝ ∞ r W) (o : E3) :
    ContDiffOn ℝ ∞ (basePhase o r) W :=
  hr.neg.sub ((contDiffOn_id.sub contDiffOn_const).inner ℝ
    (contDiffOn_id.sub contDiffOn_const))

private theorem base_grad (hr : DifferentiableAt ℝ r o) :
    gradient (basePhase o r) o = -gradient r o := by
  have h : DifferentiableAt ℝ (fun y : E3 => y - o) o :=
    differentiableAt_id.sub (differentiableAt_const o)
  have hi : DifferentiableAt ℝ (fun y : E3 => inner ℝ (y - o) (y - o)) o := h.inner ℝ h
  have hn : DifferentiableAt ℝ (fun y => -r y) o := hr.neg
  apply ext_inner_right ℝ
  intro v
  rw [inner_neg_left, grad_inner, grad_inner]
  unfold basePhase
  rw [fderiv_fun_sub hn hi, fderiv_fun_neg, sub_apply, neg_apply,
    fderiv_inner_apply ℝ h h]
  simp

private theorem phase_smooth (hq : ContDiffOn ℝ ∞ q W) (hr : ContDiffOn ℝ ∞ r W) (b : ℝ) :
    ContDiffOn ℝ ∞ (convexify q r b) W :=
  hq.add (contDiffOn_const.mul (hr.mul hr))

private theorem phase_grad (hq : DifferentiableAt ℝ q x) (hr : DifferentiableAt ℝ r x) (b : ℝ) :
    gradient (convexify q r b) x = gradient q x + (2 * b * r x) • gradient r x := by
  have hd : DifferentiableAt ℝ (fun y => r y * r y) x := hr.mul hr
  have hb : DifferentiableAt ℝ (fun y => b * (r y * r y)) x := hd.const_mul b
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, real_inner_smul_left, grad_inner, grad_inner, grad_inner]
  unfold convexify
  rw [fderiv_fun_add hq hb, fderiv_fun_mul (differentiableAt_const b) hd, fderiv_fun_mul hr hr]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply, zero_apply]
  ring

private theorem phase_hess (hW : IsOpen W) (hq : ContDiffOn ℝ ∞ q W)
    (hr : ContDiffOn ℝ ∞ r W) (hx : x ∈ W) (b : ℝ) (v : E3) :
    Hess (convexify q r b) x v v =
      inner ℝ ((fderiv ℝ (gradient q) x +
        (2 * b * r x) • fderiv ℝ (gradient r) x) v) v +
      2 * b * (fderiv ℝ r x v) ^ 2 := by
  have he : gradient (convexify q r b) =ᶠ[𝓝 x]
      fun y => gradient q y + (2 * b * r y) • gradient r y :=
    eventually_of_mem (hW.mem_nhds hx) fun _ hy => phase_grad (diff hW hq hy) (diff hW hr hy) b
  have h₁ := diff hW (contDiffOn_gradient hq hW) hx
  have h₂ := diff hW (contDiffOn_gradient hr hW) hx
  have hd : DifferentiableAt ℝ (fun y => 2 * b * r y) x := (diff hW hr hx).const_mul _
  have hs : DifferentiableAt ℝ (fun y => (2 * b * r y) • gradient r y) x := hd.smul h₂
  rw [Hess, he.fderiv_eq, fderiv_fun_add h₁ hs, fderiv_fun_smul hd h₂,
    fderiv_fun_mul (differentiableAt_const _) (diff hW hr hx)]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply, zero_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left, grad_inner]
  ring

private theorem magnetic_eq (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W)
    (hφ : ContDiffOn ℝ ∞ φ W) (ho : o ∈ W) :
    along B (along B φ) o = inner ℝ (gradient φ o) (along B B o) + Hess φ o (B o) (B o) := by
  have he : along B φ = fun y => inner ℝ (gradient φ y) (B y) :=
    funext fun _ => fderiv_eq_inner_gradient ..
  rw [he]
  unfold along Hess
  rw [fderiv_inner_apply ℝ (diff hW (contDiffOn_gradient hφ hW) ho) (diff hW hB ho)]

theorem magnetic_fixed (hW : IsOpen W) (ho : o ∈ W)
    (hq : ContDiffOn ℝ ∞ q W) (hr : ContDiffOn ℝ ∞ r W)
    (hB : ContDiffOn ℝ ∞ B W) (h₀ : r o = 0) (hBr : fderiv ℝ r o (B o) = 0) (b : ℝ) :
    along B (along B (convexify q r b)) o = along B (along B q) o := by
  rw [magnetic_eq hW hB (phase_smooth hq hr b) ho, magnetic_eq hW hB hq ho,
    phase_grad (diff hW hq ho) (diff hW hr ho), phase_hess hW hq hr ho]
  simp [hBr, h₀, Hess]

private theorem zero_scale (D : E3 →L[ℝ] E3) : (0 : ℝ) • D = 0 := by
  ext v i
  simp

private theorem hess_lower (hW : IsOpen W) (ho : o ∈ W)
    (hq : ContDiffOn ℝ ∞ q W) (hr : ContDiffOn ℝ ∞ r W)
    (h₀ : r o = 0) {b K : ℝ} (hb : 0 ≤ b) (hk : ‖fderiv ℝ (gradient q) o‖ < K) :
    ∀ᶠ x in 𝓝 o, ∀ v, -(K * ‖v‖ ^ 2) ≤ Hess (convexify q r b) x v v := by
  let R : E3 → E3 →L[ℝ] E3 := fun y =>
    fderiv ℝ (gradient q) y + (2 * b * r y) • fderiv ℝ (gradient r) y
  have hR : ContinuousAt R o := by
    have a := (contDiffOn_gradient hq hW).continuousOn_fderiv_of_isOpen hW (by simp)
    have c := (contDiffOn_gradient hr hW).continuousOn_fderiv_of_isOpen hW (by simp)
    exact (a.add ((continuousOn_const.mul hr.continuousOn).smul c)).continuousAt (hW.mem_nhds ho)
  have h : ∀ᶠ x in 𝓝 o, ‖R x‖ < K := hR.norm.eventually (gt_mem_nhds (by simpa [R, h₀, zero_scale] using hk))
  filter_upwards [h, hW.mem_nhds ho] with y hy hyW v
  rw [phase_hess hW hq hr hyW]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have he : |inner ℝ (R y v) v| ≤ K * ‖v‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((R y).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))) (norm_nonneg _)
  exact (abs_le.1 he).1

private theorem hess_high (hW : IsOpen W) (ho : o ∈ W)
    (hq : ContDiffOn ℝ ∞ q W) (hr : ContDiffOn ℝ ∞ r W)
    (h₀ : r o = 0) (hn : fderiv ℝ r o (gradient q o) ≠ 0) (N : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ x in 𝓝 o, N ≤
      Hess (convexify q r b) x (gradient (convexify q r b) x) (gradient (convexify q r b) x) := by
  let H := Hess q o (gradient q o) (gradient q o)
  let a := fderiv ℝ r o (gradient q o)
  have ha : 0 < 2 * a ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hn)
  obtain ⟨b, hb⟩ := exists_gt (max 0 ((N - H) / (2 * a ^ 2)))
  have hn' := (div_lt_iff₀ ha).1 ((le_max_right _ _).trans_lt hb)
  refine ⟨b, (le_max_left _ _).trans hb.le, ?_⟩
  let g := gradient (convexify q r b)
  have hg : ContDiffOn ℝ ∞ g W := contDiffOn_gradient (phase_smooth hq hr b) hW
  have hc : ContinuousAt (fun y => Hess (convexify q r b) y (g y) (g y)) o :=
    (((hg.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply hg.continuousOn).inner
      hg.continuousOn).continuousAt (hW.mem_nhds ho)
  have hg₀ : g o = gradient q o := by
    unfold g
    rw [phase_grad (diff hW hq ho) (diff hW hr ho)]
    simp [h₀]
  have h : N < Hess (convexify q r b) o (g o) (g o) := by
    rw [hg₀, phase_hess hW hq hr ho]
    simp only [h₀, mul_zero, zero_scale, add_zero]
    change N < H + 2 * b * a ^ 2
    linarith
  exact hc.eventually (le_mem_nhds h)

private theorem phase_negative (hr : ContinuousAt r o) (h₀ : r o = 0) (b : ℝ) :
    ∀ᶠ y in 𝓝 o, 0 ≤ r y → convexify (basePhase o r) r b y ≤ -‖y - o‖ ^ 2 := by
  have h : ∀ᶠ y in 𝓝 o, b * r y < 1 :=
    (show ContinuousAt (fun y => b * r y) o from continuousAt_const.mul hr).eventually
      (gt_mem_nhds (by simp [h₀]))
  filter_upwards [h] with y hy hy'
  rw [convexify, basePhase, real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_right hy.le hy']

/-- Choose the gain first. The phase then meets it without changing either
directional datum in the absorption lemma. -/
theorem phase_exists (hW : IsOpen W) (ho : o ∈ W) (hB : ContDiffOn ℝ ∞ B W)
    (hr : ContDiffOn ℝ ∞ r W) (hu : ContDiffOn ℝ ∞ u W) (hv : Vanishes r o u)
    (h₀ : r o = 0) (hBr : fderiv ℝ r o (B o) = 0) (hL : along L r o ≠ 0)
    {A : ℝ} (hA : 0 < A) :
    ∃ φ : Scalar, ContDiffOn ℝ ∞ φ W ∧ φ o = 0 ∧
      (∀ᶠ y in 𝓝 o, 0 ≤ r y → φ y ≤ -‖y - o‖ ^ 2) ∧
      along L φ o = -along L r o ∧
      along B (along B φ) o = along B (along B (basePhase o r)) o ∧
      Gain r φ o (fun s x => A * s ^ 5 * energy u x - s ^ 4 * lap u x ^ 2) := by
  let q := basePhase o r
  have hq : ContDiffOn ℝ ∞ q W := base_smooth hr o
  have hgo : gradient q o = -gradient r o := base_grad (diff hW hr ho)
  have hne : gradient r o ≠ 0 := by
    intro h
    apply hL
    rw [along, fderiv_eq_inner_gradient, h, inner_zero_left]
  have hn : fderiv ℝ r o (gradient q o) ≠ 0 := by
    rw [fderiv_eq_inner_gradient, hgo, inner_neg_right]
    exact neg_ne_zero.mpr (real_inner_self_pos.mpr hne).ne'
  let M := ‖gradient q o‖ ^ 2 + 1
  let K := ‖fderiv ℝ (gradient q) o‖ + 1
  obtain ⟨b, hb, hh⟩ := hess_high hW ho hq hr h₀ hn (target (gradTarget A M) M K)
  let φ := convexify q r b
  have hφ : ContDiffOn ℝ ∞ φ W := phase_smooth hq hr b
  have eg : gradient φ o = gradient q o := by
    unfold φ
    rw [phase_grad (diff hW hq ho) (diff hW hr ho)]
    simp [h₀]
  refine ⟨φ, hφ, ?_, phase_negative (hr.continuousOn.continuousAt (hW.mem_nhds ho)) h₀ b,
    ?_, magnetic_fixed hW ho hq hr hB h₀ hBr b, ?_⟩
  · simp [φ, q, convexify, basePhase, h₀]
  · rw [along, along, fderiv_eq_inner_gradient, fderiv_eq_inner_gradient, eg, hgo, inner_neg_left]
  · have hc := (contDiffOn_gradient hφ hW).continuousOn.continuousAt (hW.mem_nhds ho)
    have hm : ∀ᶠ y in 𝓝 o, ‖gradient φ y‖ ^ 2 ≤ M :=
      (hc.norm.pow 2).eventually (ge_mem_nhds (by simp [M, eg]))
    have hk := hess_lower hW ho hq hr h₀ hb (show ‖fderiv ℝ (gradient q) o‖ < K from lt_add_one _)
    exact elliptic_gain hW ho hφ hu hr hv hA (by unfold K; positivity)
      (by unfold M; positivity) hm hk hh

end QS.JoinCarleman
