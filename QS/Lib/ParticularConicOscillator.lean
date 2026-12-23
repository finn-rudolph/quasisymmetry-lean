module

public import QS.Lib.ParticularConicCenter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integration of the oscillator, including its initial phase, for either
sign of its frequency. Only one point with nonzero speed is needed. -/

public section

namespace QS.ParticularConic

open scoped ContDiff

variable {J : Set ℝ} {f g : ℝ → ℝ} {w s : ℝ}

private theorem radius (ho : IsOpen J) (hc : IsPreconnected J)
    (hf : ∀ t ∈ J, HasDerivAt f (2 * w * g t) t)
    (hg : ∀ t ∈ J, HasDerivAt g (-(2 * w) * f t) t)
    (hs : s ∈ J) : ∀ t ∈ J, f t ^ 2 + g t ^ 2 = f s ^ 2 + g s ^ 2 := by
  let R := fun u => f u ^ 2 + g u ^ 2
  have hR : ∀ u ∈ J, HasDerivAt R 0 u := by
    intro u hu
    have hh := ((hf u hu).fun_pow 2).fun_add ((hg u hu).fun_pow 2)
    convert hh using 1
    norm_num
    ring
  have hd : DifferentiableOn ℝ R J := fun u hu =>
    (hR u hu).differentiableAt.differentiableWithinAt
  exact fun t ht => ho.is_const_of_deriv_eq_zero hc hd (fun u hu => (hR u hu).deriv) ht hs

private theorem angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx := Real.cos_arccos (x := x) (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
  have hy : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by linarith [sq_nonneg y])]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he | he
  · exact ⟨_, hx, he⟩
  exact ⟨-Real.arccos x, by rw [Real.cos_neg, hx], by rw [Real.sin_neg, he, neg_neg]⟩

private theorem phase {r : ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    (hw : w ≠ 0) (hf : ∀ t ∈ J, HasDerivAt f (2 * w * g t) t)
    (hg : ∀ t ∈ J, HasDerivAt g (-(2 * w) * f t) t)
    (hs : s ∈ J) (hr : r ≠ 0) (hh : f s ^ 2 + g s ^ 2 = r ^ 2) :
    ∃ l₀ : ℝ, ∀ t ∈ J, f t = r * Real.cos (2 * w * (t - l₀)) := by
  obtain ⟨θ, hx, hy⟩ := angle (x := f s / r) (y := -g s / r) (by
    rw [div_pow, div_pow, neg_sq, ← add_div, hh, div_self (pow_ne_zero _ hr)])
  let l₀ := s - θ / (2 * w)
  let α := fun t => 2 * w * (t - l₀)
  have ha : α s = θ := by
    unfold α l₀
    field_simp
    ring
  have hα (t : ℝ) : HasDerivAt α (2 * w) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const l₀).const_mul (2 * w))
  let u := fun t => f t - r * Real.cos (α t)
  let v := fun t => g t + r * Real.sin (α t)
  have hu : ∀ t ∈ J, HasDerivAt u (2 * w * v t) t := by
    intro t ht
    convert (hf t ht).fun_sub ((hα t).cos.const_mul r) using 1
    unfold v
    ring
  have hv : ∀ t ∈ J, HasDerivAt v (-(2 * w) * u t) t := by
    intro t ht
    convert (hg t ht).fun_add ((hα t).sin.const_mul r) using 1
    unfold u
    ring
  have hu0 : u s = 0 := by
    unfold u
    rw [ha, hx, mul_div_cancel₀ _ hr, sub_self]
  have hv0 : v s = 0 := by
    unfold v
    rw [ha, hy, mul_div_cancel₀ _ hr, add_neg_cancel]
  refine ⟨l₀, fun t ht => ?_⟩
  have hz := radius ho hc hu hv hs t ht
  rw [hu0, hv0] at hz
  have : u t = 0 := by nlinarith [sq_nonneg (v t)]
  exact sub_eq_zero.mp this

theorem oscillator {K : ℝ → ℝ} {A : ℝ} (h : ContDiffOn ℝ ∞ K J) (ho : IsOpen J)
    (hc : IsPreconnected J) (hw : w ≠ 0) (hA : ∀ t ∈ J, center K w t = A)
    (hs : s ∈ J) (hk : 0 < K s) (hv : speed K w s ≠ 0) (he : OnCircle K w s) :
    1 < A ∧ (∀ t ∈ J, (K t - A) ^ 2 + speed K w t ^ 2 = A ^ 2 - 1) ∧
      ∃ l₀ : ℝ, ∀ t ∈ J, K t = A + Real.sqrt (A ^ 2 - 1) * Real.cos (2 * w * (t - l₀)) := by
  have hu : ∀ t ∈ J, HasDerivAt (fun u => K u - A) (2 * w * speed K w t) t := by
    intro t ht
    exact (rate_K ((h.differentiableOn (by simp)).differentiableAt (ho.mem_nhds ht)) hw).sub_const A
  have hy : ∀ t ∈ J, HasDerivAt (speed K w) (-(2 * w) * (K t - A)) t := by
    intro t ht
    have hd := ((smooth_speed h ho w).differentiableOn (by simp)).differentiableAt (ho.mem_nhds ht)
    convert rate_V hd hw using 1
    rw [hA t ht]
    ring
  unfold OnCircle at he
  rw [hA s hs] at he
  have ha : 1 < A := by
    by_contra! hh
    nlinarith [sq_nonneg (K s - 1), sq_pos_of_ne_zero hv]
  have hr : 0 < A ^ 2 - 1 := by nlinarith
  have he' : (K s - A) ^ 2 + speed K w s ^ 2 = A ^ 2 - 1 := by linarith
  refine ⟨ha, fun t ht => (radius ho hc hu hy hs t ht).trans he', ?_⟩
  obtain ⟨l₀, hl⟩ := phase ho hc hw hu hy hs (Real.sqrt_pos.mpr hr).ne'
    (he'.trans (Real.sq_sqrt hr.le).symm)
  exact ⟨l₀, fun t ht => by linarith [show K t - A = _ from hl t ht]⟩

end QS.ParticularConic
