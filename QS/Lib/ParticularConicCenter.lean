module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Smooth continuation through turns, without a uniqueness assertion for a
singular first-order equation. Write V = K'/(2w) and A = K + V'/(2w).
On a conic patch 2KA = K² + V² + 1, so 2K A' = 0 by differentiation.
A' also vanishes on any flat patch, hence everywhere by continuity. -/

@[expose] public section

namespace QS.ParticularConic

open Filter Topology
open scoped ContDiff

noncomputable section

def speed (K : ℝ → ℝ) (w s : ℝ) : ℝ := deriv K s / (2 * w)

def center (K : ℝ → ℝ) (w s : ℝ) : ℝ := K s + deriv (speed K w) s / (2 * w)

def OnCircle (K : ℝ → ℝ) (w s : ℝ) : Prop :=
  2 * K s * center K w s = K s ^ 2 + speed K w s ^ 2 + 1

variable {K : ℝ → ℝ} {J U : Set ℝ} {w s : ℝ}

theorem eq_of_subintervals {f g : ℝ → ℝ} (ho : IsOpen J)
    (hf : ContinuousOn f J) (hg : ContinuousOn g J)
    (h : ∀ U ⊆ J, U.Nonempty → IsOpen U → IsPreconnected U → ∃ t ∈ U, f t = g t) :
    Set.EqOn f g J := by
  intro t ht
  by_contra hn
  have hn' := ho.mem_nhds ht
  have he := ((hf.continuousAt hn').sub (hg.continuousAt hn')).eventually_ne
    (show f t - g t ≠ 0 from sub_ne_zero.mpr hn)
  obtain ⟨l, r, htr, hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hn' he)
  obtain ⟨u, hu, heq⟩ := h (Set.Ioo l r) (fun _ hu => (hU hu).1) ⟨_, htr⟩ isOpen_Ioo
    isPreconnected_Ioo
  exact (hU hu).2 (sub_eq_zero.mpr heq)

theorem smooth_speed (h : ContDiffOn ℝ ∞ K J) (ho : IsOpen J) (w : ℝ) :
    ContDiffOn ℝ ∞ (speed K w) J :=
  (h.deriv_of_isOpen ho (by rfl : ∞ + 1 ≤ ∞)).div_const _

theorem smooth_center (h : ContDiffOn ℝ ∞ K J) (ho : IsOpen J) (w : ℝ) :
    ContDiffOn ℝ ∞ (center K w) J :=
  h.add (((smooth_speed h ho w).deriv_of_isOpen ho (by rfl : ∞ + 1 ≤ ∞)).div_const _)

theorem rate_K (h : DifferentiableAt ℝ K s) (hw : w ≠ 0) :
    HasDerivAt K (2 * w * speed K w s) s := by
  rw [speed, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw)]
  exact h.hasDerivAt

theorem rate_V (h : DifferentiableAt ℝ (speed K w) s) (hw : w ≠ 0) :
    HasDerivAt (speed K w) (2 * w * (center K w s - K s)) s := by
  rw [center, add_sub_cancel_left, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw)]
  exact h.hasDerivAt

private theorem center_deriv_zero (h : ContDiffOn ℝ ∞ K J) (ho : IsOpen J)
    (hw : w ≠ 0) (hs : s ∈ J) (hk : K s ≠ 0)
    (he : ∀ᶠ t in 𝓝 s, OnCircle K w t) : deriv (center K w) s = 0 := by
  have hd := ho.mem_nhds hs
  have hu := rate_K ((h.differentiableOn (by simp)).differentiableAt hd) hw
  have hv := rate_V (((smooth_speed h ho w).differentiableOn (by simp)).differentiableAt hd) hw
  have hc := (((smooth_center h ho w).differentiableOn (by simp)).differentiableAt hd).hasDerivAt
  have lhs := (hu.const_mul (2 : ℝ)).fun_mul hc
  have rhs := ((hu.fun_pow 2).fun_add (hv.fun_pow 2)).add_const (1 : ℝ)
  have hh := lhs.unique (rhs.congr_of_eventuallyEq he)
  norm_num at hh
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hk)
  linear_combination hh

theorem flat_patch {c : ℝ} (he : K =ᶠ[𝓝 s] fun _ => c) :
    speed K w s = 0 ∧ center K w s = K s ∧ deriv (center K w) s = 0 := by
  have hv : speed K w =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [he.deriv] with t ht
    rw [speed, ht, deriv_const, zero_div]
  have ha : center K w =ᶠ[𝓝 s] fun _ => c := by
    filter_upwards [he, hv.deriv] with t ht hd
    rw [center, ht, hd, deriv_const, zero_div, add_zero]
  exact ⟨hv.eq_of_nhds, ha.eq_of_nhds.trans he.eq_of_nhds.symm,
    ha.deriv_eq.trans (deriv_const _ _)⟩

/-- Any nonempty open subinterval either contains a conic patch or is flat.
Both alternatives give the same global linear oscillator equation. -/
theorem commonCenter (h : ContDiffOn ℝ ∞ K J) (ho : IsOpen J) (hc : IsPreconnected J)
    (hw : w ≠ 0) (hk : ∀ s ∈ J, K s ≠ 0)
    (hpatch : ∀ U ⊆ J, U.Nonempty → IsOpen U → IsPreconnected U →
      (∃ c : ℝ, ∀ s ∈ U, K s = c) ∨ ∃ s ∈ U, ∀ᶠ t in 𝓝 s, OnCircle K w t) :
    ∃ A : ℝ, ∀ s ∈ J, center K w s = A := by
  have ha := smooth_center h ho w
  apply ho.exists_is_const_of_deriv_eq_zero hc (ha.differentiableOn (by simp))
  apply eq_of_subintervals ho (ha.deriv_of_isOpen ho (by rfl : ∞ + 1 ≤ ∞)).continuousOn
    continuousOn_const
  intro U hU hu huo huc
  rcases hpatch U hU hu huo huc with ⟨c, hflat⟩ | ⟨s, hs, he⟩
  · obtain ⟨s, hs⟩ := hu
    have hh : K =ᶠ[𝓝 s] fun _ => c := eventually_of_mem (huo.mem_nhds hs) hflat
    exact ⟨s, hs, (flat_patch (w := w) hh).2.2⟩
  exact ⟨s, hs, center_deriv_zero h ho hw (hU hs) (hk s (hU hs)) he⟩

end

end QS.ParticularConic
