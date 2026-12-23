module

public import QS.Proofs.DiskRowsDelta
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Eliminate the free solve of `PressureRows` before taking Laurent coefficients.
No equations, conic or shear restriction are used. -/

@[expose] public section

namespace QS.Fifth

open Pressure DiskRows
open scoped ContDiff

noncomputable section

/-- Undivided curl at the actual pre-free displacement of `PressureRows`. -/
def raw (d : PressureData) (m i : ℕ) (l : ℝ) :=
  ((m : ℝ) + 1) * column d (pre d m) m i l

variable {d : PressureData} {J : Set ℝ} {m i : ℕ} {l : ℝ}

theorem raw_one (h : d.RegularOn J) (hm : 2 ≤ m) (hl : l ∈ J) :
    raw d m 1 l = (m : ℝ) * ((m : ℝ) - 1) * d.profiles.n * d.k l * chosen d m l :=
  (chosen_pivot h hm hl).symm

theorem raw_one_deriv (h : d.RegularOn J) (hm : 2 ≤ m) (hl : l ∈ J) :
    deriv (raw d m 1) l =
      (m : ℝ) * ((m : ℝ) - 1) * d.profiles.n *
        (deriv d.k l * chosen d m l + d.k l * deriv (chosen d m) l) := by
  have ha : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f J → HasDerivAt f (deriv f l) l :=
    fun hf => (hf.differentiableOn (by simp) l hl |>.differentiableAt
      (h.isOpen.mem_nhds hl)).hasDerivAt
  have hf : HasDerivAt (chosen d m) _ l := ha (smooth_free h hm)
  have he := ((ha h.curvature).mul hf).const_mul ((m : ℝ) * ((m : ℝ)-1) * d.profiles.n)
  refine (he.congr_of_eventuallyEq ?_).deriv
  filter_upwards [h.isOpen.mem_nhds hl] with t ht
  rw [raw_one h hm ht, mul_assoc _ (d.k t)]
  rfl

theorem post_C (d : PressureData) (hi : 2 ≤ i) (him : i < m) (l : ℝ) :
    ((m : ℝ) + 1) * C d m i l = raw d m i l := by
  have hm : 2 ≤ m := by omega
  rw [C, shape_eq d hm, column_trial d hm _ him, ite_eq_right (by omega : i ≠ 0),
    ite_eq_right (by omega : i ≠ 1), zero_div, add_zero, raw]

theorem post_Q (h : d.RegularOn J) (hm : 2 ≤ m) (hl : l ∈ J) :
    ((m : ℝ) + 1) * Q d m l =
      ((m : ℝ) - 1) * d.profiles.n * raw d m 0 l +
        deriv (raw d m 1) l - 2 * d.pD l * raw d m 1 l := by
  have hk := (h.positive l hl).ne'
  rw [Q, C, shape_eq d hm, column_trial d hm _ (by omega : 0 < m), ite_eq_left rfl,
    raw_one_deriv h hm hl, raw_one h hm hl, raw, PressureData.pD, PressureData.x]
  change ((m : ℝ) + 1) * (((m : ℝ) - 1) * d.profiles.n *
      (column d (pre d m) m 0 l + var0 d m (chosen d m) l / _)) = _
  rw [var0]
  field_simp
  ring

end

end QS.Fifth
