module

public import QS.Proofs.DiskRowsDirect
public import QS.Proofs.DiskRowsPivot
public import QS.Proofs.DiskRowsSmooth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Differentiate the pivot identity on the open set. This avoids
extending division by curvature across a possible zero outside that set. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ} {m : ℕ} {l : ℝ}

theorem regular_without (h : d.RegularOn J) (r : ℕ) : (d.without r).RegularOn J := by
  refine ⟨h.isOpen,h.transverse,h.positive,h.curvature,h.torsion,h.tilt,?_⟩
  intro j i hj hi
  have ho := h.modes j i hj hi
  by_cases he : j = r
  · simp only [PressureData.without, TransportPairs.OscillatesOn, TransportPairs.without,
      ite_eq_left he]
    exact ⟨contDiffOn_const,contDiffOn_const,fun l _ => by simp⟩
  · simpa only [PressureData.without, TransportPairs.OscillatesOn, TransportPairs.without,
      ite_eq_right he] using ho

def chosen (d : PressureData) (m : ℕ) := free d m (pre d m)

theorem chosen_pivot (h : d.RegularOn J) (hm : 2 ≤ m) (hl : l ∈ J) :
    (m:ℝ) * ((m:ℝ)-1) * d.profiles.n * d.k l * chosen d m l =
      ((m:ℝ)+1) * column d (pre d m) m 1 l := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hk := h.positive l hl
  have hn := h.transverse
  have h0 : (m:ℝ) ≠ 0 := by linarith
  have h1 : (m:ℝ)-1 ≠ 0 := by linarith
  rw [chosen, free, mul_div_cancel₀ _ (by positivity)]

theorem rho_eq (h : d.RegularOn J) (hm : 2 ≤ m) (h5 : m ≤ 5) (hl : l ∈ J) :
    rho d m 1 l = (m:ℝ) * ((m:ℝ)-1) * d.profiles.n * d.k l *
      (chosen d m l - chosen (d.without (m-1)) m l) := by
  have h1 := chosen_pivot h hm hl
  have h2 := chosen_pivot (regular_without h (m-1)) hm hl
  have h3 := (eq_div_iff (by positivity : (m:ℝ)+1 ≠ 0)).mp
    (direct d hm h5 (by omega : 1 < m) l)
  rw [mul_sub, h1]
  erw [h2]
  linear_combination -h3

theorem rho_deriv (h : d.RegularOn J) (hm : 2 ≤ m) (h5 : m ≤ 5) (hl : l ∈ J) :
    deriv (rho d m 1) l = (m:ℝ) * ((m:ℝ)-1) * d.profiles.n *
      (deriv d.k l * (chosen d m l - chosen (d.without (m-1)) m l) +
        d.k l * (deriv (chosen d m) l - deriv (chosen (d.without (m-1)) m) l)) := by
  have ha : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f J → HasDerivAt f (deriv f l) l :=
    fun hf => (hf.differentiableOn (by simp) l hl |>.differentiableAt
      (h.isOpen.mem_nhds hl)).hasDerivAt
  have hf : HasDerivAt (chosen d m) _ l := ha (smooth_free h hm)
  have hg : HasDerivAt (chosen (d.without (m-1)) m) _ l :=
    ha (smooth_free (regular_without h (m-1)) hm)
  have hr := ((ha h.curvature).mul (hf.sub hg)).const_mul ((m:ℝ) * ((m:ℝ)-1) * d.profiles.n)
  refine (hr.congr_of_eventuallyEq ?_).deriv
  filter_upwards [h.isOpen.mem_nhds hl] with t ht
  rw [rho_eq h hm h5 ht, mul_assoc _ (d.k t)]
  rfl

theorem deltaC_eq (d : PressureData) (hm : 2 ≤ m) (h5 : m ≤ 5) {i : ℕ}
    (hi : 2 ≤ i) (him : i < m) (l : ℝ) : deltaC d m i l = rho d m i l / ((m:ℝ)+1) := by
  rw [deltaC, C, C, shape_eq _ hm, shape_eq _ hm, column_trial d hm _ him, column_trial _ hm _ him]
  simp only [ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1),
    zero_div, add_zero]
  exact direct d hm h5 him l

theorem deltaQ_eq (h : d.RegularOn J) (hm : 2 ≤ m) (h5 : m ≤ 5) (hl : l ∈ J) :
    deltaQ d m l = (((m:ℝ)-1) * d.profiles.n * rho d m 0 l + deriv (rho d m 1) l -
      2 * d.pD l * rho d m 1 l) / ((m:ℝ)+1) := by
  have hk := (h.positive l hl).ne'
  have h0 : 0 < m := by omega
  rw [deltaQ, Q, Q, C, C, shape_eq _ hm, shape_eq _ hm, column_trial d hm _ h0,
    column_trial _ hm _ h0, ite_eq_left rfl, ite_eq_left rfl]
  change (_ * d.profiles.n) * (_ + var0 d m (chosen d m) l / _) -
    (_ * d.profiles.n) * (_ + var0 (d.without (m-1)) m (chosen (d.without (m-1)) m) l / _) = _
  rw [← mul_sub, add_sub_add_comm, direct d hm h5 h0, rho_deriv h hm h5 hl,
    rho_eq h hm h5 hl, var0, var0, PressureData.pD, PressureData.x]
  generalize chosen (d.without (m-1)) m = g
  simp only [PressureData.without]
  field_simp
  ring

end

end QS.DiskRows
