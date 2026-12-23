module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A product of smooth functions with a nonzero finite jet has a
nonzero finite jet. This avoids evaluating a determinant's order explicitly. -/

@[expose] public section

namespace QS.FrontierSeq

open Filter Topology
open scoped ContDiff

structure Visible (f : ℝ → ℂ) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  ne : ∃ j : ℕ, iteratedDeriv j f 0 ≠ 0

namespace Visible

variable {f g : ℝ → ℂ}

theorem of_ne (h : ContDiffAt ℝ ∞ f 0) (h0 : f 0 ≠ 0) : Visible f :=
  ⟨h,0,by simpa⟩

theorem of_simple (h : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = 0 → deriv f 0 ≠ 0) : Visible f := by
  by_cases he : f 0 = 0
  · exact ⟨h,1,by simpa using h0 he⟩
  exact of_ne h he

theorem mul (hf : Visible f) (hg : Visible g) : Visible (fun y => f y * g y) := by
  classical
  let m := Nat.find hf.ne
  let n := Nat.find hg.ne
  have hm : iteratedDeriv m f 0 ≠ 0 := Nat.find_spec hf.ne
  have hn : iteratedDeriv n g 0 ≠ 0 := Nat.find_spec hg.ne
  refine ⟨hf.smooth.mul hg.smooth,m+n,?_⟩
  change iteratedDeriv (m+n) (f*g) 0 ≠ 0
  rw [iteratedDeriv_mul (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp)),
    Finset.sum_eq_single m]
  · rw [Nat.add_sub_cancel_left]
    exact mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') hm) hn
  · intro j hj hjm
    rcases lt_or_gt_of_ne hjm with h|h
    · have he := not_not.mp (Nat.find_min hf.ne (show j < m from h))
      rw [he,mul_zero,zero_mul]
    · have hn' : m+n-j < n := by have := Finset.mem_range.mp hj; omega
      have he := not_not.mp (Nat.find_min hg.ne hn')
      rw [he,mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem pow (hf : Visible f) (n : ℕ) : Visible (fun y => f y ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact of_ne contDiffAt_const one_ne_zero
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem congr (hf : Visible f) (h : f =ᶠ[𝓝 0] g) : Visible g := by
  obtain ⟨i,hi⟩ := hf.ne
  exact ⟨hf.smooth.congr_of_eventuallyEq h.symm,i,by rwa [← h.iteratedDeriv_eq i]⟩

end Visible

end QS.FrontierSeq
