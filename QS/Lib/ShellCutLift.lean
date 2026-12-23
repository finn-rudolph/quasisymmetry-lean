module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.NormNum

/-! Transfer a finite spanning test modulo 31 to the rationals.
Only the dimension bound transfers. Keep the integral lattice of
the columns until the very last step. -/

public section

namespace QS.IndependentClock.Shell.CutTest

open scoped Pointwise

/-- Let M be the integral span of the columns, W the rational target
space. If M lies in W + 31 M then M lies in W. The determinant trick
gives an integer congruent to one modulo 31 taking M into W. -/
theorem lift_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) (M : Submodule ℤ V) (hf : M.FG)
    (h : M ≤ W.restrictScalars ℤ ⊔ Ideal.span {(31 : ℤ)} • M) :
    M ≤ W.restrictScalars ℤ := by
  obtain ⟨r, hr, hmul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hf le_rfl h
  have hn : r ≠ 0 := by
    intro e
    rw [Ideal.mem_span_singleton, e] at hr
    norm_num at hr
  intro v hv
  have hrv : r • v ∈ W := hmul (Set.smul_mem_smul_set hv)
  have hq : (r : ℚ) • v ∈ W := by rw [Int.cast_smul_eq_zsmul]; exact hrv
  have h' := W.smul_mem (r : ℚ)⁻¹ hq
  rw [inv_smul_smul₀ (by exact_mod_cast hn)] at h'
  exact h'

end QS.IndependentClock.Shell.CutTest
