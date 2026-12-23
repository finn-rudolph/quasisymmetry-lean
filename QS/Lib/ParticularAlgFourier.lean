module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite Laurent sum on one frequency lattice. We keep all active
powers, so the clock itself need never belong to the coefficient field.
The pairwise power identities suffice to prevent cancellation at a pole. -/

@[expose] public section

namespace QS.ParticularAlg

noncomputable section

/-- Nonzero harmonics in a field over the complex constants. The phase
relations hold for powers of any common clock and pass to specializations
on which all the active powers and their inverses are defined. -/
structure Spectrum (K : Type*) [Field K] where
  support : Finset ℤ
  c : ℂ
  amplitude : ℤ → ℂ
  phase : ℤ → K
  active : ∀ i ∈ support, amplitude i ≠ 0
  opposite : ∀ i ∈ support, -i ∈ support
  unit : ∀ i ∈ support, phase i * phase (-i) = 1
  powers : ∀ i ∈ support, ∀ j ∈ support, phase i ^ j = phase j ^ i

namespace Spectrum

variable {K : Type*} [Field K] [Algebra ℂ K] (a : Spectrum K)

def term (i : ℤ) : K := algebraMap ℂ K (a.amplitude i) * a.phase i

def value : K := algebraMap ℂ K a.c + ∑ i ∈ a.support, a.term i

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- Bounding constants suffices, since the inverse of a nonzero constant
is also a constant. -/
theorem val_const (hv : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) {c : ℂ} (hc : c ≠ 0) :
    v (algebraMap ℂ K c) = 1 := by
  apply le_antisymm (hv c)
  calc
    1 = v (algebraMap ℂ K c) * v (algebraMap ℂ K c⁻¹) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    _ ≤ v (algebraMap ℂ K c) * 1 := mul_le_mul_of_nonneg_left (hv _) zero_le
    _ = _ := mul_one _

theorem val_term (hv : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1)
    {i : ℤ} (hi : i ∈ a.support) : v (a.term i) = v (a.phase i) := by
  rw [term, map_mul, val_const v hv (a.active i hi), one_mul]

/-- At any pole of an active power, precisely one term dominates the sum. -/
theorem val_phase_le (hv : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1)
    {i : ℤ} (hi : i ∈ a.support) :
    v (a.phase i) ≤ max 1 (v a.value) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image a.support (fun k => v (a.phase k)) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  rcases le_or_gt (v (a.phase j)) 1 with h | h
  · exact h.trans (le_max_left _ _)
  have hsum : v (∑ k ∈ a.support, a.term k) = v (a.phase j) := by
    refine (v.map_sum_eq_of_lt (f := a.term) hj ?_).trans (a.val_term v hv hj)
    intro k hk
    obtain ⟨hk, hne⟩ := Finset.mem_sdiff.mp hk
    rw [a.val_term v hv hk, a.val_term v hv hj]
    refine lt_of_le_of_ne (hmax k hk) ?_
    intro he
    have he' := congrArg v (a.powers j hj k hk)
    rw [map_zpow₀, map_zpow₀, he] at he'
    exact hne (Finset.mem_singleton.mpr ((zpow_right_strictMono₀ h).injective he'))
  apply le_max_of_le_right
  unfold value
  rw [v.map_add_eq_of_lt_right (lt_of_le_of_lt (hv _) (hsum.symm ▸ h)), hsum]

/-- Every constant linear combination of the harmonics has at most the
pole of the original sum. In particular this applies to every derivative. -/
theorem val_sum_le (hv : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) (b : ℤ → ℂ) :
    v (∑ i ∈ a.support, algebraMap ℂ K (b i) * a.phase i) ≤ max 1 (v a.value) := by
  apply v.map_sum_le
  intro i hi
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hv _)).trans (a.val_phase_le v hv hi)

end Spectrum

end

end QS.ParticularAlg
