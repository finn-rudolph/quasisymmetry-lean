module

public import QS.Proofs.IndependentClockDimensionClock
public import QS.Lib.ActiveClockFieldRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The zero norm forces dependence. Two quadratic expressions are
eigenvectors for the opposite second harmonics, even when one vanishes.
This avoids any analytic continuation or uniqueness theorem for the germ. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock IntermediateField LaurentSeries

variable {d : PressureData} {J : Set ℝ} {s : ℝ}
variable {k x c ξ : ℂ⸨X⸩}

private theorem harmonic (hk : k ≠ 0) (hc : derivative ℂ c = 0)
    (dk : derivative ℂ k = -k * x)
    (dx : derivative ℂ x = x ^ 2 - c ^ 2 * (1 - (k ^ 4)⁻¹)) :
    derivative ℂ (k ^ 2 * (x - c) ^ 2 - c ^ 2 * (k⁻¹) ^ 2) =
      2 * c * (k ^ 2 * (x - c) ^ 2 - c ^ 2 * (k⁻¹) ^ 2) := by
  rw [map_sub, derivative_mul, derivative_mul, derivative_pow k 1, derivative_pow (x - c) 1,
    derivative_pow c 1, derivative_pow k⁻¹ 1, map_sub, derivative_inv hk, dk, dx, hc]
  field_simp
  ring

private theorem energy (hk : k ≠ 0) (hc : derivative ℂ c = 0)
    (dk : derivative ℂ k = -k * x)
    (dx : derivative ℂ x = x ^ 2 - c ^ 2 * (1 - (k ^ 4)⁻¹)) :
    derivative ℂ (k ^ 2 * (x ^ 2 - c ^ 2) - c ^ 2 * (k⁻¹) ^ 2) = 0 := by
  rw [map_sub, derivative_mul, derivative_mul, derivative_pow k 1, map_sub, derivative_pow x 1,
    derivative_pow c 1, derivative_pow k⁻¹ 1, derivative_inv hk, dk, dx, hc]
  field_simp
  ring

private theorem harmonic_mem (A : IntermediateField ℂ ℂ⸨X⸩) (hξ : ξ ≠ 0) (hm : ξ ^ 2 ∈ A)
    (dξ : derivative ℂ ξ = c * ξ) (hk : k ≠ 0) (hc : derivative ℂ c = 0)
    (dk : derivative ℂ k = -k * x)
    (dx : derivative ℂ x = x ^ 2 - c ^ 2 * (1 - (k ^ 4)⁻¹)) :
    k ^ 2 * (x - c) ^ 2 - c ^ 2 * (k⁻¹) ^ 2 ∈ A := by
  have d2 : derivative ℂ (ξ ^ 2) = 2 * c * ξ ^ 2 := by
    rw [sq, derivative_mul, dξ]
    ring
  obtain ⟨a, ha⟩ := eigen_multiple (pow_ne_zero 2 hξ) d2 (harmonic hk hc dk dx)
  rw [ha]
  exact A.mul_mem (C_mem A _) hm

/-- A formal Riccati pair on the zero locus has squared curvature in the
field of the second harmonic. Here c is the nonzero imaginary frequency. -/
theorem square_in_second_harmonic (hξ : ξ ≠ 0) (dξ : derivative ℂ ξ = c * ξ)
    (hk : k ≠ 0) (hc : derivative ℂ c = 0) (hn : c ≠ 0)
    (dk : derivative ℂ k = -k * x)
    (dx : derivative ℂ x = x ^ 2 - c ^ 2 * (1 - (k ^ 4)⁻¹)) :
    k ^ 2 ∈ adjoin ℂ {ξ ^ 2} := by
  let A := adjoin ℂ {ξ ^ 2}
  have hcA : c ∈ A := by
    rw [(derivative_eq_zero_iff c).mp hc]
    exact C_mem A _
  have he : k ^ 2 * (x ^ 2 - c ^ 2) - c ^ 2 * (k⁻¹) ^ 2 ∈ A := by
    rw [(derivative_eq_zero_iff _).mp (energy hk hc dk dx)]
    exact C_mem A _
  have hξA : ξ ^ 2 ∈ A := mem_adjoin_simple_self ℂ _
  have hplus := harmonic_mem A hξ hξA dξ hk hc dk dx
  have hneg : derivative ℂ ξ⁻¹ = -c * ξ⁻¹ := by
    rw [derivative_inv hξ, dξ]
    field_simp
  have hminus := harmonic_mem A (inv_ne_zero hξ) (by rw [inv_pow]; exact A.inv_mem hξA)
    hneg hk (by rw [map_neg, hc, neg_zero]) dk (by rw [dx]; ring)
  have hm := A.sub_mem (A.add_mem hplus hminus) (A.add_mem he he)
  have hmc : k ^ 2 * (4 * c ^ 2) ∈ A := by
    convert hm using 1
    ring
  have h4 : (4 : ℂ⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C : ℂ →+* ℂ⸨X⸩) 4]
    exact HahnSeries.C_ne_zero (by norm_num)
  have hfinal := A.div_mem hmc (A.mul_mem (ofNat_mem A 4) (pow_mem hcA 2))
  rwa [mul_div_cancel_right₀ _ (mul_ne_zero h4 (pow_ne_zero 2 hn))] at hfinal

theorem zero_square (hr : d.RegularOn J) (hs : s ∈ J) {r : ℕ} (h : TaylorRowsThrough d s r)
    (h0 : taylorAt d.Gc s = 0) :
    (taylorAt d.k s) ^ 2 ∈ adjoin ℂ {d.pairClockAt s ^ 2} := by
  obtain ⟨hp, hy⟩ := zero_norm hr hs h0
  refine square_in_second_harmonic (pairClock_ne d s) (pairClock_D d s)
    (taylor_ne_zero (hr.positive s hs).ne') (derivative_C _) (HahnSeries.C_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hr.transverse))))
    (x := taylorAt d.x s) ?_ ?_
  · rw [D_k hr hs, hp]
    ring
  · have he : (Complex.I * (|d.profiles.n| : ℝ) : ℂ) ^ 2 = -(d.profiles.n : ℂ) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, neg_one_mul]
    rw [D_x hr hs h, hy, ← map_pow _ (Complex.I * _), he, map_neg, map_pow]
    ring

/-- In particular the zero-norm implication under independence is vacuous.
Only the Riccati part of the Taylor residuals is used. -/
theorem zero_dependent (hr : d.RegularOn J) (hs : s ∈ J) {r : ℕ} (h : TaylorRowsThrough d s r)
    (h0 : taylorAt d.Gc s = 0) : IsAlgebraic (d.pairClockField s) (taylorAt d.k s) := by
  have le : adjoin ℂ {d.pairClockAt s ^ 2} ≤ d.pairClockField s :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (pow_mem (pairClock_mem d s) 2))
  exact IsAlgebraic.of_pow (by decide : 0 < 2) (algebraic_of_mem (le (zero_square hr hs h h0)))

end QS.IndependentClock
