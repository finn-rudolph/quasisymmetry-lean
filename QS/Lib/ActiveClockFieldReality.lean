module

public import QS.Lib.ActiveClockFieldReduced
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Consequences of the second and third compatibility identities over the
coefficient field. Only the actual Taylor data are conjugated. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Pressure LaurentSeries TaylorField RowLift

variable {K : Type*} [Field K] {x : ℕ → K} {j : K} {δ : Derivation ℤ K K}

structure Resonance (x : ℕ → K) (j : K) : Prop where
  sq : j ^ 2 = -1
  second : (64*x 25 - 32*x 27 + 16*x 37 + 37)*x 0 ^ 2 = 84*(x 35 ^ 2 - 3*j*x 26)
  third : 32*j*x 19*x 0 ^ 2 + 228*x 2*(x 35 ^ 2 - 3*j*x 26) - 185*x 2*x 0 ^ 2 = 0

theorem Resonance.real [CharZero K] (h : Resonance x j) (m : Model x δ)
    (c : K →+* K) (hc : ∀ i, c (x i) = x i) (hj : c j = -j) :
    x 19 = 0 ∧ x 20 = 0 ∧ δ (x 0) = 0 := by
  have hk := left_ne_zero_of_mul (m.guard_k ▸ (one_ne_zero : (1 : K) ≠ 0) : x 0 * x 1 ≠ 0)
  have hn := left_ne_zero_of_mul (m.guard_nu ▸ (one_ne_zero : (1 : K) ≠ 0) : x 2 * x 3 ≠ 0)
  have hj' : j ≠ 0 := by
    intro he
    have h' := h.sq
    rw [he] at h'
    norm_num at h'
  have h₂ := congrArg c h.second
  have h₃ := congrArg c h.third
  simp only [map_add, map_mul, map_sub, map_ofNat, map_pow, map_zero, hc, hj] at h₂ h₃
  have h₀ : x 26 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (504 : K) ≠ 0) hj')
    linear_combination h.second - h₂
  have h₄ := h.third
  rw [h₀, mul_zero, sub_zero] at h₃ h₄
  have ha : x 19 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (64 : K) ≠ 0) hj')
      (pow_ne_zero 2 hk))
    linear_combination h₄ - h₃
  have hb := m.d_a
  rw [ha, map_zero] at hb
  have hh : 228*x 35 ^ 2 = 185*x 0 ^ 2 := by
    apply mul_left_cancel₀ hn
    rw [ha, mul_zero, zero_mul, zero_add] at h₄
    linear_combination h₄
  have he := congrArg δ hh
  simp only [pow_two, Derivation.leibniz, show δ 228 = 0 by simpa using δ.map_natCast 228,
    show δ 185 = 0 by simpa using δ.map_natCast 185, m.d_I2] at he
  simp only [smul_eq_mul] at he
  refine ⟨ha, (mul_eq_zero.mp hb.symm).resolve_left (neg_ne_zero.mpr hn), ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (370 : K) ≠ 0) hk)
  linear_combination -he

theorem jet_conj (d : PressureData) (s : ℝ) (i : ℕ) :
    laurentConj (jetVars d s i) = jetVars d s i := by
  rw [jetVars, taylor_real, laurentConj_realToLaurent]

theorem imaginary_conj {j : ℂ⸨X⸩}
    (hj : j = HahnSeries.C Complex.I ∨ j = -HahnSeries.C Complex.I) :
    laurentConj j = -j := by
  have he : laurentConj (HahnSeries.C Complex.I) = -(HahnSeries.C Complex.I : ℂ⸨X⸩) := by
    rw [← map_neg]
    ext i
    simp only [coeff_laurentMap, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp
  rcases hj with rfl | rfl
  · exact he
  · rw [map_neg, he]

theorem resonant_end {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}
    (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    {j : ℂ⸨X⸩} (hj : j = HahnSeries.C Complex.I ∨ j = -HahnSeries.C Complex.I)
    (he : Resonance (jetVars d s) j) :
    taylorAt (d.modes.a 1 1) s = 0 ∧ taylorAt (d.modes.b 1 1) s = 0 ∧
      derivative ℂ (taylorAt d.k s) = 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  exact he.real (jet_model hr hs h) laurentConj (jet_conj d s) (imaginary_conj hj)

end QS.ActiveClock.Torsion
