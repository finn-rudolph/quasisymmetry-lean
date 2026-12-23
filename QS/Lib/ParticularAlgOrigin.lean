module

public import QS.Lib.ParticularAlgBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The positive Euler weights in the independent tilt test. We work
in the original series field, at a separate valuation over k = 0. -/

@[expose] public section

namespace QS.ParticularAlg

open LaurentSeries TaylorField

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

structure Origin (k : Germ) (D : Derivation ℂ Germ Germ) (v : Valuation Germ Γ) : Prop where
  nonzero : k ≠ 0
  euler : D k = k
  constants : ∀ f, D f = 0 → ∃ c : ℂ, f = algebraMap ℂ Germ c
  bounded : ∀ c : ℂ, v (algebraMap ℂ Germ c) ≤ 1
  small : v k < 1

variable {k w x y z A B : Germ} {D : Derivation ℂ Germ Germ} {v : Valuation Germ Γ}

theorem relative_constants (hw : w ≠ 0) (f : Germ) (hf : relative w f = 0) :
    ∃ c : ℂ, f = algebraMap ℂ Germ c := by
  refine ⟨f.coeff 0, ?_⟩
  rw [LaurentSeries.algebraMap_apply, ← TaylorField.derivative_eq_zero_iff]
  rw [relative_apply] at hf
  exact (div_eq_zero_iff.mp hf).resolve_right hw

namespace Origin

theorem d_pow (o : Origin k D v) (n : ℕ) : D (k^n) = n * k^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, o.euler, ih, Nat.cast_succ, smul_eq_mul, smul_eq_mul]
    ring

theorem d_sq (D : Derivation ℂ Germ Germ) (x : Germ) : D (x^2) = 2 * x * D x := by
  rw [pow_two, D.leibniz, smul_eq_mul]
  ring

theorem res_weight (o : Origin k D v) {n : ℕ} (hn : 0 < n)
    (he : 2 * D x = n * x) : Res D v x 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hx : D (x^2 / k^n) = 0 := by
    rw [D.leibniz_div, o.d_pow, d_sq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (k^n)⁻¹ ^ 2 * k^n * x * he
  obtain ⟨c, hc⟩ := o.constants _ hx
  have hsmall : v x < 1 := by
    have hv := o.bounded c
    rw [← hc, map_div₀, map_pow, map_pow,
      div_le_one₀ (pow_pos (v.pos_iff.mpr o.nonzero) n)] at hv
    by_contra! h
    exact (pow_lt_one₀ zero_le o.small hn.ne').not_ge ((one_le_pow₀ h).trans hv)
  apply Res.of_small
  refine .eigen hsmall (n / 2) ?_
  rw [map_div₀, map_natCast, map_ofNat]
  field_simp
  linear_combination he

theorem res_quotient (o : Origin k D v) {n : ℕ} (hn : 0 < n)
    (he : 2 * (y * D x - x * D y) = n * (x * y)) : Res D v (x / y) 0 := by
  apply o.res_weight hn
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  by_cases h : y = 0
  · simp [h]
  field_simp
  linear_combination he

theorem bound (o : Origin k D v) {b : ℂ} (hb : 0 ≤ b.re)
    (hA : Res D v A 1) (hB : Res D v B b) (he : A * D z = B * z)
    (ha : z ∈ alg k) : v z ≤ 1 :=
  bounded_of_log hb o.bounded o.small o.nonzero o.euler he hA hB
    (mem_algebraicClosure_iff.mp ha)

theorem strict (o : Origin k D v) {b : ℂ} (hb : 1 ≤ b.re)
    (hA : Res D v A 1) (hB : Res D v B b) (he : A * D z = B * z)
    (ha : z ∈ alg k) : v z < 1 := by
  have h : A * D (z / k) = (B - A) * (z / k) := by
    rw [D.leibniz_div, o.euler, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hk := o.nonzero
    field_simp
    linear_combination he
  have hl := o.bound (b := b - 1) (by simpa) hA (hB.sub hA) h (div_mem ha (self_mem k))
  rw [map_div₀, div_le_one₀ (v.pos_iff.mpr o.nonzero)] at hl
  exact hl.trans_lt o.small

end Origin

end

end QS.ParticularAlg
