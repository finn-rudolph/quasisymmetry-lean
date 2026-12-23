module

public import QS.Proofs.TransverseAlgFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Cancellation at a nonresonant exponent. The generalized eigenspace hypothesis is used one
coefficient at a time. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [Algebra ℂ F] {L : Derivation ℂ F F} {f g : F} {i : ℤ}

theorem stop_log (h : Ends L f) : Ends L (L f) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',hm,map_zero]⟩

theorem cancel_shift (h : Ends L f) (hi : i ≠ 0) (e : shift L i f = 0) : f = 0 := by
  obtain ⟨m,hm⟩ := h
  exact nil_cancel L hi e hm

theorem cancel_log (h : Ends L f) (hi : i ≠ 0) (e : shift L i f = g)
    (hg : L g = 0) : L f = 0 :=
  cancel_shift (stop_log h) hi (by rw [← shift_diff,e,hg])

theorem shift_one (h : Ends L f) (e : shift L 1 f = g)
    (hg : L g = 0) : f = g := by
  have t := cancel_log h (by decide) e hg
  simpa [shift,t] using e

theorem shift_two (h : Ends L f) (e : shift L 2 f = g)
    (hg : L g = 0) : 2*f = g := by
  have t := cancel_log h (by decide) e hg
  simpa [shift,t] using e

theorem log_real [Algebra ℝ F] [IsScalarTower ℝ ℂ F] (L : Derivation ℂ F F)
    (a : ℝ) : L (algebraMap ℝ F a) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ F]
  exact L.map_algebraMap _

theorem log_inv (L : Derivation ℂ F F) {a : F} (e : L a = 0) : L a⁻¹ = 0 := by
  by_cases h : a = 0
  · rw [h,inv_zero,map_zero]
  have t := congrArg L (mul_inv_cancel₀ h)
  rw [L.leibniz,e,smul_zero,add_zero,smul_eq_mul,L.map_one_eq_zero] at t
  exact (mul_eq_zero.mp t).resolve_left h

theorem log_num (L : Derivation ℂ F F) (n : ℕ) [n.AtLeastTwo] : L (OfNat.ofNat n) = 0 :=
  L.map_natCast n

theorem log_frac (L : Derivation ℂ F F) (n : ℕ) [n.AtLeastTwo] :
    L ((OfNat.ofNat n : F)⁻¹) = 0 := log_inv L (log_num L n)

end

end QS.RankTransverse.V.Fast
