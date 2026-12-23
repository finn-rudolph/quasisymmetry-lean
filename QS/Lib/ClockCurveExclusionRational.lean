module

public import QS.Lib.ClockCurveExclusionCurve
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transport jets to rational functions in a single exponential.
The lift and polynomial calculation follow ParticularAlgRational
and ActiveClockFieldDeriv respectively. -/

@[expose] public section

namespace QS.ClockCurve.Rational

open TaylorField Polynomial IntermediateField ActiveClock
open scoped LaurentSeries

noncomputable section

abbrev Rat := RatFunc ℂ
abbrev C₀ := algebraMap ℂ Rat
abbrev X₀ := (RatFunc.X : Rat)
abbrev fromPoly := algebraMap ℂ[X] Rat

def flow (τ : ℂ) (f : Rat) :=
  (fromPoly (derivative f.num)*fromPoly f.denom - fromPoly f.num*fromPoly (derivative f.denom)) /
    (fromPoly f.denom)^2 * (C₀ τ*X₀)

structure Eigen (τ : ℂ) (z : Ser) : Prop where
  speed : LaurentSeries.derivative ℂ z = c τ * z
  tr : Transcendental ℂ z

theorem eigen_of_ne {τ : ℂ} {z : Ser} (he : LaurentSeries.derivative ℂ z = c τ*z)
    (ht : τ ≠ 0) (hz : z ≠ 0) : Eigen τ z := by
  refine ⟨he,?_⟩
  intro ha
  have hb := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ Ser),IntermediateField.mem_bot] at hb
  obtain ⟨t,ht'⟩ := hb
  have hx := (algebraMap_C t).symm.trans ht'
  have h := mul_ne_zero ((map_ne_zero c).mpr ht) hz
  apply h
  rw [← he,← hx,TaylorField.derivative_C]

variable {τ : ℂ} {z : Ser}

def atPhase (h : Eigen τ z) : Rat →ₐ[ℂ] Ser :=
  RatFunc.liftAlgHom (aeval z)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp h.tr))

variable (h : Eigen τ z)

theorem at_poly (p : ℂ[X]) : atPhase h (fromPoly p) = aeval z p := by
  unfold atPhase
  simpa using RatFunc.liftAlgHom_apply_div (aeval z)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp h.tr)) p 1

theorem at_X : atPhase h X₀ = z := by
  rw [X₀,← RatFunc.algebraMap_X,at_poly,aeval_X]

theorem at_C (t : ℂ) : atPhase h (C₀ t) = c t :=
  ((atPhase h).commutes t).trans (algebraMap_C _)

theorem polyD (p : ℂ[X]) :
    LaurentSeries.derivative ℂ (aeval z p) =
    aeval z (derivative p) * LaurentSeries.derivative ℂ z := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,algebraMap_C,TaylorField.derivative_C,Polynomial.derivative_C,map_zero,zero_mul]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,derivative_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,derivative_X,mul_one,map_add,
      map_mul,map_mul _ (derivative _),aeval_X,TaylorField.derivative_mul,ih]
    ring

theorem at_D (f : Rat) :
    atPhase h (flow τ f) = LaurentSeries.derivative ℂ (atPhase h f) := by
  have hn : aeval z f.denom ≠ 0 := by
    exact fun he => RatFunc.denom_ne_zero f ((transcendental_iff_injective.mp h.tr)
      (he.trans (map_zero _).symm))
  have he : atPhase h f = aeval z f.num / aeval z f.denom := by
    rw [← at_poly h,← at_poly h,← map_div₀,RatFunc.num_div_denom]
  rw [he,div_eq_mul_inv,TaylorField.derivative_mul,derivative_inv hn,polyD,polyD,h.speed]
  simp only [flow,map_mul,map_sub,map_div₀,map_pow,at_poly,at_C,at_X]
  field_simp
  ring

theorem at_iter (f : Rat) (i : ℕ) :
    atPhase h ((flow τ)^[i] f) =
    (LaurentSeries.derivative ℂ)^[i] (atPhase h f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',at_D,ih]

end

end QS.ClockCurve.Rational
