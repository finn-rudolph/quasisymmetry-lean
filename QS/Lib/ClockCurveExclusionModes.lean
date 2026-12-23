module

public import QS.Lib.ClockCurveExclusionCurve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp

/-! Signed modes and the single phase. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField Pressure ActiveClock IntermediateField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve) {j m : ℕ}

theorem Dzpow (m : ℕ) :
    derivative ℂ (u.z ^ m) = c (Complex.I * (m * u.n)) * u.z ^ m := by
  cases m with
  | zero => rw [pow_zero, derivative_one, Nat.cast_zero, zero_mul, mul_zero, map_zero, zero_mul]
  | succ m =>
    rw [derivative_pow, u.Dz, pow_succ]
    simp only [map_mul c, map_natCast c, Nat.cast_succ, map_add c, map_one c]
    ring

/-- Coefficient of the cosine at the growing frequency, including the
normalization by 2 used in the full-speed equations. -/
def amp (j m : ℕ) : ℂ :=
  ((u.cosMode j m + c Complex.I * u.sinMode j m) * (u.z ^ m)⁻¹).coeff 0 / 2

theorem plus (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.cosMode j m + c Complex.I * u.sinMode j m = c (2 * u.amp j m) * u.z ^ m := by
  obtain ⟨t, ht⟩ := eigen_multiple (pow_ne_zero m u.nz) (u.Dzpow m)
    (oscillator_eigen u.hr u.hs hj hm)
  change u.cosMode j m + c Complex.I * u.sinMode j m = c t * u.z ^ m at ht
  rw [amp, ht, mul_inv_cancel_right₀ (pow_ne_zero m u.nz), mul_div_cancel₀ _ two_ne_zero]
  simp [c, HahnSeries.C_apply]

theorem minus (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.cosMode j m - c Complex.I * u.sinMode j m =
      c (2 * conj (u.amp j m)) * u.z⁻¹ ^ m := by
  have ht := congrArg laurentConj (u.plus hj hm)
  rw [map_add, map_mul, map_mul, map_pow, u.phase.star, conj_c, conj_c, map_mul (starRingEnd ℂ),
    map_ofNat (starRingEnd ℂ), Complex.conj_I, map_neg,
    cosMode, sinMode, conj_jet, conj_jet] at ht
  rw [← ht, cosMode, sinMode]
  ring

theorem amp_ne (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.amp j m ≠ 0 ↔ u.present j m := by
  constructor
  · intro hn
    by_contra ha
    obtain ⟨ha', hb'⟩ := inactive_zero u.hr u.hs hj hm ha
    apply hn
    simp [amp, cosMode, sinMode, ha', hb']
  · intro ha hz
    have ht := u.plus hj hm
    rw [hz, mul_zero, map_zero, zero_mul] at ht
    exact active_eigen_ne u.hr u.hs hj hm ha ht

theorem pair_mem (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.cosMode j m ∈ adjoin ℂ {u.z} ∧ u.sinMode j m ∈ adjoin ℂ {u.z} := by
  have hz := mem_adjoin_simple_self ℂ u.z
  apply phases_mem
  · rw [u.plus hj hm]
    exact mul_mem (C_mem _ _) (pow_mem hz _)
  · rw [u.minus hj hm]
    exact mul_mem (C_mem _ _) (pow_mem (inv_mem hz) _)

theorem clock_alg : IsAlgebraic (adjoin ℂ {u.z}) (u.d.clockAt u.s) := by
  obtain ⟨j, m, hj, hm, ha⟩ := u.active
  have hj := hj.trans u.le_four
  obtain ⟨h₁, h₂⟩ := u.pair_mem hj hm
  exact clock_of_pair_mem u.hr u.hc u.hs hj hm ha h₁ h₂

private theorem finite_alg {F K : Type*} [Field F] [Field K] [Algebra F K]
    {B : IntermediateField F K} (h : FiniteDimensional F B) {y : K} (hy : y ∈ B) :
    IsAlgebraic F y :=
  mem_algebraicClosure_iff.mp (le_algebraicClosure' F K (L := B) (fun x => IsAlgebraic.of_finite F x) hy)

theorem algebraic {y : Ser} (hy : y ∈ adjoin (u.d.clockField u.s)
    {taylorAt u.d.k u.s, taylorAt u.d.σ u.s, taylorAt u.d.τ u.s}) :
    IsAlgebraic (adjoin ℂ {u.z}) y := by
  have hu : ∀ t ∈ u.d.clockField u.s, IsAlgebraic (adjoin ℂ {u.z}) t := by
    apply algebraic_adjoin_le
    rintro _ rfl
    exact u.clock_alg
  apply algebraic_descend hu
  exact finite_alg u.finite.1 hy

end

end QS.ClockCurve.Curve
