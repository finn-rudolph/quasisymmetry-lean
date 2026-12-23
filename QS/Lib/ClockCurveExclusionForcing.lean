module

public import QS.Lib.ClockCurveExclusionWave
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Both components of both oscillators on the real chart. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock TaylorField LaurentSeries
open scoped ComplexConjugate

noncomputable section

structure RealForcing (u : Curve) (L m : ℂ) (t Z : Ser) : Prop where
  a : c u.n*u.cosMode 1 1 = 8*c u.g*c (u.first L)*Z
  b : c u.n*u.sinMode 1 1 = -8*c u.g*c (u.first L)*(t-1/2)
  c₂ : c u.n*u.cosMode 2 2 = -8*c u.g*c u.second*(t-1/2)*Z
  d : c u.n*u.sinMode 2 2 = 8*c u.g*c u.second*((t-1/2)^2-(c m+1/4)/2)

variable {u : Curve} {r L m : ℂ} {t Z : Ser}

theorem Coeff.unforced (h : u.Coeff r L) (ha : u.NoEarly) :
    u.RealForcing L m t Z := by
  have h₁ := not_ne_iff.mp (mt h.first_ne.mp ha.1)
  have h₂ := not_ne_iff.mp (mt h.second_ne.mp ha.2.1)
  obtain ⟨h₃,h₄⟩ := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha.1
  obtain ⟨h₅,h₆⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) ha.2.1
  constructor <;> simp [cosMode,sinMode,h₁,h₂,h₃,h₄,h₅,h₆]

theorem Chart.real_L (h : u.Chart r L) (hg : conj u.g = u.g) : conj L = L := by
  have he := h.real_S
  rw [S,map_mul,map_sub,map_one,hg] at he
  exact sub_left_inj.mp (mul_left_cancel₀ h.ng he)

theorem Chart.forcing (h : u.Chart r L) (hg : conj u.g = u.g) :
    u.RealForcing L (depth r) (u.wave r) (u.quadWave r) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hD : conj u.D₀ = u.D₀ := by rw [u.star_D,u.real_g.mp hg,mul_zero,sub_zero]
  have hf : conj (u.first L) = u.first L := by
    simp only [first,map_sub,map_add,map_mul,map_ofNat,map_one,hg,hD,h.real_L hg]
  have hs : conj u.second = u.second := by
    simp only [second,map_sub,map_add,map_mul,map_ofNat,map_one,map_pow,map_neg,hg,hD]
  have h₁ := u.phase_pair (r := r) (b := -2*u.g*u.first L) (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
    (by linear_combination h.a)
  have h₂ := u.phase_pair (r := r) (b := u.g*u.second/2) (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
    (by linear_combination h.b/2)
  simp only [map_mul (starRingEnd ℂ),map_neg (starRingEnd ℂ),map_ofNat (starRingEnd ℂ),
    map_div₀ (starRingEnd ℂ), hg,hf,hs,pow_one,map_mul c,map_neg c,map_ofNat c,map_div₀ c] at h₁ h₂
  constructor
  · rw [h₁.1,quadWave]; ring
  · rw [h₁.2,wave]; ring
  · rw [h₂.1,wave,quadWave]; ring
  · rw [h₂.2,wave,depth,map_div₀,map_sub,map_one,map_ofNat,← u.phaseProd]
    ring

end

end QS.ClockCurve.Curve
