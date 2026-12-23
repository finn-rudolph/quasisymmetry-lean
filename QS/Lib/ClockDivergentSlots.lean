module

public import QS.Lib.ClockDivergentWave
public import QS.Proofs.ClockDiskInputCharts
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Match the checked slot lists to the scaled P4 and quartic rows.
Only slots absent by hypothesis or by the proven cubic increment are
zeroed. In particular P and p are distinguished at every derivative. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Packed IntegerJet Coeffs PressurePlace.DiskWeight Rates
open LaurentSeries TaylorField Pressure

noncomputable section

variable {u : Curve} {w : EndPlace u} {J : IntegerJet w 1 3} {t b : ℂ}

def pilot (u : Curve) := masked u.d u.s

def scaledPilot (u : Curve) := scaled divergent u.k⁻¹ (pilot u)
def scaledFour (u : Curve) := scaled divergent u.k⁻¹ (omit3 u.diskVars)

theorem pilot_eq (u : Curve) {i : ℕ} (hi : i ≠ 23 ∧ i ≠ 24) :
    pilot u i = jetVars u.d u.s i := by simp [pilot,masked,hi.1,hi.2]

theorem pilot_fixed {i : ℕ} (hl : 25 ≤ i) (hi : i < 39) :
    scaledPilot u i = c (env J t b i) := by
  have he : grade divergent i = 0 := by interval_cases i <;> rfl
  rw [scaledPilot,scaled,he,pow_zero,ite_eq_right (by omega),one_mul,one_mul,pilot_eq u (by omega)]
  interval_cases i <;> exact taylor_const _ _

theorem pilot_p (u : Curve) {i : ℕ} (hl : 5 ≤ i) (hi : i < 12) :
    scaledPilot u i = (derivative ℂ)^[i-5] u.p := by
  have he : grade divergent i = 0 := by interval_cases i <;> rfl
  rw [scaledPilot,scaled,he,pow_zero,ite_eq_right (by omega),one_mul,one_mul,pilot_eq u (by omega)]
  have hh := jet_p u.d u.s (i-5) (by omega)
  rw [show 5+(i-5) = i by omega] at hh
  rw [hh,← Tilt.taylor_iter]
  rfl

theorem pilot_Y {i : ℕ} (hl : 12 ≤ i) (hi : i < 19) :
    scaledPilot u i = J.H * (derivative ℂ)^[i-12] u.Y := by
  have he : grade divergent i = 1 := by interval_cases i <;> rfl
  rw [scaledPilot,scaled,he,pow_one,ite_eq_right (by omega),mul_one,pilot_eq u (by omega)]
  have hh := jet_Y u.d u.s (i-12) (by omega)
  rw [show 12+(i-12) = i by omega] at hh
  rw [hh,← Tilt.taylor_iter,IntegerJet.H,pow_one]
  rfl

theorem common_slots (u : Curve) {i : ℕ} (hi : i < 31 ∨ (35 ≤ i ∧ i < 39)) :
    scaledFour u i = scaledPilot u i ∧ quartic i = slots i := by
  have he : omit3 u.diskVars i = pilot u i := by
    have hu : i < 39 := by omega
    interval_cases i <;> first | rfl | omega
  rw [scaledFour,scaledPilot,scaled,scaled,he]
  refine ⟨rfl,?_⟩
  unfold quartic
  split_ifs <;> first | rfl | omega

namespace Frame

variable (h : Frame J t b)
include h

theorem basic (i : ℕ) (hi : i < 5) : J.Fits (env J t b) (slots i) (scaledPilot u i) := by
  interval_cases i
  · change J.Fits _ (scalar (const 1)) (u.k⁻¹^1*1*u.k)
    rw [pow_one,mul_one,inv_mul_cancel₀ u.nk]
    exact IntegerJet.Fits.one J _
  · change J.Fits _ (scalar (const 1)) (u.k⁻¹^0*(u.k⁻¹)⁻¹*jetVars u.d u.s 1)
    rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,pow_zero,one_mul,inv_inv,
      mul_inv_cancel₀ u.nk]
    exact IntegerJet.Fits.one J _
  · change J.Fits _ (scalar (v 2)) (u.k⁻¹^0*1*jetVars u.d u.s 2)
    rw [pow_zero,one_mul,one_mul,jet_n]
    exact scalar_fits J (var _ 2)
  · change J.Fits _ (scalar (v 3)) (u.k⁻¹^0*1*jetVars u.d u.s 3)
    rw [pow_zero,one_mul,one_mul,jet_n_inv,← map_inv₀]
    exact scalar_fits J (var _ 3)
  · change J.Fits _ Divergent.tilt (u.k⁻¹^0*1*u.x)
    rw [pow_zero,one_mul,one_mul]
    exact h.tilt_fits

theorem modes (i : ℕ) (hl : 19 ≤ i) (hi : i < 25) :
    J.Fits (env J t b) (slots i) (scaledPilot u i) := by
  have hz := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.absent
  interval_cases i
  · change J.Fits _ Coeffs.zero (u.k⁻¹^2*1*taylorAt (u.d.modes.a 1 1) u.s)
    rw [hz.1,mul_zero]
    exact zero_fits J _
  · change J.Fits _ Coeffs.zero (u.k⁻¹^2*1*taylorAt (u.d.modes.b 1 1) u.s)
    rw [hz.2,mul_zero]
    exact zero_fits J _
  · change J.Fits _ cosine (u.k⁻¹^3*1*u.cosMode 2 2)
    rw [mul_one,inv_pow,inv_mul_eq_div,pow_succ]
    exact h.cos_fits
  · change J.Fits _ sine (u.k⁻¹^3*1*u.sinMode 2 2)
    rw [mul_one,inv_pow,inv_mul_eq_div,pow_succ]
    exact h.sin_fits
  all_goals
    change J.Fits _ Coeffs.zero (u.k⁻¹^4*1*0)
    rw [mul_zero]
    exact zero_fits J _

theorem pilot_fits (i : ℕ) (hi : i < 39) : J.Fits (env J t b) (slots i) (scaledPilot u i) := by
  by_cases h₅ : i < 5
  · exact h.basic i h₅
  by_cases h₁₂ : i < 12
  · rw [pilot_p _ (by omega) h₁₂,slots,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left h₁₂]
    exact h.p_fits _
  by_cases h₁₉ : i < 19
  · rw [pilot_Y (J := J) (by omega) h₁₉,slots,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right h₁₂,ite_eq_left h₁₉]
    exact h.Y_fits _
  by_cases h₂₅ : i < 25
  · exact h.modes i (by omega) h₂₅
  rw [pilot_fixed (J := J) (t := t) (b := b) (by omega) hi]
  have hs : slots i = scalar (v i) := by unfold slots; split_ifs <;> first | rfl | omega
  rw [hs]
  exact scalar_fits J (var _ i)

/-- Strengths moved from 31–34 to 44–47 retain their values and weights. -/
theorem late_strengths {i : ℕ} (hl : 44 ≤ i) (hi : i < 48) :
    J.Fits (env J t b) (quartic i) (scaledFour u i) := by
  have he : omit3 u.diskVars i = pilot u (i-13) := by interval_cases i <;> rfl
  have hd : grade divergent i = grade divergent (i-13) := by interval_cases i <;> rfl
  have hv : scaledFour u i = scaledPilot u (i-13) := by
    rw [scaledFour,scaledPilot,scaled,scaled,hd,he,ite_eq_right (by omega),ite_eq_right (by omega)]
  have hs : quartic i = slots (i-13) := by unfold quartic; split_ifs <;> first | omega | rfl
  rw [hv,hs]
  exact h.pilot_fits _ (by omega)

theorem top_jets {i : ℕ} (hl : 42 ≤ i) (hi : i < 44) :
    J.Fits (env J t b) (quartic i) (scaledFour u i) := by
  interval_cases i
  · have he : scaledFour u 42 = (derivative ℂ)^[7] u.p := by
      change u.k⁻¹^0*1*(derivative ℂ)^[7] u.p = _
      rw [pow_zero,one_mul,one_mul]
    rw [he,show quartic 42 = axial false 7 from rfl]
    exact h.p_fits 7
  · have he : scaledFour u 43 = J.H*(derivative ℂ)^[7] u.Y := by
      change u.k⁻¹^1*1*(derivative ℂ)^[7] u.Y = _
      rw [IntegerJet.H,pow_one,pow_one,mul_one]
    rw [he,show quartic 43 = axial true 7 from rfl]
    exact h.Y_fits 7

theorem four_fits (i : ℕ) (hi : i < 48) : J.Fits (env J t b) (quartic i) (scaledFour u i) := by
  by_cases hc : i < 31 ∨ (35 ≤ i ∧ i < 39)
  · rw [(common_slots u hc).1,(common_slots u hc).2]
    exact h.pilot_fits _ (by omega)
  by_cases h₄₄ : 44 ≤ i
  · exact h.late_strengths h₄₄ hi
  by_cases h₄₂ : 42 ≤ i
  · exact h.top_jets h₄₂ (by omega)
  by_cases h₃₉ : i = 39
  · subst i
    change J.Fits _ (scalar (v 39)) (u.k⁻¹^0*1*c (u.d.profiles.b 4 0))
    rw [pow_zero,one_mul,one_mul]
    exact scalar_fits J (var _ 39)
  have he : i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 40 ∨ i = 41 := by omega
  have hz : omit3 u.diskVars i = 0 ∧ quartic i = Coeffs.zero := by
    rcases he with (rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨rfl,rfl⟩
  rw [scaledFour,scaled,hz.1,mul_zero,hz.2]
  exact zero_fits J _

end Frame

end

end QS.ClockCurve.Curve.Divergent
