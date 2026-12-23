module

public import QS.Proofs.ClockCurveExclusionElimination
public import QS.Lib.ClockCurveExclusionAbsent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Apply the three purely algebraic projections. Both origins
of the real orbit use the same final equations. -/

public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock TaylorField Rational
open scoped ComplexConjugate

variable {u : Curve} {r L m : ℂ} {t Z : Ser}

theorem Chart.nonreal_filter (h : u.Chart r L) (hg : conj u.g ≠ u.g) : False := by
  have ht := (map_ne_zero (starRingEnd ℂ)).mpr h.ng
  have hh := mul_ne_zero h.nr ((map_ne_zero (starRingEnd ℂ)).mpr h.nr)
  refine complex_elimination (params u) u.g (conj u.g) (u.S L) (radius r) u.theta (u.ratio L)
    u.nn h.ng ht hg hh (div_mul_cancel₀ _ (mul_ne_zero h.ng ht)) h.scale u.B_eq u.Δ_eq
    ?_ ?_ u.b02_eq (h.eq_W hg) (h.eq_pp hg) (complex_rows h)
  · have hp := h.profile
    unfold Curve.C₀ C₂₁ at hp
    simp only [params]
    linear_combination hp
  · have hp := congrArg (starRingEnd ℂ) h.profile
    simp only [Curve.C₀,C₂₁,map_mul,map_sub,map_add,map_pow,map_ofNat,map_one,Complex.conj_ofReal,
      Complex.conj_I] at hp
    simp only [params]
    linear_combination hp

theorem RealForcing.form (h : u.RealForcing L m t Z) :
    u.sinMode 1 1 = c (-8*u.g*u.first L/u.n)*(t-1/2) ∧
      u.sinMode 2 2 = c (8*u.g*u.second/u.n)*((t-1/2)^2-(c m+1/4)/2) := by
  have hn := u.cn
  constructor
  · rw [map_div₀,div_mul_eq_mul_div,eq_div_iff hn,mul_comm _ (c u.n),h.b]
    simp only [map_mul,map_neg,map_ofNat]
  · rw [map_div₀,div_mul_eq_mul_div,eq_div_iff hn,mul_comm _ (c u.n),h.d]
    simp only [map_mul,map_ofNat]

theorem Orbit.full_filter (h : u.Orbit (-1) u.mu (center L) m t Z)
    (hm : conj m = m) (hg : conj u.g = u.g)
    (hL : conj L = L) (hc : u.Coeff r L) (hf : u.RealForcing L m t Z) : False := by
  have ha := u.mu_real hg
  have hb := u.real_g.mp hg
  have hd := hc.real_C hg
  have h₄ := h.m_guard (by simp) ha (center_real hL) hm
  obtain ⟨hm₀,hv,hv'⟩ := h.guards
  have hrows := orbit_rows h h₄ hf.form.1 hf.form.2
  refine real_elimination (params u) u.g L u.D₀ u.mu (center L) m _ _ u.nn hc.ng h.na
    hm₀ hv hv' (h.v_guard ha hm) h₄ rfl rfl h.quad hb hd ?_ ?_ ?_ hc.m rfl rfl hrows
  · simpa only [hb,mul_zero,sub_zero] using! u.Δ_eq
  · simpa only [hd,mul_zero,sub_zero] using! hc.profile
  · rw [D₀,hb,mul_zero,zero_add]
    rfl

theorem Chart.real_filter (h : u.Chart r L) (hb : u.B = 0) (_hc : u.C₂₁ = 0) :
    False := by
  have hg := u.real_g.mpr hb
  exact (h.orbit hg).full_filter (depth_real r) hg (h.real_L hg) h.toCoeff (h.forcing hg)

end QS.ClockCurve.Curve
