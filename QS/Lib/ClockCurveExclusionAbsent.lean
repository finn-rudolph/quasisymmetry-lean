module

public import QS.Lib.ClockCurveExclusionForcing
public import QS.Lib.ClockCurveExclusionGuards
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Common L in the case of zero first and second pairs.
The two linear equations never simultaneously lose L. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField
open scoped ComplexConjugate

variable {u : Curve} {r L L' : ℂ}

theorem unique_L (h₁ : u.first L = 0) (h₂ : u.correction L = 0)
    (h₃ : u.first L' = 0) (h₄ : u.correction L' = 0) : L = L' := by
  unfold first at h₁ h₃
  unfold correction at h₂ h₄
  linear_combination u.g * (h₁-h₃) - (h₂-h₄)/6

theorem Coeff.absent_real (h : u.Coeff r L) (ha : u.NoEarly) :
    conj u.g = u.g ∧ conj L = L := by
  have h₁ := not_ne_iff.mp (mt h.first_ne.mp ha.1)
  have hb := (h.missing_second ha.2.1).1
  have hg := u.real_g.mpr hb
  have hd : conj u.D₀ = u.D₀ := by rw [u.star_D,hb,mul_zero,sub_zero]
  have hw : conj u.W = u.W := by rw [W,map_mul,u.n_conj,Complex.conj_ofReal]
  have h₂ := h.m
  refine ⟨hg,(unique_L h₁ h₂ ?_ ?_).symm⟩
  · have he := congrArg (starRingEnd ℂ) h₁
    simpa only [first,map_add,map_mul,map_sub,map_one,map_ofNat,map_zero,hg,hd] using he
  · have he := congrArg (starRingEnd ℂ) h₂
    simpa only [correction,map_add,map_mul,map_sub,map_one,map_ofNat,map_zero,
      map_pow,hg,hd,hw,Complex.conj_ofReal] using he

theorem Coeff.absent_common (h : u.Coeff r L) (ha : u.NoEarly) (hf : u.Full)
    (p : EndPlace u) : ∃ t, FullAt p t L := by
  obtain ⟨t,L',hc⟩ := hf p
  have he : L = L' := unique_L (not_ne_iff.mp (mt h.first_ne.mp ha.1)) h.m
    (not_ne_iff.mp (mt hc.toCoeff.first_ne.mp ha.1)) hc.m
  exact ⟨t,he.symm ▸ hc⟩

theorem center_real (h : conj L = L) : conj (center L) = center L := by
  rw [center,map_sub,map_div₀,map_one,map_ofNat,h]

theorem depth_real (r : ℂ) : conj (depth r) = depth r := by
  rw [depth,radius,map_div₀,map_sub,map_mul,map_one,map_ofNat,
    show conj (conj r) = r from star_star _,mul_comm]

end QS.ClockCurve.Curve
