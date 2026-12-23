module

public import QS.Lib.ClockCurveExclusionProfiles
public import QS.Lib.ClockCurveExclusionReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! When the second pair is absent, comparison of profile coefficients already excludes ordinary
poles. The mixed-pole tests are unnecessary in this case. -/

public section

namespace QS.ClockCurve.Curve

private theorem resultant {g a b d e : ℂ} (hp : a*g^2+b*g+e = 0)
    (hq : 18*g^2+(2*d-8)*g-d = 0)
    (hn : a*(2*d-8)-18*b ≠ 0)
    (he : a*((a*d+18*e)/(a*(2*d-8)-18*b))^2+b*((a*d+18*e)/(a*(2*d-8)-18*b))+e ≠ 0) :
    False := by
  have hg : g = (a*d+18*e)/(a*(2*d-8)-18*b) := by
    apply (eq_div_iff hn).mpr
    linear_combination a*hq - 18*hp
  exact he (hg ▸ hp)

theorem Coeff.no_ordinary {u : Curve} {r L : ℂ} (h : u.Coeff r L)
    (ha : ¬ u.present 2 2) (ht : u.OrdinaryTable) : False := by
  have he := u.Δ_eq
  rw [ht.1, mul_zero, sub_zero] at he
  have hc := h.profile
  rw [ht.2.1, mul_zero, sub_zero] at hc
  have hs := not_ne_iff.mp (mt h.second_ne.mp ha)
  rw [second, u.D₀_eq, ht.1, he] at hs
  have hq : 18*u.g^2+(2*u.d₀-8)*u.g-u.d₀ = 0 := by linear_combination hs
  rcases ht.2.2 with hf | ⟨hd,hp⟩ | hl | ⟨hd,hp⟩
  · exact ha (fast_det h ht.1 ht.2.1 hf)
  · rw [hp,he] at hc
    rw [hd] at hq
    have hv : 675*u.g^2+27*u.g+8 = 0 := by linear_combination 27*hc/2
    exact resultant hv hq (by norm_num) (by norm_num)
  · exact ha (linear_det h ht.1 ht.2.1 hl)
  · rw [hp,he] at hc
    rw [hd] at hq
    have hv : 1447600*u.g^2+11819654*u.g+22764901 = 0 := by linear_combination 28952*hc
    exact resultant hv hq (by norm_num) (by norm_num)

end QS.ClockCurve.Curve
