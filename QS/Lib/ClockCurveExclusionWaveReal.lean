module

public import QS.Lib.ClockCurveExclusionWaveParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The real angular chart has the very same form as the quadratic coming from the logarithmic
poles. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

theorem S_center (u : Curve) (L : ℂ) : c (u.S L) = c u.g*(1-2*c (center L)) := by
  rw [← map_ofNat c 2,← map_one c,← map_mul,← map_sub,← map_mul]
  congr 1
  unfold S center
  ring

theorem mu_eq (u : Curve) : c u.mu = c u.n^2/(16*c u.g) := by
  rw [mu,map_div₀,map_pow,map_mul,map_ofNat]

namespace Chart

variable {u : Curve} {r L : ℂ} (h : u.Chart r L) (hg : conj u.g = u.g)
include h hg

theorem quad :
    u.mu^2 = depth r^2 * center L * (center L-1) := by
  have hs := h.scale
  rw [hg,S] at hs
  have hn := h.ng
  unfold mu center depth radius
  rw [div_pow,← pow_mul,show 2*2=4 from rfl,hs]
  field_simp
  ring

theorem orbitK :
    c u.mu*u.K = u.wave r*(u.wave r-c (center L))-c (center L)*c (depth r) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := (map_ne_zero c).mpr h.ng
  rw [u.mu_eq,div_mul_eq_mul_div,h.sum,angularK,hg,u.S_center,UV,wave,depth,
    map_div₀,map_sub,map_one,map_ofNat,← u.phaseProd]
  field_simp
  ring

theorem orbitA :
    c u.mu*u.A = (u.wave r-c (center L))*u.quadWave r := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := (map_ne_zero c).mpr h.ng
  rw [u.mu_eq,div_mul_eq_mul_div,h.diff,angularA,hg,u.S_center,XV,wave,quadWave]
  field_simp
  ring

theorem orbitF :
    c u.mu*(2*u.F) = u.wave r-c (center L)+(1-2*c (center L))*c (depth r) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := (map_ne_zero c).mpr h.ng
  have hh : c u.mu*(2*u.F) = 2*u.scaledF/(16*c u.g) := by rw [u.mu_eq,scaledF]; ring
  rw [hh,h.f_val,hg,show c (2*u.S L*(r*conj r+1)) =
      2*c (u.S L)*(c (radius r)+1) by rw [map_mul,map_mul,map_ofNat,map_add,map_one,radius,map_mul],
    u.S_center,wave,depth,map_div₀,map_sub,map_one,map_ofNat]
  field_simp
  ring

theorem orbit :
    u.Orbit (-1) u.mu (center L) (depth r) (u.wave r) (u.quadWave r) := by
  have ha : u.mu ≠ 0 := div_ne_zero (pow_ne_zero 2 u.nn)
    (mul_ne_zero (by norm_num) h.ng)
  have hn : u.quadWave r ≠ 0 := by
    intro he
    have hd := congrArg (derivative ℂ) (h.orbitK hg)
    rw [derivative_mul,derivative_C,map_sub,derivative_mul,map_sub,derivative_C,
      derivative_mul,derivative_C,derivative_C,u.waveD,he] at hd
    exact mul_ne_zero ((map_ne_zero c).mpr ha) u.DK_ne (by simpa only [zero_mul,zero_add,add_zero,sub_zero,mul_zero] using hd)
  have hs := u.waveD r
  exact ⟨by norm_num,ha,h.quad hg,hn,u.wave_circle r,hs,circle_rate hn (u.wave_circle r) hs,
    h.orbitK hg,h.orbitA hg,h.orbitF hg⟩

end Chart
end QS.ClockCurve.Curve
