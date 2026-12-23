module

public import QS.Lib.ClockCurveExclusionSlowSimplify
public import QS.Lib.ClockCurveExclusionSlowRate
public import QS.Lib.ClockCurveExclusionSlowRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The slow angular test uses just Q. -/

public section

namespace QS.ClockCurve.Low

variable {u : Curve} {a v m : ℂ} {t Z : Ser}

theorem Model.excluded (h : Model u a v m t Z) (hs : u.Slow)
    (hb : 196*(u.d.profiles.b 2 0 : ℂ) = -(70*u.W+160*u.d₀-932))
    (hw : 28*u.W = 91*u.d₀+252*v-620) : False := by
  have hw' : u.W = W v u.d₀ := by
    unfold W
    linear_combination hw/28
  have hb' : (u.d.profiles.b 2 0 : ℂ) = b v u.d₀ := by
    unfold b
    rw [← hw']
    linear_combination hb/196
  have hp : (u.d.profiles.pp : ℂ) = pp v u.d₀ := by
    have hd := hs.1.2.2.1
    unfold Curve.Δ at hd
    rw [pp,← hb',Curve.d₀]
    linear_combination 2*hd
  have hw'' : c u.n*c (u.d.profiles.I₂ : ℂ) = W (c v) (c u.d₀) := by
    rw [← map_mul]
    change c u.W = _
    simp only [hw',W,map_div₀,map_sub,map_add,map_mul,map_ofNat]
  have hp' : c (u.d.profiles.pp : ℂ) = pp (c v) (c u.d₀) := by
    simp only [hp,pp,b,W,map_div₀,map_sub,map_add,map_mul,map_ofNat,map_neg]
  have hx : u.x = c u.n*(X (c v) t*Z)/L (c m) (c v) t := h.toOrbit.x_eq
  have hq := important u hs
  rw [h.hddg,h.hdg,h.hg,h.hdy,h.hy,h.hdp,h.hp,h.hk,hx,hp',h.hf,h.he] at hq
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  apply no_root (m := m) (v := v) (d := u.d₀) h.toOrbit.dt
  rw [← simplify _ _ _ _ _ _ _ _ h.hn h.ha (show L (c m) (c v) t ≠ 0 from h.toOrbit.denom) (show Z^2 = q (c m) t from h.circle) hw'' h.hA,hq,zero_mul]

end QS.ClockCurve.Low
