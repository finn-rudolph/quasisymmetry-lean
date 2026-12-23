module

public import QS.Lib.ClockDivergentRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Specializations of the common integer test. The unmatched cases
use neither the third-mode residue nor its higher coefficients. -/

public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Rates

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}
  {J : IntegerJet w 1 3}

theorem tilt_value (h : Fast w s t a b) (hs : s = 1) :
    AtValue w u.x (-(Complex.I*u.n)) := by
  simpa only [EndPlace.rate,hs,Rat.cast_neg,Rat.cast_one,mul_neg,mul_one] using h.sign.hx

theorem absent_frame (h : Fast w s t a b) (hs : s = 1)
    (hj : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1 ∧ ¬u.present 2 2) :
    Frame J t 0 := by
  have he : u.cosMode 2 2 = 0 := (inactive_zero u.hr u.hs (by decide) slot22 hm.2).1
  refine ⟨hj,tilt_value h hs,h.spin,hm.1,?_,?_⟩
  · rw [he,zero_div]
    simpa only [map_zero] using J.fixed 0
  rw [he,zero_div,mul_zero,mul_zero]
  simpa only [map_zero] using AtValue.fixed w 0

theorem third_of_test (hc : third.test = true) (h : Fast w s t a b)
    (hs : s = 1) (hr : w.index u.k = 3/4) (ht : t^2 = -11/8)
    (hj : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1 ∧ ¬u.present 2 2) :
    93*t*u.n^2/320 = 0 := by
  have f := absent_frame h hs hj hm
  have hz : third.Matches (w.index u.k) t 0 := by
    constructor <;> norm_num [third,hr,ht]
  simpa only [third,Int.cast_ofNat] using Case.read hz hc f (f.rows (by norm_num [hr]))

theorem second_of_test (hc : second.test = true) (h : Fast w s t a b)
    (hs : s = 1) (hr : w.index u.k = 2/3) (ht : t^2 = -1/6) (he : 3*b = t*(t^2+1))
    (hj : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1)
    (h₂ : J.Good (u.cosMode 2 2/(u.K*u.k))) : 31*t*u.n^2/162 = 0 := by
  have f : Frame J t b := ⟨hj,tilt_value h hs,h.spin,hm,h₂,h.pair.hb⟩
  have hz : second.Matches (w.index u.k) t b := by
    constructor <;> norm_num [second,hr,ht]
    rw [ht] at he
    linear_combination 6 * he
  simpa only [second,Int.cast_ofNat] using Case.read hz hc f (f.rows (by norm_num [hr]))

theorem seven_of_test (hc : seven.test = true) (h : Fast w s t a b)
    (hs : s = 1) (hr : w.index u.k = 7/16) (ht : t^2 = 1/32)
    (hj : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1 ∧ ¬u.present 2 2) :
    10395*t*u.n^2/16384 = 0 := by
  have f := absent_frame h hs hj hm
  have hz : seven.Matches (w.index u.k) t 0 := by
    constructor <;> norm_num [seven,hr,ht]
  simpa only [seven,Int.cast_ofNat] using Case.read hz hc f (f.rows (by norm_num [hr]))

end QS.ClockCurve.Curve.Divergent
