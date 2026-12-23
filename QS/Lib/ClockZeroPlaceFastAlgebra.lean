module

public import QS.Lib.ClockZeroPlaceSteepCode
public import QS.Lib.ClockZeroPlaceSteep
public import QS.Lib.ClockZeroPlaceSpeed
import QS.Lib.ParticularPlaceCubicRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Small polynomial implications in the fast case. -/

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Fast

open UnitPlace PressurePlace PressurePlace.Face

variable {y : ℕ → ℂ} {j x b q : ℂ} {m z : ℚ}

theorem roots0 (hm : 0 < m) (hz : -1-2*m < z)
    (eq : q0.val (params y j x m 1 0 0 z) = 0) : z = -1 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hg : 2*(m:ℂ)+((z:ℂ)+2) ≠ 0 := by
    exact_mod_cast (show 2*m+(z+2) ≠ 0 by linarith)
  norm_num [q0,Code.prod,Code.sum,List.foldr,num,P,Q,B,zeroF,Formula.val,params,hn,hg] at eq
  exact_mod_cast (eq_neg_of_add_eq_zero_left eq : (z:ℂ) = -1)

theorem no_low (hj : j^2 = -1) (hm : 0 < m) (hh : m < 1/2) (hz : -1-2*m < z)
    (eq : q0.val (params y j x m 1 0 0 z) = 0)
    (ec : c0.val (params y j x m 1 0 0 z) = 0) : False := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' := sign_ne hj
  rw [roots0 hm hz eq] at ec
  norm_num [c0,Code.prod,Code.sum,List.foldr,num,P,Q,B,J,Code.poly,Code.sq,
    power,zeroF,Formula.val,params,hn,hn'] at ec
  have h : 8*(m:ℂ)-4 = 0 := by linear_combination ec
  have h' : 8*m-4 = 0 := by exact_mod_cast h
  linarith

theorem no_high (hj : j^2 = -1) (hm : 0 < m) (hh : m < 1/2)
    (eq : q1.val (params y j 0 m 1 0 0 z) = 0)
    (ec : c1.val (params y j 0 m 1 0 0 z) = 0) : False := by
  have hn : (m:ℂ) + -1 ≠ 0 := by exact_mod_cast (show m + -1 ≠ 0 by linarith)
  have hn' := sign_ne hj
  norm_num [q1,c1,Code.prod,Code.sum,List.foldr,num,P,Q,B,J,Code.poly,Code.sq,
    power,zeroF,Formula.val,params,hn,hn'] at eq ec
  rcases eq with he|he
  · have h : 72*(m:ℂ)-117 = 0 := by
      have hz : (z:ℂ) = -3/2 := by linear_combination he/2
      rw [hz] at ec
      linear_combination 2*ec
    have h' : 72*m-117 = 0 := by exact_mod_cast h
    linarith
  have h : -36-72*(m:ℂ)+112*m^2-32*m^3 = 0 := by
    have hz : (z:ℂ) = 1-2*m := by linear_combination he
    rw [hz] at ec
    linear_combination ec
  have h' : -36-72*m+112*m^2-32*m^3 = 0 := by exact_mod_cast h
  nlinarith [mul_pos hm (sq_pos_of_pos hm)]

theorem obstruction (hj : j^2 = -1) (hm : 0 < m) (hh : m < 1/2)
    (eq : q2.val (params y j 0 m q 0 0 0) = 0)
    (ec : c2.val (params y j 0 m q 0 0 0) = 0) :
    y 35 ^ 2 - 3*j*y 26 = 0 := by
  have hn : (m:ℂ) + -1 ≠ 0 := by exact_mod_cast (show m + -1 ≠ 0 by linarith)
  have hn' := sign_ne hj
  norm_num [q2,c2,H,Code.prod,Code.sum,List.foldr,num,P,Q,B,J,Code.poly,Code.sq,
    power,zeroF,Formula.val,params,hn,hn'] at eq ec
  have he : (21-14*(m:ℂ))*q = 0 := by linear_combination ec - (m+1)*eq
  have ht : 21-14*(m:ℂ) ≠ 0 := by exact_mod_cast (show 21-14*m ≠ 0 by linarith)
  rw [(mul_eq_zero.mp he).resolve_left ht] at eq
  linear_combination eq

theorem no_low_end (hj : j^2 = -1) (hm : 0 < m) (hh : m < 1/2)
    (eq : q3.val (params y j x m q 0 0 0) = 0)
    (ec : c3.val (params y j x m q 0 0 0) = 0) : False := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' := sign_ne hj
  norm_num [q3,c3,Code.prod,Code.sum,List.foldr,num,P,Q,B,J,Code.poly,
    zeroF,Formula.val,params,hn,hn'] at eq ec
  have he : (m-1:ℂ)*(2*m-1) = 0 := by
    linear_combination m*ec - (1-4*m-3*m^2+4*m^3)*eq
  have he' : (m-1)*(2*m-1) = 0 := by exact_mod_cast he
  rcases mul_eq_zero.mp he' with h|h <;> linarith

theorem quadratic (hm : 0 < m) (hh : m < 1/2) : 8*m^2-28*m+11 ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := cubic_integer (z := 8*m) 28 (-88) 0 (by
    norm_num
    linear_combination 64*m*h)
  have h₁ : 0 < k := by exact_mod_cast (show (0:ℚ) < k by linarith)
  have h₂ : k < 4 := by exact_mod_cast (show (k:ℚ) < 4 by linarith)
  have he : (k:ℚ)^2 - 28*k + 88 = 0 := by rw [← hk]; linear_combination 8*h
  interval_cases k <;> norm_num at he


-- The four normalized equations have three unknowns, with coefficients
-- of degree at most six. Verify the determinant identity after expansion.
set_option maxHeartbeats 1600000 in
theorem no_high_end (hj : j^2 = -1) (hm : 0 < m) (hh : m < 1/2)
    (eq : q4.val (params y j 0 m q 0 0 0) = 0)
    (ec : c4.val (params y j 0 m q 0 0 0) = 0)
    (em : m4.val (params y j 0 m q 0 0 0) = 0)
    (en : n4.val (params y j 0 m q 0 0 0) = 0) : False := by
  have hn : (m:ℂ) + -1 ≠ 0 := by exact_mod_cast (show m + -1 ≠ 0 by linarith)
  have hn' := sign_ne hj
  norm_num [q4,c4,m4,n4,Code.prod,Code.sum,List.foldr,num,P,Q,B,J,Code.poly,
    zeroF,Formula.val,params,hn,hn'] at eq ec em en
  have he : -27*(2*(m:ℂ)-5)*(2*m-3)*(4*m-7)*(8*m^2-28*m+11) = 0 := by
    linear_combination
      (32*m^5+2832*m^4-8532*m^3-6770*m^2+36960*m-25719)*eq +
      (-384*m^5+192*m^4+1344*m^3-3180*m^2+7152*m-5853)*ec +
      (-32*m^4+32*m^3+72*m^2-40*m-32)*em + (4*m^2-2*m-8)*en
  have he' : -27*(2*m-5)*(2*m-3)*(4*m-7)*(8*m^2-28*m+11) = 0 := by exact_mod_cast he
  simp only [mul_eq_zero] at he'
  rcases he' with (((h|h)|h)|h)|h
  all_goals first | exact quadratic hm hh h | linarith

end QS.ClockCurve.Curve.ZeroPlace.Code.Fast
