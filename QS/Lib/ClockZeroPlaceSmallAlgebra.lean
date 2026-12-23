module

public import QS.Lib.ClockZeroPlaceSmallOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Elimination of the leading coefficients when the spin residue vanishes. -/

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Small

open PressurePlace PressurePlace.Face

variable {y : ℕ → ℂ} {j x q : ℂ} {m z : ℚ}

/-- The two polynomials apply in either ordering of the signed factors. -/
theorem incompatible {s a : ℚ} (ha : a < 2) (hs : a ≠ 0 ∨ -2 < s)
    (eq : (s:ℂ)^2+s+a-2 = 0)
    (ec : 6*(a:ℂ)^2+a*(-137-57*s-6*s^2)+250+193*s+40*s^2+3*s^3 = 0) : False := by
  have he : s^2+s+a-2 = 0 := by exact_mod_cast eq
  have hc : 6*a^2+a*(-137-57*s-6*s^2)+250+193*s+40*s^2+3*s^3 = 0 := by exact_mod_cast ec
  have hh : a = 2-s-s^2 := by linarith
  rw [hh] at hc
  have hd : 6*s*(s+2)*(2*s^2+9*s+16) = 0 := by linear_combination hc
  have hn : 0 < 2*s^2+9*s+16 := by nlinarith [sq_nonneg (4*s+9)]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hn.ne') with h|h
  · have h0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [h0] at hh
    linarith
  have h0 : s = -2 := by linarith
  rw [h0] at hh
  rcases hs with h'|h'
  · exact h' (by linarith)
  linarith

theorem bad_pair (hn : y 2 ≠ 0) (hm : m < 2) (hs : -2 < m+z)
    (eq : q0.val (params y j 0 m 0 0 0 z) = 0)
    (ec : c0.val (params y j 0 m 0 0 0 z) = 0) : False := by
  norm_num [q0,c0,factorQ,factorC,prod,sum,List.foldr,Code.poly,Code.sq,cube,zeroF,
    power,Code.num,n,P,B,Formula.val,params,hn] at eq ec
  apply incompatible hm (Or.inr hs)
  · push_cast
    linear_combination eq
  push_cast
  linear_combination ec

theorem bad_reverse (hn : y 2 ≠ 0) (hz : z < 0)
    (eq : q3.val (params y j x m 0 0 0 z) = 0)
    (ec : c3.val (params y j x m 0 0 0 z) = 0) : False := by
  norm_num [q3,c3,factorQ,factorC,prod,sum,List.foldr,Code.poly,Code.sq,cube,zeroF,
    power,Code.num,n,P,B,Formula.val,params,hn] at eq ec
  apply incompatible (s := z+m) (a := z) (by linarith) (Or.inl hz.ne)
  · push_cast
    linear_combination eq
  push_cast
  linear_combination ec

theorem real_obstruction (hn : y 2 ≠ 0) (hl : 0 < m) (hh : m < 2)
    (eq : q2.val (params y j x m q 0 0 0) = 0)
    (ec : c2.val (params y j x m q 0 0 0) = 0) :
    y 35 ^ 2 - 3*j*y 26 = 0 := by
  norm_num [q2,c2,H,prod,sum,List.foldr,Code.poly,Code.sq,cube,zeroF,
    power,Code.num,n,P,Q,J,Formula.val,params,hn] at eq ec
  have he : (-6)*((m:ℂ)+2)*(m^2-10*m-12)*(y 2)^2*q = 0 := by
    linear_combination ec - (13+9*m)*eq
  have hn' : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show m+2 ≠ 0 by linarith)
  have hn'' : (m:ℂ)^2-10*m-12 ≠ 0 := by exact_mod_cast (show m^2-10*m-12 ≠ 0 by nlinarith)
  have hq := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn') hn'') (pow_ne_zero 2 hn))
  rw [hq] at eq
  linear_combination eq

theorem exponent_one (hn : y 2 ≠ 0) (hl : 0 < m) (hh : m < 2)
    (he : determinant.val (params y j 0 m q 0 0 0) = 0) : m = 1 := by
  have hh' : (m:ℂ)+ -4 ≠ 0 := by exact_mod_cast (show m + -4 ≠ 0 by linarith)
  have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h1 : -4+(m:ℂ) ≠ 0 := by exact_mod_cast (show -4 + m ≠ 0 by linarith)
  have h2 : 2+(m:ℂ) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by linarith)
  have h3 : 3+(m:ℂ) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by linarith)
  have h6 : 6+(m:ℂ) ≠ 0 := by exact_mod_cast (show 6 + m ≠ 0 by linarith)
  have hq : -18+(m:ℂ)*(6+m) ≠ 0 := by exact_mod_cast (show -18 + m*(6+m) ≠ 0 by nlinarith)
  norm_num [determinant,prod,List.foldr,Code.poly,zeroF,power,num,n,P,Formula.val,params,
    hn,h0,h1,h2,h3,h6,hq] at he
  exact_mod_cast (show (m:ℂ) = 1 by linear_combination he)

theorem final_contradiction {Y : ℕ → ℂ} (hn : y 2 ≠ 0) (hi : y 2*y 3 = 1)
    (he : result.val (params y j 0 0 q 0 0 0) = 0)
    (hd : Disk.answer.val (params Y j x 0 q 0 0 0) = 0) (hx : x ≠ 0)
    (hi' : Y 20 = -135135*x*(y 2)^8) (hz : Y 21 = 0)
    (hy : ∀ i, i ∉ [20,21,22,23,24] → Y i = y i) : False := by
  have h3 : y 3 ≠ 0 := right_ne_zero_of_mul_eq_one hi
  norm_num [result,obstruction,Disk.answer,Code.D,Code.neg,prod,sum,List.foldr,zeroF,
    power,num,n,ni,P,Q,J,X,Formula.val,params,hi',hz,hy 2 (by decide),hy 3 (by decide),
    hy 39 (by decide),hy 25 (by decide),hy 27 (by decide),hy 37 (by decide),h3] at he hd
  have h : (7185024:ℂ)*(y 2)^6*x = 0 := by linear_combination (y 2)*x*he + 13*hd
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hx) h

end QS.ClockCurve.Curve.ZeroPlace.Code.Small
