module

public import QS.Lib.IndependentClockExclusionSpinCurve
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two curve equations in h have nonzero resultant over ℤ[x].
It suffices to check a single specialization x = 1 modulo 7. -/

@[expose] public section

namespace QS.ClockExclusion.Spin

open Polynomial

noncomputable section

def P : ℤ[X][X] := p (C X) X
def Q : ℤ[X][X] := q (C X) X

def ob := P.resultant Q 5 7

theorem mapP {K : Type*} [CommRing K] (f : ℤ[X] →+* K) :
    P.map f = p (C (f X)) X := by
  simp only [P,p,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_neg,Polynomial.map_ofNat,map_X,map_C]

theorem mapQ {K : Type*} [CommRing K] (f : ℤ[X] →+* K) :
    Q.map f = q (C (f X)) X := by
  simp only [Q,q,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_neg,Polynomial.map_ofNat,map_X,map_C]

def a₇ (w : (ZMod 7)[X]) := 3*w^5-3*w^4+2*w^3-w^2-3*w+3
def b₇ (w : (ZMod 7)[X]) := 2*w^7-2*w^6+w^5-3*w^4+w^3+2*w^2-2*w

theorem p₇ (w : (ZMod 7)[X]) : p 1 w = a₇ w := by
  calc
    _ = C 1421828096*w^5 + C 1037600512*w^4+C 516630816*w^3+
        C 326622764*w^2+C 109747348*w+C 12502731 := by
      simp only [p,map_ofNat]; ring
    _ = _ := by
      rw [show (1421828096:ZMod 7) = 3 by decide,
        show (1037600512:ZMod 7) = -3 by decide,
        show (516630816:ZMod 7) = 2 by decide,
        show (326622764:ZMod 7) = -1 by decide,
        show (109747348:ZMod 7) = -3 by decide,
        show (12502731:ZMod 7) = 3 by decide]
      simp only [a₇,map_neg,map_ofNat,map_one]; ring

theorem q₇ (w : (ZMod 7)[X]) : q 1 w = b₇ w := by
  calc
    _ = C (-702383079424)*w^7 + C (-113147820032)*w^6+C 317082623936*w^5+
        C 32025063200*w^4+C (-123295897556)*w^3+C (-65852684896)*w^2+
        C (-13664133828)*w+C (-1061400144) := by
      simp only [q,map_ofNat,map_neg]; ring
    _ = _ := by
      rw [show (-702383079424:ZMod 7) = 2 by decide,
        show (-113147820032:ZMod 7) = -2 by decide,
        show (317082623936:ZMod 7) = 1 by decide,
        show (32025063200:ZMod 7) = -3 by decide,
        show (-123295897556:ZMod 7) = 1 by decide,
        show (-65852684896:ZMod 7) = 2 by decide,
        show (-13664133828:ZMod 7) = -2 by decide,
        show (-1061400144:ZMod 7) = 0 by decide]
      simp only [b₇,map_neg,map_ofNat,map_one,map_zero]; ring

theorem coprime₇ : IsCoprime (a₇ X) (b₇ X) := by
  refine ⟨2*X^6+3*X^5+3*X^4-3*X^3+3*X^2-2*X-2,-3*X^4-X^3+2*X^2-2*X,?_⟩
  have hz : (7:(ZMod 7)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 7 →+* (ZMod 7)[X]) 7,show (7:ZMod 7) = 0 by decide,map_zero]
  unfold a₇ b₇
  linear_combination (X^10+X^9-2*X^8+3*X^7-6*X^6+3*X^5+3*X^4-4*X^3+3*X^2-1)*hz

theorem ob_ne : ob ≠ 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : (a₇ X).natDegree = 5 := by
    unfold a₇
    compute_degree!
  have hq : (b₇ X).natDegree = 7 := by
    unfold b₇
    compute_degree!
  intro he
  have hh := congrArg (eval₂RingHom (Int.castRingHom (ZMod 7)) 1) he
  rw [ob,← resultant_map_map,mapP,mapQ,coe_eval₂RingHom,eval₂_X,map_one,p₇,q₇,eval₂_zero] at hh
  have hn := resultant_ne_zero _ _ coprime₇
  rw [hp,hq] at hn
  exact hn hh

end
end QS.ClockExclusion.Spin
