module

public import QS.Proofs.AlgSignedLimitTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At a pole of x, compare g to a=1/x when both vanish.
The endpoint a=0 at the first scale uses the same formulas. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd


noncomputable section

variable {h w d g : ℂ}

theorem huge_dom (e : Table 0 1 1 w h d 1 0 0) :
    h*(2*h-1) = 0 ∧ (h-2)*(h+2*w)*(2*h-7) = 0 := by
  have hq := e.q
  have hc := e.c
  unfold pq sq at hq
  simp only [cp,pc,sc,other,second,third] at hc
  constructor
  · linear_combination -hq/2
  · linear_combination -hc

theorem huge_unit (hg : g ≠ 0) (e : Table 0 1 1 w 2 d g 0 d) :
    12*g+d = 0 ∧ w*(w+2) = 0 := by
  have hq := e.q
  have hm := e.m
  unfold pq sq at hq
  simp only [mp,pm,sm,other,second,third] at hm
  constructor
  · linear_combination -hq
  · apply (mul_eq_zero.mp (show g*(w*(w+2)) = 0 by linear_combination -hm/18)).resolve_left hg

theorem huge_small (e : Table 0 1 1 w h 0 0 1 0) : False := by
  have hq := e.q
  have hc := e.c
  unfold pq sq at hq
  unfold sc second at hc
  have hw : w = 3 := by linear_combination -hq/2
  norm_num [hw] at hc

theorem huge_profile (e : Table 0 1 1 w h d 0 0 d) : d = 0 := by
  simpa using e.q

theorem huge_tied_eq (e : Table 0 1 1 w (3-w) 0 g 1 0) :
    (w-3)*(2*g*w-5*g+1) = 0 ∧
    -2*g*w^3-5*g*w^2+4*g*w+3*g-w^2-2*w = 0 ∧
    12*g*w^3+21*g*w^2-60*g*w+45*g+5*w^2+10*w-9 = 0 := by
  have hq := e.q
  have hc := e.c
  have hm := e.m
  unfold pq sq at hq
  simp only [cp,pc,sc,other,second,third] at hc
  simp only [mp,pm,sm,other,second,third] at hm
  refine ⟨?_,?_,?_⟩
  · linear_combination -hq/2
  · linear_combination hc
  · linear_combination -hm/3


end

end QS.ParticularAlg.ConicEnd
