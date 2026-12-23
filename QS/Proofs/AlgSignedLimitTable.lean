module

public import QS.Proofs.AlgSignedLimitPoly
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The algebraic table at k infinity. The three weights F, L, D
are the limiting values of ρg, ρa and ρdb² for a common multiplier ρ. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd


noncomputable section

def second (v w : ℂ) := (w+v)*w
def third (v w : ℂ) := (w+2*v)*second v w
def other (a b w h : ℂ) := (a-b)*h-w

def cp (a b v w h : ℂ) :=
  let r := other a b w h
  pc a b w (second v w) (third v w) r (second v r) (third v r)
def mp (a b v w h : ℂ) :=
  let r := other a b w h
  pm a b w (second v w) (third v w) r (second v r) (third v r)

structure Table (a b v w h d F L D : ℂ) : Prop where
  q : F*pq a b w h (h^2) + L*sq b w 0 - D = 0
  c : F*cp a b v w h + L*sc a b w (second v w) d 0 = 0
  m : F*mp a b v w h + L*sm a b w (second v w) d 0 = 0

variable {h w d g : ℂ}

theorem zero_small (e : Table 1 0 w w h d 0 1 0) : False := by
  have h₀ := e.q
  simp only [sq,zero_mul,mul_zero,one_mul,sub_zero,zero_add,zero_sub,neg_eq_zero,
    mul_eq_zero] at h₀
  have hw : w = 0 := by
    rcases h₀ with hm | hm
    · norm_num at hm
    exact hm
  have hc := e.c
  norm_num [hw,second,sc] at hc

theorem zero_unit (e : Table 1 0 w w 2 d g 1 0) :
    4*g+1 = 0 ∧ w*(w+1)*(w+2) = 0 := by
  have hq := e.q
  have hc := e.c
  unfold pq sq at hq
  simp only [cp,pc,sc,other,second,third] at hc
  have he : w*(4*g+1) = 0 := by linear_combination -hq/2
  have hg : 4*g+1 = 0 := by
    rcases mul_eq_zero.mp he with hw|hg
    · subst w
      linear_combination hc/8
    exact hg
  refine ⟨hg,?_⟩
  linear_combination hc/2 + (w^3+4*w^2-3*w-4)*hg


end

end QS.ParticularAlg.ConicEnd
