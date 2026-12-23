module

public import QS.Proofs.AlgSignedLimitTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Ordinary chart at infinity. Separating the two factors of the
leading speed equation keeps each elimination univariate. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd


noncomputable section

variable {h w d g : ℂ}

theorem zero_grows (h₀ : h ≠ 0) (e : Table 1 0 w w h d 1 0 0) : False := by
  have hq := e.q
  have hc := e.c
  have hm := e.m
  unfold pq sq at hq
  have he : h*(h+w-2) = 0 := by linear_combination -hq/4
  have hh : h = 2-w := by linear_combination (mul_eq_zero.mp he).resolve_left h₀
  subst h
  simp only [cp,pc,sc,other,second,third] at hc
  have hf : (w+2)*(3*w-2) = 0 := by linear_combination -hc/8
  rcases mul_eq_zero.mp hf with hw|hw
  · have hw' : w = -2 := by linear_combination hw
    norm_num [mp,pm,sm,other,second,third,hw'] at hm
  · have hw' : w = 2/3 := by linear_combination hw/3
    norm_num [mp,pm,sm,other,second,third,hw'] at hm

theorem finite_small (hw : w ≠ 0) (e : Table 1 w w w h d 0 1 (d*w^2)) : False := by
  have hq := e.q
  have hc := e.c
  have hm := e.m
  unfold sq at hq
  unfold sc second at hc
  unfold sm second at hm
  have h₁ : w*(d*w-4) = 0 := by linear_combination -hq
  have hd := (mul_eq_zero.mp h₁).resolve_left hw
  have he : 3*w^2-8 = 0 := by linear_combination 3*w*hd - hc
  have hs : w = 1 := by
    linear_combination hm/48 - (10*w^2-90*w)*hd/48 + (6*w-18)*he/48
  norm_num [hs] at he

theorem finite_grows (hh : h ≠ 2/3) (hw : w ≠ 0)
    (e : Table 1 w w w h d 1 0 0) : False := by
  have hq := e.q
  have hc := e.c
  have hm := e.m
  unfold pq sq at hq
  have hf : (h*w-h+2)*(2*h*w-2*h-w) = 0 := by linear_combination -hq/2
  rcases mul_eq_zero.mp hf with he|he
  · have hr : other 1 w w h = 2-w := by unfold other;linear_combination -he
    have hn : w+2 ≠ 0 := by
      intro e
      have ew : w = -2 := by linear_combination e
      rw [ew] at he
      exact hh (by linear_combination -he/3)
    simp only [cp,pc,sc,hr,second,third] at hc
    simp only [mp,pm,sm,hr,second,third] at hm
    have h₁ := (mul_eq_zero.mp (show (w+2)*(7*w^2-4) = 0 by
      linear_combination -hc/4)).resolve_left hn
    have h₂ := (mul_eq_zero.mp (show (w+2)^2*(21*w^2-56*w+32) = 0 by
      linear_combination -hm/6)).resolve_left (pow_ne_zero _ hn)
    have hw' : w = 11/14 := by linear_combination (3*h₁-h₂)/56
    norm_num [hw'] at h₁
  · have hr : other 1 w w h = -3*w/2 := by unfold other;linear_combination -he/2
    simp only [cp,pc,sc,hr,second,third] at hc
    have h₁ := (mul_eq_zero.mp (show w^2*(5*w+8) = 0 by
      linear_combination -2*hc/9)).resolve_left (pow_ne_zero _ hw)
    have hw' : w = -8/5 := by linear_combination h₁/5
    simp only [mp,pm,sm,hr,second,third] at hm
    norm_num [hw'] at hm

theorem type_one (hw : w ≠ 0) (e : Table 1 w w w 2 d g 1 (d*w^2)) :
    d*w+12*g*w-16*g-4 = 0 ∧
    3*d*w^2-12*g*w^2-96*g*w+32*g-3*w^2-12*w+8 = 0 ∧
    -5*d*w^3+45*d*w^2+27*g*w^4-96*g*w^3+296*g*w^2-1488*g*w+384*g+
      9*w^3-7*w^2-228*w+96 = 0 := by
  have hq := e.q
  have hc := e.c
  have hm := e.m
  unfold pq sq at hq
  simp only [cp,pc,sc,other,second,third] at hc
  simp only [mp,pm,sm,other,second,third] at hm
  refine ⟨(mul_eq_zero.mp (show w*(d*w+12*g*w-16*g-4) = 0 from ?_)).resolve_left hw,?_,?_⟩
  · linear_combination -hq
  · linear_combination hc
  · linear_combination -hm/2


end

end QS.ParticularAlg.ConicEnd
