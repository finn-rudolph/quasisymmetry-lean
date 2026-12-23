module

public import QS.Proofs.PlaceSpinLiftSpinRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Extend the two-minor calculation of `PlaceSpinLiftSpinRoot` and `PlaceSpinLiftSpinRank` to all
nonintegral exponents in (0,3). -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

noncomputable section

open Formula Face

private theorem resultantJ {a b c d e f g : ℂ}
    (h : a*g^2+b*g+c = 0) (k : d*g^2+e*g+f = 0) :
    (d*c-a*f)^2 - (d*b-a*e)*(e*c-b*f) = 0 := by
  have h₁ : d*c-a*f = -(d*b-a*e)*g := by linear_combination d*h-a*k
  have h₂ : e*c-b*f = (d*b-a*e)*g^2 := by linear_combination e*h-b*k
  rw [h₁,h₂]; ring

theorem full_res {R : ℚ} (hR : R < 3) (hne : R ≠ 2) {g : ℂ}
    (hc : (R:ℂ)^2 - R + g * (16*(R:ℂ)^2 - 40*R + 30 + 12*g) = 0)
    (hm : -3*(R:ℂ)^2 + 7*R -16 + g *
      (-16*(R:ℂ)^2 -36*R + 22 + g*(32*(R:ℂ)^2 -160*R+92)) = 0) : (R = 3/5 ∧ g = -1) ∨ (R = 3/2 ∧ g = -1/4) := by
  have he := resultantJ (g := g) (a := 12) (b := 16*(R:ℂ)^2-40*R+30)
    (c := (R:ℂ)^2-R) (d := 32*(R:ℂ)^2-160*R+92) (e := -16*(R:ℂ)^2-36*R+22)
    (f := -3*(R:ℂ)^2+7*R-16) (by linear_combination hc) (by linear_combination hm)
  have he' : -192*((R:ℂ)-4)^2*(R-2)*(2*R-3)^2*(5*R-3)*(4*R^2-8*R+7) = 0 := by
    linear_combination he
  have hf : -192*(R-4)^2*(R-2)*(2*R-3)^2*(5*R-3)*(4*R^2-8*R+7) = 0 := by
    exact_mod_cast he'
  have hg : 0 < 4*R^2-8*R+7 := by nlinarith [sq_nonneg (R-1)]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hf
  rcases hf with ((((_ | h) | h) | h) | h) | h
  · norm_num at *
  · linarith
  · exact (hne (by linarith)).elim
  · have hh : R = 3/2 := by linarith
    rw [hh] at hc
    right
    refine ⟨hh,?_⟩
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    push_cast at hc
    linear_combination hc/12
  · have hh : R = 3/5 := by linarith
    rw [hh] at hc hm
    push_cast at hc hm
    exact .inl ⟨hh, by linear_combination (47*hc-75*hm)*25/23868⟩
  · linarith

variable {a : ℕ → ℂ} {b : Case} {R : ℚ}

theorem singular (l : Legal a b.g) (ht : a 18 ≠ 0) (hr : R < 3) (hne : R ≠ 2) (ha : a 8 = R)
    (hQ : (q b.r (x 10) (x 11)).val a = 0)
    (hC : (cRow b.r (x 10) (x 11)).val a = 0)
    (hM : (mRow b.r (x 10) (x 11)).val a = 0) (h : ¬(a 10 = 0 ∧ a 11 = 0)) :
    b = .full ∧ ((R = 3/5 ∧ a 18^2 = -1) ∨ (R = 3/2 ∧ a 18^2 = -1/4)) := by
  have hn := left_ne_zero_of_mul_eq_one l.hn
  have dc := det_zero l h hQ cRow (linearC b) hC
  have dm := det_zero l h hQ mRow (linearM b) hM
  have hc := l.ok (minorC b)
  have hm := l.ok (minorM b)
  have h₁ : (b.c₂ : ℂ) ≠ 0 := by cases b <;> norm_num [Case.c₂]
  have h₂ : (b.m₂ : ℂ) ≠ 0 := by cases b <;> norm_num [Case.m₂]
  have hf : b.factor.val a ≠ 0 := by
    have hR := hr
    cases b <;> norm_num [Case.factor,lin,sc,val,ha] <;> intro he
    · have hq : (R:ℚ) + -3 = 0 := by exact_mod_cast he
      linarith
    · have hq : 2*R + -9 = 0 := by exact_mod_cast he
      linarith
    · have hq : 7*R + -48 = 0 := by exact_mod_cast he
      linarith
  rw [cTest,val_subF,val_sc,dc,mul_zero,zero_sub,neg_eq_zero,val_sc,val,val_power,val,val,val,val] at hc
  rw [mTest,val_subF,val_sc,dm,mul_zero,zero_sub,neg_eq_zero,val_sc,val,val_power,val,val] at hm
  simp [h₁,h₂,hn,ht,hf] at hc hm
  cases b with
  | full =>
    norm_num [Case.C,Case.M,fullC,fullM,quad,sqF,sc,val,ha,ht] at hc hm
    exact ⟨rfl, full_res (g := a 18^2) hr hne (by linear_combination hc)
      (by linear_combination hm)⟩
  | slow =>
    norm_num [Case.C,Case.M,quad,sqF,sc,val,ha] at hc hm
    have hh : (R:ℂ) = 6 := by linear_combination (3*hc-hm)/4
    rw [hh] at hc
    norm_num at hc
  | seven =>
    norm_num [Case.C,Case.M,quad,lin,sqF,sc,val,ha] at hm
    simp only [Case.C,val,lin,sc,ha] at hc
    push_cast at hc
    rcases mul_eq_zero.mp hc with he | he
    · rw [show (R:ℂ) = 9/7 by linear_combination he/7] at hm
      norm_num at hm
    rw [show (R:ℂ) = -3/7 by linear_combination he/7] at hm
    norm_num at hm

end
end QS.PressurePlace.LiftJet.Spin
