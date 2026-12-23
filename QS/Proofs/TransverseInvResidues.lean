module

public import QS.Data.TransverseInvIsotropic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial obstructions over the residue field. The Bézout combinations below are checked over
any characteristic-zero field. Here t denotes the ratio B / A, only taken on the chart A ≠ 0. -/

@[expose] public section

namespace QS.RankTransverse.V

noncomputable section

variable {k : Type*} [Field k] [CharZero k] {d : Params k} {x y : k}

theorem infinity_residue (hc : projC d 0 x y 0 = 0) (hm : projM d 0 x y 0 = 0) :
    x = 0 ∧ y = 0 := by
  rw [projC_zero] at hc
  rw [projM_zero] at hm
  by_cases hx : x = 0
  · subst x
    have hy : y ^ 4 = 0 := by linear_combination (1/256) * hm
    exact ⟨rfl,eq_zero_of_pow_eq_zero hy⟩
  let t := y/x
  have hy : y = t*x := (div_mul_cancel₀ y hx).symm
  rw [hy] at hc hm
  have c : 18 - 56*t + 26*t^2 - 6*t^3 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    linear_combination (1/16) * hc
  have m : 347 - 633*t + 320*t^2 - 120*t^3 + 32*t^4 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    linear_combination (1/8) * hm
  exfalso
  apply (one_ne_zero : (1 : k) ≠ 0)
  linear_combination
    (106757552*t^3/16188868197 - 340095556*t^2/16188868197 +
      839938708*t/16188868197 - 3504726571/32377736394) * c +
    (6672347*t^2/5396289399 - 75444524*t/16188868197 + 15283832/1798763133) * m

set_option maxHeartbeats 1000000 in -- Bézout combination of the two quintics
theorem finite_residue (hc : poleC d 0 x y = 0) (hm : poleM d 0 x y = 0)
    (hcd : poleCd d 0 x y = 0) (hn : poleN d 0 x y = 0) :
    (x = 0 ∧ y = 0) ∨ (x ^ 2 + 1 = 0 ∧ y = x) := by
  rw [poleC_zero] at hc
  rw [poleM_zero] at hm
  rw [poleCd_zero] at hcd
  by_cases hx : x = 0
  · subst x
    rw [poleN_zero] at hn
    have hy : y ^ 5 = 0 := by linear_combination (-1/36864) * hn
    exact Or.inl ⟨rfl,eq_zero_of_pow_eq_zero hy⟩
  let t := y/x
  have hy : y = t*x := (div_mul_cancel₀ y hx).symm
  rw [hy] at hc hm hcd
  have c : (18 - 56*t + 26*t^2 - 6*t^3) * x^2 - 5 - 13*t = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination (1/16) * hc
  have m : (347 - 633*t + 320*t^2 - 120*t^3 + 32*t^4) * x^2 -
      34 - 148*t + 128*t^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination (1/8) * hm
  have cd : (88 - 708*t + 1018*t^2 - 518*t^3 + 120*t^4) * x^2 -
      33 - 71*t + 104*t^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    linear_combination (1/16) * hcd
  have r : (t-1)*(352*t^4 - 2464*t^3 + 4788*t^2 + 1709*t + 1123) = 0 := by
    linear_combination (347 - 633*t + 320*t^2 - 120*t^3 + 32*t^4) * c -
      (18 - 56*t + 26*t^2 - 6*t^3) * m
  have s : -2*(t-1)*(468*t^4 - 1034*t^3 + 552*t^2 + 990*t + 77) = 0 := by
    linear_combination (88 - 708*t + 1018*t^2 - 518*t^3 + 120*t^4) * c -
      (18 - 56*t + 26*t^2 - 6*t^3) * cd
  have ht : t = 1 := by
    linear_combination
      (120772677141376052*t^3/323230062416398999623 -
        2372263761567175846*t^2/2909070561747590996607 +
        1024776805218827498*t/2909070561747590996607 +
        2963171827582102196/2909070561747590996607) * r +
      (408769061093888176*t^3/2909070561747590996607 -
        950127248581424672*t^2/969690187249196998869 +
        1803577298314784254*t/969690187249196998869 +
        5435992215936490513/5818141123495181993214) * s
  rw [ht] at c hy
  exact Or.inr ⟨by linear_combination (-1/18) * c, hy.trans (one_mul _)⟩

theorem origin_residue {w : k} (hc : originC d w x y 0 = 0)
    (hm : originM d w x y 0 = 0) (hcd : originCd d w x y 0 = 0) :
    x = 0 ∧ y = 0 := by
  rw [originC_zero] at hc
  rw [originM_zero] at hm
  rw [originCd_zero] at hcd
  by_cases hx : x = 0
  · subst x
    have hy : y ^ 2 = 0 := by linear_combination (1/1024) * hm - (1/640) * hc
    exact ⟨rfl,eq_zero_of_pow_eq_zero hy⟩
  let t := y/x
  have hy : y = t*x := (div_mul_cancel₀ y hx).symm
  rw [hy] at hc hm hcd
  have r : -2*(320*t^2 - 266*t - 45) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination hc - (10/16) * hm
  have s : -1456*t^2 - 477*t - 65 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    linear_combination ((79+32*t)*x/16) * hc - (10/16) * hcd
  exfalso
  apply (one_ne_zero : (1 : k) ≠ 0)
  linear_combination (-12283544*t/162403425 - 4120861/324806850) * r +
    (1079872*t/32480685 - 594602/18044825) * s

set_option maxHeartbeats 800000 in -- reduce at x² = −1 and eliminate the four linear unknowns
theorem iso_residue (hx : x ^ 2 + 1 = 0) (u v : k)
    (hc : alphaC d 0 x x * u + betaC d 0 x x * v + gammaC d 0 x x = 0)
    (hm : alphaM d 0 x x * u + betaM d 0 x x * v + gammaM d 0 x x = 0)
    (hcd : alphaCd d 0 x x * u + betaCd d 0 x x * v + gammaCd d 0 x x = 0)
    (hmd : alphaMd d 0 x x * u + betaMd d 0 x x * v + gammaMd d 0 x x = 0)
    (hn : alphaN d 0 x x * u + betaN d 0 x x * v + gammaN d 0 x x = 0) : d.K = 0 := by
  rw [alphaC_at _ _ hx, betaC_at _ _ hx, gammaC_at _ _ hx] at hc
  rw [alphaM_at _ _ hx, betaM_at _ _ hx, gammaM_at _ _ hx] at hm
  rw [alphaCd_at _ _ hx, betaCd_at _ _ hx, gammaCd_at _ _ hx] at hcd
  rw [alphaMd_at _ _ hx, betaMd_at _ _ hx, gammaMd_at _ _ hx] at hmd
  rw [alphaN_at _ _ hx, betaN_at _ _ hx, gammaN_at _ _ hx] at hn
  have c' : -1872*(x*v+d.r^2) + 44*d.K*d.e - 816*(d.I^2-x*d.j) + 248*d.K = 0 := by
    linear_combination -x*hcd + (44*d.K*d.e + 248*d.K - 1872*d.r^2 - 816*d.I^2)*hx
  have m' : -15048*(x*v+d.r^2) + 62*d.K*d.e - 4344*(d.I^2-x*d.j) + 764*d.K = 0 := by
    linear_combination -x*hmd + (62*d.K*d.e + 764*d.K - 15048*d.r^2 - 4344*d.I^2)*hx
  have n' : -334080*u + 76896*(x*v+d.r^2) - 9512*d.K*d.e +
      51360*(d.I^2-x*d.j) - 21584*d.K = 0 := by
    linear_combination -x*hn +
      (-334080*u - 9512*d.K*d.e - 21584*d.K + 76896*d.r^2 + 51360*d.I^2)*hx
  linear_combination (5497/235620)*hc + (953/942480)*hm +
    (42733/1884960)*c' - (967/418880)*m' + (19/887040)*n'

end

end QS.RankTransverse.V
