module

public import QS.Proofs.TransverseEndResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Eliminate the tilt residue directly from Q. This avoids the two resultant gcd tests. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

theorem first_left (P D : E) (n : D+4 ≠ 0)
    (q : P*D+6*P+3 = 0)
    (r : 3*P^2*D^2-108*P^2-40*P*D-240*P+15 = 0) : False := by
  apply n
  linear_combination ((D+6)*r-((3*P*(D-6)-40)*(D+6)-9*(D-6))*q)/162

private theorem second_right (P D : E) (n : P ≠ 0)
    (q : P*D^2+3*P*D-3*D-4 = 0)
    (u : P*(3*D^3+57*D^2+114*D-576)+45*D^2+258*D+264 = 0)
    (v : P*(12*D^3-266*D^2-1740*D-192)-450*D^2-2052*D+272 = 0) : False := by
  have r : 6*(3*D+4)*(3*D^3+28*D^2+52*D-96) = 0 := by
    linear_combination D*(D+3)*u-(3*D^3+57*D^2+114*D-576)*q
  have t : -6*(69*D^4+692*D^3+2028*D^2+1120*D+128) = 0 := by
    linear_combination D*(D+3)*v-(12*D^3-266*D^2-1740*D-192)*q
  have h : 3*D+4=0 := by
    linear_combination 9*(65*D^3/5720064+4159*D^2/197342208-6373*D/148006656-3445/18500832)*r -
      9*(3*D+4)*(-65*D^2/131561472-113*D/197342208+743/148006656)*t
  apply n
  linear_combination -9*(q+h)/20 + P*(3*D+5)*h/20

theorem first_right (P D : E) (n : P ≠ 0)
    (q : P*D^2+3*P*D-3*D-4 = 0)
    (r : 3*P^2*D^3+57*P^2*D^2+114*P^2*D-576*P^2+40*P*D^2+243*P*D+264*P+15*D+20 = 0)
    (m : 12*P^3*D^3-266*P^3*D^2-1740*P^3*D-192*P^3-482*P^2*D^2-2148*P^2*D+
      272*P^2+37*P*D^2+207*P*D+128*P-111*D-148 = 0) : False := by
  apply second_right P D n q
  · apply mul_left_cancel₀ n
    linear_combination r+5*q
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  linear_combination m+(32*P-37)*q

theorem face_end (L P T D : E) (n : P ≠ 0)
    (q : 16*L*P^2*T+32*L*P*T-2*P*D-2*D+3 = 0)
    (r : 1248*L*P^3*T+272*L*P^2*T+160*L*P*T+36*P^2*D+12*P^2-22*P*D+18*P-10*D+15 = 0)
    (m : 6976*L*P^4*T+4608*L*P^3*T-432*L*P^2*T+1184*L*P*T+280*P^3*D+
      72*P^3+104*P^2*D+192*P^2-10*P*D-96*P-74*D+111 = 0) : False := by
  apply pow_ne_zero 3 n
  linear_combination (2*(64*P^3+126*P^2+161*P-55)*q-
    (24*P^2+44*P+15)*r+(4*P+5)*m)/552

end

end QS.RankTransverse.V
