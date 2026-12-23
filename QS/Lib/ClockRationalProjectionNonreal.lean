module

public import QS.Data.ClockRationalProjectionComplexCheck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two charts for opposite poles feed independent coefficients to
the four-row obstruction. No conjugacy condition is imposed. -/

public section

namespace QS.ClockCurve.Rational.Projection

theorem nonreal (ok : FirstChecks) (P : Parameters) (g t S H D R : ℂ)
    (hn : P.n ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (hd : t ≠ g) (hh : H ≠ 0)
    (hr : R*(g*t) = S) (he : P.n^4 = 4*(S^2-g*t)*(H-1)^2)
    (hB : Complex.I*P.b11 = -3*(g-t)/2)
    (hΔ : P.b02-P.b20 = -1/2-3*g-Complex.I*P.b11)
    (hC : 6*(P.c30-Complex.I*P.c21-P.c12) = 58*g^2+8*g+1)
    (hC' : 6*(P.c30+Complex.I*P.c21-P.c12) = 58*t^2+8*t+1)
    (hb : 2*P.b02 = D-3*(g+t)/2-P.pp)
    (hW : 36*(P.n*P.I₂) = -17*(g+t)-55+12*S+45*D+6*R)
    (hp : 18*P.pp = -17*g*t+2-6*S-9*D+36*(P.n*P.I₂)+6*R*(g+t))
    (h : Equations P (Complex.I*P.n)
      (jets P.n (Complex.I*P.n) (complexData P.n g t S H D))) : False := by
  let a : End := ⟨P,g,t,S,H,D,fun _ => 0,Complex.I,X₀⁻¹,hn,hg,tr_top,eu_top,
    Complex.I_sq,he⟩
  let b : End := ⟨P,t,g,S,H,D,fun _ => 0,-Complex.I,X₀/C₀ H,hn,ht,tr_bot hh,eu_bot H,
    by rw [neg_sq,Complex.I_sq],by rw [mul_comm t g]; exact he⟩
  have ha : Profiles a := ⟨hB,hΔ,hC,hC',hb⟩
  have hb' : Profiles b := by
    unfold b
    constructor <;> dsimp only
    · linear_combination -hB
    · linear_combination hΔ - 2*hB
    · linear_combination hC'
    · linear_combination hC
    · linear_combination hb
  have ea : Equations a.P a.speed a.J := by
    rw [End.J,a.positive rfl rfl]
    exact h
  have eb : Equations b.P b.speed b.J := by
    rw [End.J,b.negative rfl rfl hh]
    exact h
  have pa := Nonreal.cols (Nonreal.chart_model a g t R 0 1 rfl rfl hr hW hp) (ha.lead ok ea)
  have pb := Nonreal.cols (Nonreal.chart_model b g t R 1 0 rfl rfl hr hW hp) (hb'.lead ok eb)
  exact Nonreal.excludes pa pb hg ht hd

end QS.ClockCurve.Rational.Projection
