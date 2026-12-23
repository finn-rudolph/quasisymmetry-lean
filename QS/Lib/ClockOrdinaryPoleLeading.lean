module

public import QS.Lib.ClockOrdinaryPoleChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two leading equations valid on all of the ordinary pole charts.
Here K = k/T, R = A/T, E = T/(k²A²), X = x/A, P = (Dk/k)/A,
Y = Y/T denote residues. The spin jets have initial rate a and step b. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Code

open Form

def Q := sum [
  times (sq K) (sum [prod [num 2,Form.plus P X,b],prod [num (-6),Form.plus P X,X],times d (sq X)]),
  prod [num (-4),sq R,sq (Form.plus P X),
    sum [prod [num 4,P,b],times P X,times (num (-6)) (sq b),prod [num 5,b,X],sq X]],
  prod [num (-4),sq Y,
    sum [prod [num 4,P,a],times P X,times (num (-4)) (sq a),prod [num (-2),a,b],
      prod [num 5,a,X],sq X]],
  prod [num (-12),cube Y,v 2,E]]

def C := sum [
  prod [num 6,Y,sq K,sum [times (num 8) (sq P),prod [num 2,P,a],prod [num 8,P,b],
    prod [num (-6),P,X],times (num (-1)) (sq a),prod [num (-1),a,b],times a X,
    prod [num 8,b,X],prod [num 3,d,sq X],times (num (-14)) (sq X)]],
  prod [num (-12),Y,sq R,Form.plus P X,
    sum [prod [num 16,sq P,b],prod [num 4,sq P,X],prod [num 4,P,sq a],
      prod [num 8,P,a,b],prod [num 7,P,a,X],prod [num (-36),P,sq b],prod [num 42,P,b,X],
      prod [num 13,P,sq X],times (num 2) (cube a),prod [num 8,sq a,b],prod [num 9,sq a,X],
      prod [num 2,a,sq b],prod [num 13,a,b,X],prod [num 12,a,sq X],times (num (-12)) (cube b),
      prod [num (-46),sq b,X],prod [num 21,b,sq X],times (num 9) (cube X)]],
  prod [num (-12),cube Y,
    sum [prod [num 16,P,a],prod [num 4,P,X],times (num (-16)) (sq a),prod [num (-8),a,b],
      prod [num 33,a,X],times (num 9) (sq X)]],
  prod [num (-264),sq (sq Y),v 2,E]]

theorem Q_ok : (test false 2 2).check jet_Q2_0 Q = true := by decide +kernel
theorem C_ok : (test false 2 3).check jet_C_0 C = true := by decide +kernel

end Code

namespace Values

def Q (w : Values) (d n : ℂ) : ℂ :=
  let ⟨K,R,E,X,P,Y,a,b⟩ := w
  K^2*(2*(P+X)*b-6*(P+X)*X+d*X^2) -
  4*R^2*(P+X)^2*(4*P*b+P*X-6*b^2+5*b*X+X^2) -
  4*Y^2*(4*P*a+P*X-4*a^2-2*a*b+5*a*X+X^2) - 12*Y^3*n*E

def C (w : Values) (d n : ℂ) : ℂ :=
  let ⟨K,R,E,X,P,Y,a,b⟩ := w
  6*Y*K^2*(8*P^2+2*P*a+8*P*b-6*P*X-a^2-a*b+a*X+8*b*X+3*d*X^2-14*X^2) -
  12*Y*R^2*(P+X)*(16*P^2*b+4*P^2*X+4*P*a^2+8*P*a*b+7*P*a*X-36*P*b^2+
    42*P*b*X+13*P*X^2+2*a^3+8*a^2*b+9*a^2*X+2*a*b^2+13*a*b*X+12*a*X^2-
    12*b^3-46*b^2*X+21*b*X^2+9*X^3) -
  12*Y^3*(16*P*a+4*P*X-16*a^2-8*a*b+33*a*X+9*X^2) - 264*Y^4*n*E

variable {u : Curve} {v : Place} {A T : Ser} {w : Values}

open Form

theorem d_val (Z : ℕ → ℂ) (hz : ∀ i, 25 ≤ i → Z i = (PressureRowModel.vars u.d i u.s : ℂ)) :
    Code.d.val (w.env u Z) = u.d₀ := by
  simp only [Code.d,Form.sum,Form.val]
  change ((2:ℤ):ℂ) + ((-4:ℤ)*Z 25 + ((2:ℤ)*Z 27 + (-1:ℤ)*Z 37)) = _
  rw [hz 25 le_rfl,hz 27 (by decide),hz 37 (by decide),d₀]
  simp only [PressureRowModel.vars]
  push_cast
  ring

end Values

namespace Chart

variable {u : Curve} {v : Place} {A T : Ser} {w : Values} (h : Chart u v A T w)

open Form Code

include h

theorem Q_eq : w.Q u.d₀ u.n = 0 := by
  obtain ⟨Z,hz,_,he⟩ := h.checked (by simp) Q_ok u.four_rows.1.q
  have hd := Values.d_val (w := w) Z hz
  simp only [Code.Q,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,hd] at he
  rw [← he]
  simp only [Values.Q,Code.X,Code.Y,Code.K,Code.R,Code.P,Code.E,Code.a,Code.b,Form.val,Values.env]
  norm_num
  ring

theorem C_eq : w.C u.d₀ u.n = 0 := by
  obtain ⟨Z,hz,_,he⟩ := h.checked (by simp) C_ok u.four_rows.1.c
  have hd := Values.d_val (w := w) Z hz
  simp only [Code.C,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,hd] at he
  rw [← he]
  simp only [Values.C,Code.X,Code.Y,Code.K,Code.R,Code.P,Code.E,Code.a,Code.b,Form.val,Values.env]
  norm_num
  ring

end Chart
end

end QS.ClockCurve.Curve.OrdinaryPole
