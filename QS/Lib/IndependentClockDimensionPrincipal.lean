module

public import QS.Lib.IndependentClockDimensionLeading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The X=0 principal equations of the compact chart. Here t = Y/p,
a = A/p, b = W/p and l = H/p² + 2b, in the residue field. In these
variables both a and l have a logarithmic equation. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open AtPole

variable {K : Type*}

def constant [CommRing K] (a : K) := -8+22*a-a^3+4*a^4
def coeff [CommRing K] (a v : K) := 8-14*a+16*a^2+2*v
def linear [CommRing K] (a v : K) := 14-40*a+11*a^2+4*v

def quartic [CommRing K] (t a b l : K) :=
  constant a + t^2*coeff a (t*b) + t*b*linear a (t*b) +
  (-16+7*a)*t*l + (4+a+t*b)*b^2-5*b*l+l^2

def tail [CommRing K] (a v m u : K) :=
  linear a v+(-16+7*a)*m+(u-v)*(4+a+v-5*m+m^2)

variable [Field K] [CharZero K] {D : Derivation ℤ K K} {t a b l : K} {o : K → ℚ}

structure Principal (D : Derivation ℤ K K) (t a b l : K) : Prop where
  norm : 1+t^2 ≠ 0
  real : 117*t^2+145 ≠ 0
  dt : D t = (1+t^2)*b
  da : D a = a*(2-3*a+t*b)
  db : D b = l+(-2-a+t*b)*b
  dl : D l = (-6*a+2*t*b)*l
  row : quartic t a b l = 0

noncomputable def mult (D : Derivation ℤ K K) (t a b : K) :=
  logD D b+2+a-t*b

namespace Principal

variable (q : Principal D t a b l)
include q

omit [CharZero K] in
theorem l_eq : l = mult D t a b*b := by
  unfold mult
  linear_combination -logD_mul D b - q.db

omit [CharZero K] in
theorem b_eq : b = t*(logD D t-t*b) := by
  linear_combination -logD_mul D t - q.dt

omit [CharZero K] in
theorem shape :
    constant a+t^2*coeff a (t*b)+t*b*tail a (t*b) (mult D t a b) (logD D t) = 0 := by
  have hr := q.row
  unfold quartic at hr
  rw [q.l_eq] at hr
  unfold tail
  linear_combination hr - b*(4+a+t*b-5*mult D t a b+mult D t a b^2)*q.b_eq

omit [CharZero K] in
theorem q_log : logD D (1+t^2) = 2*(t*b) := by
  apply mul_right_cancel₀ q.norm
  rw [logD_mul, map_add, Derivation.map_one_eq_zero, sq, Derivation.leibniz,
    smul_eq_mul, q.dt]
  ring

omit [CharZero K] in
theorem a_log (ha : a ≠ 0) : logD D a = 2-3*a+t*b := by
  apply mul_right_cancel₀ ha
  rw [logD_mul, q.da, mul_comm]

omit [CharZero K] in
theorem l_log (hl : l ≠ 0) : logD D l = -6*a+2*t*b := by
  apply mul_right_cancel₀ hl
  rw [logD_mul, q.dl]

omit [CharZero K] in
theorem d_log :
    (logD D (117*t^2+145)-2*(t*b))*(117*t^2+145) = -56*(t*b) := by
  have h₁ : D 117 = 0 := by simpa using D.map_natCast 117
  have h₂ : D 145 = 0 := by simpa using D.map_natCast 145
  rw [sub_mul, logD_mul, map_add, Derivation.leibniz, h₁, h₂, sq, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, q.dt]
  ring

omit [CharZero K] in
theorem r_log :
    (logD D (3*a-2)+3*a)*(3*a-2) = 3*a*(t*b) := by
  have h₁ : D 3 = 0 := by simpa using D.map_natCast 3
  have h₂ : D 2 = 0 := by simpa using D.map_natCast 2
  rw [add_mul, logD_mul, map_sub, Derivation.leibniz, h₁, h₂, smul_eq_mul,
    smul_eq_mul, q.da]
  ring

omit [CharZero K] in
theorem factor (ha : a = 0) (hl : l = 0) :
    (4+t*b)*((b+2*t)^2-2*(1+t^2)) = 0 := by
  have hh := q.row
  rw [ha,hl] at hh
  unfold quartic constant coeff linear at hh
  linear_combination hh

end Principal
end QS.IndependentClock.Direction
