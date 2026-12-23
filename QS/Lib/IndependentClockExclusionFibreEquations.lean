module

public import QS.Lib.IndependentClockExclusionFibreFaces
public import QS.Lib.IndependentClockExclusionFibreDynamics
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Two equations for the tilt and the spin without poles of the
logarithmic derivative of T. Denote the common profile expression
by a. The second identity only requires nonzero spin on this fibre. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField

noncomputable section

variable {K : Type*} [Field K]

def qBalance (a x v h dv dh g : K) :=
  a-6*x*v+2*dv+g*(-2-4*x*v-4*x*h+16*h*(h-v)+8*dh)

def cBalance (a x v h dv dh g : K) :=
  a-10*x*v+8*v^2+4*dv+(2*v-x)*h-h^2-dh-2*g*(5*x^2+13*x*h-1)

namespace Site.Fibre

open Forms PressurePlace PressurePlace.Face Formula Edge

variable {u : Site} (f : Fibre u)

def a := common.val f.coord/f.j^2

theorem coord_n : f.coord 2 = u.constant u.N := by
  rw [f.coord_other (by decide),u.jet2]
  exact u.ρ_c _

theorem n_square : f.coord 2 ^ 2 = -f.j^2 := by
  rw [f.coord_n,j,← map_pow,← map_pow,mul_pow,j_sq,map_mul,map_neg,map_one]
  ring

theorem a_mul : f.j^2*f.a = common.val f.coord := mul_div_cancel₀ _ (pow_ne_zero 2 f.j_ne)

theorem q_balance : qBalance f.a f.x f.v f.h (f.D f.v) (f.D f.h) (f.y^2) = 0 := by
  have he := q_zero f
  simp only [qF,sqN,y2,prod,sum,Formula.val,val_power,f.n_square,
    f.coord_x,f.coord_v,f.coord_dv,f.coord_y,f.coord_y1,f.coord_y2,← f.a_mul] at he
  push_cast at he
  apply mul_left_cancel₀ (pow_ne_zero 2 f.j_ne)
  unfold qBalance
  linear_combination he

theorem c_balance (hn : f.y ≠ 0) :
    cBalance f.a f.x f.v f.h (f.D f.v) (f.D f.h) (f.y^2) = 0 := by
  let := u.residue_char
  have he := c_zero f
  simp only [diffF,sqN,sqX,p2,y2,prod,sum,Formula.val,val_power,f.n_square,
    f.coord_x,f.coord_v,f.coord_dv,f.coord_y,f.coord_y1,f.coord_y2,← f.a_mul] at he
  push_cast at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (6:u.Res) ≠ 0 by norm_num)
    (pow_ne_zero 2 f.j_ne)) hn)
  unfold cBalance
  linear_combination he

end Site.Fibre
end
end QS.ClockExclusion
