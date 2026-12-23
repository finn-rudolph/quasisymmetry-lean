module

public import QS.Lib.IndependentClockExclusionObserve
public import QS.Lib.IndependentClockExclusionReality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The pressure contribution is quadratic in X and has a scalar
limit independent of d₀. -/

public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField PressurePlace PressurePlace.Face Edge Forms

variable {u : Site} (f : Fibre u)

theorem coord_const {i : ℕ} {a : ℂ} (hi : 25 ≤ i) (hx : u.jets i = c a) :
    f.coord i = u.constant a := by
  rw [f.coord_other (by omega),hx,u.ρ_c]

theorem a_value : f.a =
    u.constant (6*u.offset+3-u.d₀) +
    u.constant (-6*orientation f.r*u.B₁₁)*f.x+u.constant u.d₀*f.x^2 := by
  have hb : f.coord 25 = u.constant (u.d.profiles.b 2 0) :=
    f.coord_const le_rfl (ActiveClock.taylor_const _ _)
  have hi : f.coord 26 = u.constant u.B₁₁ :=
    f.coord_const (by decide) (ActiveClock.taylor_const _ _)
  have hc : f.coord 27 = u.constant (u.d.profiles.b 0 2) :=
    f.coord_const (by decide) (ActiveClock.taylor_const _ _)
  have hd : f.coord 37 = u.constant u.d.profiles.pp :=
    f.coord_const (by decide) (ActiveClock.taylor_const _ _)
  have hr : u.constant (orientation f.r)^2 = -1 := by
    rw [← map_pow,j_sq,map_neg,map_one]
  apply mul_left_cancel₀ (pow_ne_zero 2 f.j_ne)
  rw [f.a_mul]
  simp only [common,sqN,sqX,prod,sum,Formula.val,val_power,f.coord_n,f.coord_x,
    hb,hi,hc,hd,offset,d₀,j,map_add,map_sub,map_mul,map_neg,map_ofNat]
  push_cast
  generalize u.constant (orientation f.r) = z at hr ⊢
  ring_nf
  simp only [show z^3 = -z by rw [pow_succ,hr,neg_one_mul],hr]
  ring

namespace Watch

variable {f} (p : Watch f)

theorem profile : Special p.ho f.a (p.ι (6*u.offset+3-6*orientation f.r*u.B₁₁)) := by
  rw [f.a_value]
  convert ((p.val _).add ((p.val _).mul p.tilt)).add ((p.val _).mul (p.tilt.pow 2)) using 1
  simp only [map_add,map_sub,map_mul,map_neg,map_ofNat]
  ring

end Watch
end QS.ClockExclusion.Site.Fibre
