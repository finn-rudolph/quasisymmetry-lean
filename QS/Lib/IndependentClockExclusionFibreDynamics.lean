module

public import QS.Lib.IndependentClockExclusionFibreSlots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! The first three normalized spin jets in the first residue field. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField LaurentSeries TaylorField Edge

noncomputable section

variable {u : Site} (f : Fibre u)

def j := u.constant (orientation f.r*u.N)

theorem j_ne : f.j ≠ 0 := (map_ne_zero_iff _ u.constant.injective).mpr
  (mul_ne_zero (Site.j_ne _) u.N_ne)
theorem j_D : f.D f.j = 0 := f.c_D _

theorem rate_value : u.ρ (u.rate f.r) = f.j := u.ρ_c _
theorem rate_good : u.Good (u.rate f.r) := u.good_base (u.rate_mem f.r)

theorem coord_x : f.coord 4 = f.j*f.x := by
  rw [f.coord_other (by decide),x,← f.rate_value,← f.rate_good.prod f.x_good,
    show u.rate f.r*u.X f.r = u.x from mul_div_cancel₀ _ (u.rate_ne _)]
  rfl

theorem coord_v : f.coord 5 = f.j*f.v := by
  rw [f.coord_other (by decide),v,← f.rate_value,← f.rate_good.prod f.v_good,
    show u.rate f.r*u.U f.r = u.p from mul_div_cancel₀ _ (u.rate_ne _)]
  rfl

theorem good_diff {a : Ser} (h : u.Good a) : u.Good (u.normalized f.r a) :=
  ⟨div_mem (u.regular _ h.1) (C_mem _ _),f.slow.reg f.r h.1 h.2⟩

theorem coord_dv : f.coord 6 = f.j^2*f.D f.v := by
  rw [f.coord_other (by decide),u.jet6,v,f.diff f.v_good,sq,← f.rate_value,
    ← f.rate_good.prod f.rate_good,← (f.rate_good.mul f.rate_good).prod (f.good_diff f.v_good),
    show u.normalized f.r (u.U f.r) = _ from u.scaled_derivative f.r u.p,← sq,
    mul_div_cancel₀ _ (pow_ne_zero 2 (u.rate_ne f.r))]

theorem Y_step {a : Ser} (h : u.Good (a*u.H)) :
    u.ρ (derivative ℂ a*u.H) = f.j*(f.D (u.ρ (a*u.H))+(f.v-f.x)*u.ρ (a*u.H)) := by
  have he := f.good_diff h
  have hh := (f.v_good.sub f.x_good).mul h
  rw [f.diff h,v,x,← f.v_good.minus f.x_good,← (f.v_good.sub f.x_good).prod h,
    ← he.sum hh,← f.rate_value,← f.rate_good.prod (he.add hh)]
  congr 1
  have hv := u.rate_ne f.r
  have ht : derivative ℂ u.H = (u.X f.r-u.U f.r)*u.H*u.rate f.r :=
    (div_eq_iff hv).mp (u.normalized_H f.r)
  rw [normalized,derivative_mul,ht]
  field_simp
  ring

def ell := f.D f.y/f.y
def h := f.v+(f.ell-f.x)

theorem dy : f.D f.y = f.ell*f.y := by
  by_cases he : f.y = 0
  · rw [he,map_zero,mul_zero]
  exact (div_mul_cancel₀ _ he).symm

theorem coord_y : f.coord 12 = f.y := by
  rw [f.coord_Y (by decide),show u.jets 12 = u.Y from rfl,H,y,T,div_eq_mul_inv]

theorem coord_y1 : f.coord 13 = f.j*(f.h*f.y) := by
  have he : u.Good (u.Y*u.H) := by rw [H,← div_eq_mul_inv];exact f.y_good
  rw [f.coord_Y (by decide),u.jet13,f.Y_step he,
    show u.ρ (u.Y*u.H) = f.y by rw [H,← div_eq_mul_inv];rfl,f.dy,h]
  ring

theorem coord_y2 : f.coord 14 = f.j^2*((f.h^2+f.D f.h)*f.y) := by
  have he := f.good_slot 13
  rw [show Edge.base.w 13 = 1 by decide,zpow_one,u.jet13] at he
  have hv := f.coord_y1
  rw [f.coord_Y (by decide),u.jet13] at hv
  rw [f.coord_Y (by decide),u.jet14,f.Y_step he,hv]
  simp only [Derivation.leibniz,smul_eq_mul,f.j_D,f.dy]
  unfold h
  ring

end
end QS.ClockExclusion.Site.Fibre
