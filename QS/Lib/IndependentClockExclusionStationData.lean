module

public import QS.Lib.IndependentClockExclusionStationEnv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Remaining normalized entries, including both cubic profiles. -/

public section

namespace QS.ClockExclusion.Site.Fibre.Watch

open ActiveClock MomentField Station PressurePlace PressurePlace.Face Edge

variable {u : Site} {f : Fibre u} (p : Watch f) (r t : p.L)

theorem at25 : Special p.ho (f.coord 25) (p.item r t 25) := by
  apply p.fixed_at r t (i := 25) (a := u.d.profiles.b 2 0) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env]

theorem at26 : Special p.ho (f.coord 26) (p.item r t 26) := by
  apply p.fixed_at r t (i := 26) (a := u.B₁₁) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env,B,J]
  rw [← mul_assoc,← sq,← map_pow,j_sq,map_neg,map_one]
  ring

theorem at27 : Special p.ho (f.coord 27) (p.item r t 27) := by
  apply p.fixed_at r t (i := 27) (a := u.d.profiles.b 0 2) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env,B,e,sum,paired,offset]

theorem at28 : Special p.ho (f.coord 28) (p.item r t 28) := by
  apply p.fixed_at r t (i := 28) (a := u.C₃₀) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env,q₀,sum]

theorem at29 : Special p.ho (f.coord 29) (p.item r t 29) := by
  apply p.fixed_at r t (i := 29) (a := u.C₂₁) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env,J]
  rw [← mul_assoc,← sq,← map_pow,j_sq,map_neg,map_one]
  ring

theorem at30 : Special p.ho (f.coord 30) (p.item r t 30) := by
  apply p.fixed_at r t (i := 30) (a := u.C₁₂) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env]

theorem at37 : Special p.ho (f.coord 37) (p.item r t 37) := by
  apply p.fixed_at r t (i := 37) (a := u.d.profiles.pp) (by decide) (ActiveClock.taylor_const _ _)
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env,B,e,Station.d,sum,paired,offset,d₀,map_ofNat]
  ring

theorem entries (hv : Special p.ho f.v (1-r)) (hy : Special p.ho f.y t) :
    Slots p.ho f.coord (Values (p.env r t)) p.J p.K := by
  intro i hi
  change Special _ _ (p.item r t i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
      i = 29 ∨ i = 30 ∨ i = 35 ∨ i = 37 by unfold used at hi;omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [f.coord_zero]
    norm_num [item,weight,phase,Values,Station.model,Formula.val]
    exact .one _
  · rw [f.coord_one]
    norm_num [item,weight,phase,Values,Station.model,Formula.val]
    exact .one _
  · exact p.at2 r t
  · exact p.at3 r t
  · rw [f.coord_x]
    simpa [item,weight,phase,Values,Station.model,Formula.val] using p.rate.mul p.tilt
  · rw [f.coord_v]
    convert p.rate.mul hv using 1
    norm_num [item,weight,phase,Values,Station.model,Formula.val,env,Station.R,sub_eq_add_neg]
  · apply p.item_at r t p.at6
    norm_num [item,weight,phase,Values,Station.model,Formula.val,zeroF]
  · apply p.item_at r t p.at7
    norm_num [item,weight,phase,Values,Station.model,Formula.val,zeroF]
  · apply p.item_at r t (p.atY hv hy 0 (by decide))
    norm_num [item,weight,phase,Values,Station.model,Formula.val,env,Station.T]
  · apply p.item_at r t (p.atY hv hy 1 (by decide))
    norm_num [item,weight,phase,Values,Station.model,Formula.val,env,Station.R,Station.T,prod]
  · apply p.item_at r t (p.atY hv hy 2 (by decide))
    norm_num [item,weight,phase,Values,Station.model,Formula.val,env,Station.R,Station.T,prod,val_power]
  · apply p.item_at r t (p.atY hv hy 3 (by decide))
    norm_num [item,weight,phase,Values,Station.model,Formula.val,env,Station.R,Station.T,prod,val_power]
    ring
  · exact p.at25 r t
  · exact p.at26 r t
  · exact p.at27 r t
  · exact p.at28 r t
  · exact p.at29 r t
  · exact p.at30 r t
  · exact p.at35 r t
  exact p.at37 r t

end QS.ClockExclusion.Site.Fibre.Watch
