module

public import QS.Lib.IndependentClockExclusionLossJet
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The jet recurrence on the first valuation ring, before specializing
either H or t. This is the operator that the expansion has to preserve. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField Harmonic LaurentSeries TaylorField

noncomputable section

variable {u : Site} (f : u.Fibre)

def act := f.slow.diff f.r

theorem act_germ (a : u.Loc) : u.germ (f.act a) = u.normalized f.r (u.germ a) := rfl

theorem act_scalar (a : ℂ) : f.act (baseMap u a) = 0 := by
  apply u.germ_inj
  rw [act_germ,base_germ,normalized,show derivative ℂ (c a) = 0 from derivative_C _,zero_div,
    map_zero]

theorem act_tick : f.act f.tick = f.tick := u.germ_inj (u.normalized_clock f.r)

theorem act_param : f.act (param u) = (f.localData 4-f.localData 5)*param u := by
  apply u.germ_inj
  rw [act_germ,map_mul,map_sub,f.data_map,f.data_map,f.data_X,f.data_U]
  exact u.normalized_H f.r

theorem act_tilt : f.act (f.localData 4) =
    f.localData 4^2-1+param u^4-2*param u*f.localData 12*f.localData 3 := by
  apply u.germ_inj
  have he : f.dataAt u.germ 3 = u.n⁻¹ := by
    change u.germ (baseMap u u.N⁻¹) = _
    rw [base_germ,map_inv₀]
    rfl
  simp only [act_germ,map_add,map_sub,map_pow,map_one,map_mul,map_ofNat,f.data_map,
    f.data_X,f.data_T,he,← div_eq_mul_inv]
  exact u.normalized_X f.r

private theorem fixed (i : ℕ) :
    derivative ℂ ((u.rate f.r)⁻¹^i) = 0 := by
  rw [rate,← map_inv₀,← map_pow]
  exact derivative_C _

theorem act_speed (i : ℕ) (hi : i < 6) :
    f.act (f.localData (5+i)) = f.localData (5+(i+1)) := by
  apply u.germ_inj
  have he : u.jets (5+(i+1)) = derivative ℂ (u.jets (5+i)) := by
    rw [Site.jets,jet_p _ _ _ hi,jet_p _ _ _ hi.le,Function.iterate_succ_apply',taylor_deriv]
  rw [act_germ,f.data_map,f.data_map,f.speed_jet _ hi.le,f.speed_jet _ hi,he,
    normalized,derivative_mul,f.fixed,zero_mul,zero_add,div_eq_mul_inv,pow_succ _ (i+1)]
  ring

theorem act_spin (i : ℕ) (hi : i < 6) :
    f.localData (12+(i+1)) = f.act (f.localData (12+i)) +
      (f.localData 5-f.localData 4)*f.localData (12+i) := by
  apply u.germ_inj
  have he : u.jets (12+(i+1)) = derivative ℂ (u.jets (12+i)) := by
    rw [Site.jets,jet_Y _ _ _ hi,jet_Y _ _ _ hi.le,Function.iterate_succ_apply',taylor_deriv]
  have hd : derivative ℂ u.H*(u.rate f.r)⁻¹ = (u.X f.r-u.U f.r)*u.H := by
    rw [← div_eq_mul_inv]
    exact u.normalized_H f.r
  simp only [map_add,map_mul,map_sub,act_germ,f.data_map,f.data_X,f.data_U]
  rw [f.spin_jet _ hi,f.spin_jet _ hi.le,he,normalized,derivative_mul,
    f.fixed,zero_mul,zero_add,derivative_mul,div_eq_mul_inv,pow_succ]
  linear_combination -(u.rate f.r)⁻¹^i*u.jets (12+i)*hd

end
end QS.ClockExclusion.Site.Fibre
