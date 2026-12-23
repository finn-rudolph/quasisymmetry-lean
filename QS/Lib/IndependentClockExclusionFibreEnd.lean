module

public import QS.Lib.IndependentClockExclusionFibreOrder
import Mathlib.Tactic.NormNum

/-! Return from residue representatives to the two-order chart. -/

public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField IntermediateField

variable {u : Site} (f : Fibre u) {o : u.Res → ℚ}

theorem fixed_tilt (hf : u.free) {z : Ser} (hz : z ∈ adjoin ℂ {u.freeTilt f.r}) :
    z ∈ u.F ∧ f.D (u.ρ z) = 0 := by
  let := (u.constant.comp Complex.ofRealHom).toAlgebra
  have h := f.real_deriv (fun _ => rfl)
  have hx : u.X f.r ∈ u.F := div_mem (u.fixed_base hf) (C_mem _ _)
  have hk : u.freeTilt f.r ∈ u.F := div_mem (div_mem (sub_mem hx (one_mem _))
    (add_mem hx (one_mem _))) (pow_mem (u.clock_fields _).1 _)
  have he : adjoin ℂ {u.freeTilt f.r} ≤ u.F :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hk)
  refine ⟨he hz,(QS.ClockExclusion.inv_mem_iff h _).mp
    (adjoin_image he (fun _ => (QS.ClockExclusion.inv_mem_iff h _).mpr (f.c_D _)) ?_ hz)⟩
  rintro _ rfl
  apply (QS.ClockExclusion.inv_mem_iff h _).mpr
  rw [f.diff (u.good_base hk)]
  have hs := Higher.of_ge (u.drift_small f.r hf f.spin) (by norm_num : (0:ℚ) < 1)
  have hg : u.Good (u.normalized f.r (u.freeTilt f.r)) :=
    ⟨div_mem (u.regular _ (u.coeff_mem hk)) (C_mem _ _),hs.ge⟩
  exact hg.zero.mpr hs

theorem end_order (ho : ClockOrder (fun z => f.D z) f.t o) :
    u.EndOrder f.r (o ∘ u.ρ) := by
  constructor
  · intro x y hx hy he
    have hm := (hx.good.sub hy.good).zero.mpr he
    rw [hx.good.minus hy.good] at hm
    exact congrArg o (sub_eq_zero.mp hm)
  · intro x y hx hy
    simpa only [Function.comp_apply,hx.good.prod hy.good] using
      ho.order.mul _ _ hx.res_ne hy.res_ne
  · intro x y hx hy hz
    have hn := hz.res_ne
    rw [hx.good.sum hy.good] at hn
    simpa only [Function.comp_apply,hx.good.sum hy.good] using
      ho.order.add _ _ hx.res_ne hy.res_ne hn
  · intro z hz
    rw [Function.comp_apply,u.ρ_c]
    exact ho.base _ (f.c_D z) ((map_ne_zero_iff _ u.constant.injective).mpr hz)
  · exact ho.time
  intro hf z hz hn
  obtain ⟨he,hd⟩ := f.fixed_tilt hf hz
  have hh : u.unitAt z := ⟨u.coeff_mem he,hn,u.unit he hn⟩
  exact ho.base _ hd hh.res_ne

theorem vanishes_of {z : Ser} (hz : u.Good z) (h : Higher o (u.ρ z) 0) :
    u.vanishes (o ∘ u.ρ) z :=
  ⟨hz.1,hz.2,fun he => h.resolve_left he.res_ne⟩

theorem endpoint (ho : ClockOrder (fun z => f.D z) f.t o) {r s : ℂ}
    (hv : Higher o (f.v-u.constant (1-r)) 0) (hy : Higher o (f.y-u.constant s) 0) :
    ∃ e : u.EndPoint, e.speed = r ∧ e.spin = s ∧ e.rev = f.r ∧ e.ν = o ∘ u.ρ := by
  refine ⟨⟨f.r,o ∘ u.ρ,f.end_order ho,r,s,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · have h := u.good_base (one_mem _)
    apply vanishes_of (f.x_good.sub h)
    rw [f.x_good.minus h,u.ρ_one]
    exact f.tilt_limit ho
  · have h := u.good_base (C_mem _ (1-r))
    apply vanishes_of (f.v_good.sub h)
    rw [f.v_good.minus h,u.ρ_c]
    exact hv
  have h := u.good_base (C_mem _ s)
  apply vanishes_of (f.y_good.sub h)
  rw [f.y_good.minus h,u.ρ_c]
  exact hy

end QS.ClockExclusion.Site.Fibre
