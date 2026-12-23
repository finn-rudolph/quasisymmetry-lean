module

public import QS.Lib.IndependentClockExclusionCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! With a third coordinate, the invariant tilt parameter at H=0
has zero second order. Thus the tilt must have a nonzero variation
at rate two, independently of which clock orientation was chosen. -/

public section

namespace QS.ClockExclusion.Site

open Pressure TaylorField ActiveClock LaurentSeries MomentField IntermediateField

variable (u : Site) (r : Bool)

theorem clock_fields : u.clock r ∈ u.F ∧ u.clock r ∈ u.E := by
  have h : u.clock r ∈ u.d.pairClockField u.s := by
    unfold clock
    split
    · exact inv_mem (IndependentClock.signed_mem _ _)
    exact IndependentClock.signed_mem _ _
  have he : u.d.pairClockField u.s ≤ u.E :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (subset_adjoin ℂ _ (Set.mem_insert _ _)))
  exact ⟨u.overClock h,he h⟩

theorem clock_unit : u.unitAt (u.clock r) :=
  ⟨(u.clock_fields r).2,u.clock_ne r,u.unit (u.clock_fields r).1 (u.clock_ne r)⟩

theorem fixed_base (hf : u.free) : u.x ∈ u.F := by
  rw [hf.1]
  exact ActiveClock.Torsion.mem_over

theorem X_ne (hf : u.free) (a : ℂ) : u.X r ≠ c a := by
  have hn : c (orientation r*u.N) ≠ 0 := HahnSeries.C_ne_zero (mul_ne_zero (j_ne r) u.N_ne)
  intro e
  have he := (div_eq_iff hn).mp e
  apply hf.2
  rw [he]
  exact algebraic_of_mem (mul_mem (C_mem _ _) (C_mem _ _))

theorem free_unit (hf : u.free) :
    u.unitAt (u.X r-1) ∧ u.unitAt (u.X r+1) := by
  have hm : u.X r ∈ u.F := div_mem (u.fixed_base hf) (C_mem _ _)
  have he : u.X r ∈ u.E := div_mem u.xm (C_mem _ _)
  have h₁ := u.X_ne r hf 1
  have h₂ := u.X_ne r hf (-1)
  rw [map_one] at h₁
  rw [map_neg,map_one] at h₂
  have hn := sub_ne_zero.mpr h₁
  have hp : u.X r+1 ≠ 0 := fun e => h₂ (eq_neg_of_add_eq_zero_left e)
  exact ⟨⟨sub_mem he (one_mem _),hn,u.unit (sub_mem hm (one_mem _)) hn⟩,
    ⟨add_mem he (one_mem _),hp,u.unit (add_mem hm (one_mem _)) hp⟩⟩

variable {u r} {ν : Ser → ℚ} {a b : Ser}

theorem unitAt.div (ha : u.unitAt a) (hb : u.unitAt b) : u.unitAt (a/b) :=
  ⟨div_mem ha.1 hb.1,div_ne_zero ha.2.1 hb.2.1,
    by rw [u.ho.div ha.2.1 hb.2.1,ha.2.2,hb.2.2,sub_zero]⟩

theorem EndOrder.div (e : u.EndOrder r ν) (ha : u.unitAt a) (hb : u.unitAt b) :
    ν (a/b) = ν a - ν b := by
  have ht := e.mul _ _ (ha.div hb) hb
  rw [div_mul_cancel₀ _ hb.2.1] at ht
  linarith

theorem EndPoint.moves (e : u.EndPoint) (hf : u.free) :
    u.unitAt (u.X e.rev-1) ∧ e.ν (u.X e.rev-1) = 2 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨ha,hb⟩ := u.free_unit e.rev hf
  have hr := e.tiltLim.2.2 ha
  have hc : u.unitAt (2:Ser) := ⟨ofNat_mem _ _,two_ne,u.two_ord⟩
  have hv := e.order.constants 2 (by norm_num)
  rw [map_ofNat] at hv
  have hh : e.ν (u.X e.rev+1) = 0 := by
    have e₁ := e.order.add _ _ ha hc (show u.unitAt (u.X e.rev-1+2) by
      convert hb using 1; ring)
    rw [show u.X e.rev-1+2 = u.X e.rev+1 by ring,hv,min_eq_right hr.le] at e₁
    refine le_antisymm (le_of_not_gt fun he => ?_) e₁
    have he' := (e.tiltLim.neg e.order).2.2
    have hneg : u.unitAt (-(u.X e.rev-1)) :=
      ⟨neg_mem ha.1,neg_ne_zero.mpr ha.2.1,by rw [u.ho.neg ha.2.1,ha.2.2]⟩
    have heq : u.X e.rev+1 + -(u.X e.rev-1) = 2 := by ring
    have hq := e.order.add _ _ hb hneg (by rw [heq]; exact hc)
    rw [heq,hv] at hq
    exact not_lt_of_ge hq (lt_min he (he' hneg))
  have ht := u.clock_unit e.rev
  have ht₂ : u.unitAt (u.clock e.rev^2) :=
    ⟨pow_mem ht.1 _,pow_ne_zero _ ht.2.1,by rw [u.ho.pow ht.2.1,ht.2.2,mul_zero]⟩
  have ht' := (ha.div hb).div ht₂
  have hq := e.order.moving hf (u.freeTilt e.rev)
    (subset_adjoin ℂ _ (Set.mem_singleton _)) ht'.2.1
  rw [freeTilt,e.order.div (ha.div hb) ht₂,e.order.div ha hb,hh,sq,e.order.mul _ _ ht ht,
    e.order.clock] at hq
  exact ⟨ha,by linarith⟩

end QS.ClockExclusion.Site
