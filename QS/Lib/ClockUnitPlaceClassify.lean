module

public import QS.Lib.ClockUnitPlaceEdge
public import QS.Lib.ClockUnitPlacePilot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Combine the charts at an ordinary unit. The same classification applies
with either pair absent and also when both pairs are present. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

theorem scale_pair (v : Place) (x y : Ser) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ r : Ser, (r = x ∨ r = y) ∧ r ≠ 0 ∧ x/r ∈ v.reg ∧ y/r ∈ v.reg := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    exact ⟨y,Or.inr rfl,hy,by rw [hx,zero_div]; exact v.reg.zero_mem,div_reg hy le_rfl⟩
  by_cases hy : y = 0
  · exact ⟨x,Or.inl rfl,hx,div_reg hx le_rfl,by rw [hy,zero_div]; exact v.reg.zero_mem⟩
  rcases le_total (v.o x) (v.o y) with h | h
  · exact ⟨x,Or.inl rfl,hx,div_reg hx le_rfl,div_reg hx h⟩
  exact ⟨y,Or.inr rfl,hy,div_reg hy h,div_reg hy le_rfl⟩

theorem pair_nz (h : r = x ∨ r = y) (hn : r ≠ 0)
    (hx : At v (x/r) a) (hy : At v (y/r) b) : a ≠ 0 ∨ b ≠ 0 := by
  rcases h with rfl | rfl
  · exact Or.inl (hx.ne (div_ne_zero hn hn) (unit_div hn rfl hn))
  · exact Or.inr (hy.ne (div_ne_zero hn hn) (unit_div hn rfl hn))

theorem sign {a b : ℂ} (hn : a ≠ 0 ∨ b ≠ 0) (h : a^2+b^2 = 0) :
    ∃ j : ℂ, j^2 = -1 ∧ a-j*b = 0 ∧ a ≠ 0 := by
  have ha : a ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact pow_ne_zero 2 (hn.resolve_left (not_not.mpr he)) h
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),add_zero] at h
    exact pow_ne_zero 2 ha h
  refine ⟨a/b,?_,by rw [div_mul_cancel₀ _ hb,sub_self],ha⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hb)]
  linear_combination h

namespace Sample

variable (w : Sample u v) (hc : Face.Checks)
include hc

theorem small_components (hx : At v (u.x*w.t) 0) :
    u.x ∈ v.reg ∧ u.p ∈ v.reg ∧ u.Y ∈ v.reg := by
  obtain ⟨hxr,hyt⟩ := w.slow hc hx
  have hpt := At.zero.mp (w.p_at w.tt hx)
  refine ⟨hxr,?_⟩
  by_contra hb
  have hn : u.p ≠ 0 ∨ u.Y ≠ 0 := by
    by_contra! h
    exact hb ⟨Or.inl h.1,Or.inl h.2⟩
  obtain ⟨r,hr,h₀,hp',hy'⟩ := scale_pair v u.p u.Y hn
  have he : r ∈ u.E ∧ v.small (r*w.t) := by
    rcases hr with rfl | rfl
    · exact ⟨u.state.2.2.2.2.1,hpt⟩
    · exact ⟨u.state.2.2.2.2.2,hyt⟩
  have ho : r ∉ v.reg := by
    intro h
    apply hb
    simpa only [div_mul_cancel₀ _ h₀] using And.intro (v.reg.mul_mem hp' h) (v.reg.mul_mem hy' h)
  have hr' := (pole ho).2
  obtain ⟨a,ha⟩ := w.toChart.residue (div_mem u.state.2.2.2.2.1 he.1) hp'
  obtain ⟨b,hb'⟩ := w.toChart.residue (div_mem u.state.2.2.2.2.2 he.1) hy'
  have hpair := pair_nz hr h₀ ha hb'
  have ht := ord_add h₀ w.nt he.2
  rw [w.ot] at ht
  have hd : v.o r⁻¹ = w.wt r*w.θ := by rw [v.law.inv h₀,w.weight]
  have hv := w.small_spin hc (inv_ne_zero h₀)
    (by rw [v.law.inv h₀]; exact neg_pos.mpr hr') (by rw [v.law.inv h₀]; linarith)
    hd (reg_scale hxr (v.small_inv hr')) (show At v (u.p*r⁻¹) a by rw [← div_eq_mul_inv]; exact ha)
    (show At v (u.Y*r⁻¹) b by rw [← div_eq_mul_inv]; exact hb')
  obtain ⟨j,hj,hz,hna⟩ := sign hpair hv
  have hp := ha.unit hna
  have hnp := (div_ne_zero_iff.mp hp.1).1
  have hop := hp.2
  rw [v.law.div hnp h₀] at hop
  apply w.no_slow hc hj hxr (pole_of hnp (by linarith)) hpt
  have hh := At.div (ha.sub ((At.fixed v j).mul hb')) ha hna
  rw [hz,zero_div] at hh
  apply At.zero.mp
  convert hh using 1
  unfold component
  field_simp

theorem fast_edge (hx : ¬ v.small (u.x*w.t)) : ∃ j, Edge w j := by
  obtain ⟨hxt,hyt⟩ := w.fast hc hx
  have hp := w.p_at w.tt hxt
  obtain ⟨a,ha⟩ := w.toChart.residue (mul_mem u.state.2.2.2.2.2 w.tE)
    (w.spin_limit hc hxt (Or.inr rfl) hyt)
  obtain ⟨j,hj,hz,_⟩ := sign (a := 1) (b := a) (Or.inl one_ne_zero)
    (by rw [w.tied_spin hc hxt hp ha,one_pow,add_neg_cancel])
  refine ⟨j,hj,hxt,hp,?_⟩
  have hh := hp.sub ((At.fixed v j).mul ha)
  rw [hz] at hh
  apply At.zero.mp
  convert hh using 1
  unfold component
  ring

theorem classify :
    (u.x ∈ v.reg ∧ u.p ∈ v.reg ∧ u.Y ∈ v.reg) ∨ ∃ j, Tuned w j := by
  by_cases hx : v.small (u.x*w.t)
  · exact Or.inl (w.small_components hc (At.zero.mpr hx))
  obtain ⟨j,h⟩ := w.fast_edge hc hx
  exact Or.inr ⟨j,h.tuned hc⟩

end Sample

namespace Tuned

variable {w : Sample u v} {j : ℂ} (e : Tuned w j)
include e

theorem active : u.present 1 1 := by
  apply w.active
  rw [e.cos]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Sample.j_ne e.js)) u.nn

theorem g_small : v.small u.G := by
  have hh := e.low.mul ((e.pt.add ((At.fixed v j).mul
    (show At v (u.Y*w.t) (-j) by
      have hh := (At.fixed v j).mul ((At.zero.mpr e.qt).sub e.pt)
      convert hh using 1
      · rw [component_id u e.js]
        ring
      · ring))).reg)
  convert hh using 1
  have ht := w.nt
  unfold component G
  field_simp
  linear_combination u.Y^2*cj e.js

end Tuned

end

end QS.ClockCurve.Curve.UnitPlace
