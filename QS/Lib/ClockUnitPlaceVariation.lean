module

public import QS.Lib.ClockUnitPlaceFirst
public import QS.Lib.ClockUnitPlaceLiftCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Differentiate in s=1/x, retaining the first coefficient of Ds. The
power rule applies to every scaled jet, including a zero residue. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

structure Variation (w : Sample u v) (j : ℂ) (r : Ser) (m : ℚ) (keep : Bool) : Prop
    extends Tuned w j where
  step : Step v (S u) r keep
  rE : r ∈ u.E
  order : v.o r = m*w.θ
  select : keep = true → m = 1

namespace Variation

variable {j U V : ℂ} {m : ℚ} {w : Sample u v} {keep : Bool} (h : Variation w j r m keep)

include h

theorem positive : 0 < m := pos_of_mul_pos_left
  (h.order ▸ ord_pos h.step.nr h.step.sr : 0 < m*w.θ) w.pos.le

theorem response (hx : x ∈ u.E) (hg : First v r x a b) :
    At v (derivative ℂ x*S u/r) (-m*b) := by
  have hh : At v ((x-c a)*r⁻¹) b := by rw [← div_eq_mul_inv]; exact hg
  have hs := w.toChart.step (sub_mem hx (memC u a)) hh h.ratio (d := -(m:ℂ)) (by
    intro hn _
    obtain ⟨hl,ho⟩ := hh.unit hn
    rw [v.law.mul _ _ (mul_ne_zero_iff.mp hl).1 (inv_ne_zero h.step.nr),v.law.inv h.step.nr] at ho
    rw [Chart.wt,sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using ho : v.o (x-c a)-v.o r=0),
      h.order,mul_div_cancel_right₀ _ w.pos.ne',Rat.cast_neg])
  rw [map_sub,derivative_C,sub_zero] at hs
  convert hs using 1
  · ring
  · ring

theorem D_step (hx : x ∈ u.E) (hg : First v r x a b) :
    First v r (derivative ℂ x*S u) 0 (-m*b) := by
  rw [First,map_zero,sub_zero]
  exact h.response hx hg

theorem dx : First v r (derivative ℂ (S u)) (-1)
    (if keep then 2*j*u.n*(w.k⁻¹)^2 else 0) := by
  unfold First
  convert h.ds.mul h.step.rate using 1
  · have hs := h.ns
    field_simp
  · cases keep <;> simp

theorem k_low (hk : First v r u.k w.k (w.k*U)) :
    First v r u.k⁻¹ w.k⁻¹ (-w.k⁻¹*U) := by
  convert hk.inv h.step.sr h.step.nr w.nk using 1
  have hn := w.nk
  field_simp

theorem p0 (hk : First v r u.k w.k (w.k*U)) : First v r (u.p*S u) 1 (-m*U) := by
  have hd := h.D_step u.state.1 hk
  have hi := hd.mul h.step.sr h.step.nr (h.k_low hk)
  convert hi.add (First.fixed v r 1) using 1
  · have hn := h.nx
    rw [u.pn,Curve.P,map_one,S]
    field_simp
  · ring
  · have hn := w.nk
    field_simp
    ring

theorem succ (hx : x ∈ u.E) (i : ℕ) (hg : First v r (x*(S u)^(i+1)) a b) :
    First v r (derivative ℂ x*(S u)^(i+2)) ((i+1:ℂ)*a)
      ((i+1-(m:ℂ))*b-(i+1)*a*(if keep then 2*j*u.n*(w.k⁻¹)^2 else 0)) := by
  have hz := h.D_step (mul_mem hx (pow_mem (s_mem u) (i+1))) hg
  have ht := ((First.fixed v r (i+1:ℂ)).mul h.step.sr h.step.nr h.dx).mul h.step.sr h.step.nr hg
  convert hz.sub ht using 1
  · rw [derivative_mul,derivative_pow,map_add,map_natCast,map_one]
    ring
  · ring
  · ring

theorem qjet (hq : At v (component u j / S u / r) V) (i : ℕ) :
    First v r ((derivative ℂ)^[i] (component u j) * ((S u)⁻¹*S u^i)) 0
      (jet 1 (-1-m) V i) := by
  have hh : At v (component u j*((S u)⁻¹*r⁻¹)) V := by
    simpa only [div_eq_mul_inv,mul_assoc] using hq
  have hg := w.toChart.jets (component_mem u j) hh h.ratio
    (d := -1-(m:ℂ)) (by
      intro _
      rw [v.law.mul _ _ (inv_ne_zero h.ns) (inv_ne_zero h.step.nr),
        v.law.inv h.ns,v.law.inv h.step.nr,h.os,h.order]
      push_cast
      ring)
    (mul_ne_zero (inv_ne_zero h.ns) (inv_ne_zero h.step.nr)) h.ns i
  rw [First,map_zero,sub_zero]
  convert hg using 1
  ring

theorem wave (hx : x ∈ u.E) (ha : At v x a) (hd : At v (derivative ℂ x) b) :
    First v r x a (if keep then -b else 0) := by
  have hr : (x-c a)/r ∈ v.reg := by
    by_cases hz : x-c a = 0
    · rw [hz,zero_div]; exact v.reg.zero_mem
    have hh := (show v.small (x-c a) from ha).resolve_left hz
    obtain ⟨hn,ho⟩ := w.toChart.D_exact (sub_mem hx (memC u _)) hz hh.ne'
    rw [map_sub,derivative_C,sub_zero] at hn ho
    have he := (v.mem.mp hd.reg).resolve_left hn
    have hl := (v.mem.mp h.step.rate.reg).resolve_left (div_ne_zero h.ns h.step.nr)
    rw [v.law.div h.ns h.step.nr,h.os] at hl
    exact div_reg h.step.nr (by linarith)
  have hx' : At v (derivative ℂ x*S u/r) (b*(if keep then 1 else 0)) := by
    rw [mul_div_assoc]; exact hd.mul h.step.rate
  obtain ⟨B,hB⟩ := w.toChart.residue (div_mem (sub_mem hx (memC u a)) h.rE) hr
  have he := (h.response hx (show First v r x a B from hB)).eq hx'
  have hm : (m:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h.positive.ne'
  suffices B = (if keep then -b else 0) by rw [← this]; exact hB
  cases keep
  · simp only [Bool.false_eq_true,ite_false,mul_zero] at he ⊢
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hm)
  · rw [h.select rfl] at he
    simp at he
    simp [← he]

end Variation

end

end QS.ClockCurve.Curve.UnitPlace
