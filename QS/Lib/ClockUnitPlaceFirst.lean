module

public import QS.Lib.ClockUnitPlaceClassify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Two terms in a ramified scale r at or before the arclength term.
Omitted terms need only have strictly higher order. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

def First (v : Place) (r x : Ser) (a b : ℂ) := At v ((x-c a)/r) b

namespace First

variable {d e : ℂ}

theorem first (h : First v r x a b) (hr : v.small r) (hn : r ≠ 0) : At v x a := by
  change v.small (x-c a)
  simpa only [div_mul_cancel₀ _ hn] using mul_sm hr (Ramification.Near.reg h)

theorem fixed (v : Place) (r : Ser) (a : ℂ) : First v r (c a) a 0 := by
  rw [First,sub_self,zero_div,At.zero]
  exact Or.inl rfl

theorem add (h : First v r x a b) (g : First v r y d e) :
    First v r (x+y) (a+d) (b+e) := by
  unfold First at *
  convert h.add g using 1
  rw [map_add]
  ring

theorem neg (h : First v r x a b) : First v r (-x) (-a) (-b) := by
  unfold First at *
  convert h.neg using 1
  rw [map_neg]
  ring

theorem sub (h : First v r x a b) (g : First v r y d e) :
    First v r (x-y) (a-d) (b-e) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : First v r x a b) (hr : v.small r) (hn : r ≠ 0)
    (g : First v r y d e) : First v r (x*y) (a*d) (a*e+b*d) := by
  have hx := h.first hr hn
  unfold First at *
  convert (hx.mul g).add (h.mul (At.fixed v d)) using 1
  rw [map_mul]
  ring

theorem inv (h : First v r x a b) (hr : v.small r) (hn : r ≠ 0) (ha : a ≠ 0) :
    First v r x⁻¹ a⁻¹ (-b*a⁻¹*a⁻¹) := by
  have hx := h.first hr hn
  have h₁ := (hx.unit ha).1
  have h₂ := (map_ne_zero c).mpr ha
  unfold First at *
  convert (h.neg.mul (At.fixed v a⁻¹)).mul (hx.inv ha) using 1
  rw [map_inv₀]
  field_simp
  ring

theorem unique (h : First v r 0 a b) (hr : v.small r) (hn : r ≠ 0) : a = 0 ∧ b = 0 := by
  have he := (h.first hr hn).eq (At.zero.mpr (Or.inl rfl))
  rw [First,he,map_zero,sub_zero,zero_div] at h
  exact ⟨he,h.eq (At.zero.mpr (Or.inl rfl))⟩

end First

structure Step (v : Place) (s r : Ser) (keep : Bool) : Prop where
  ns : s ≠ 0
  nr : r ≠ 0
  ss : v.small s
  sr : v.small r
  rate : At v (s/r) (if keep then 1 else 0)

namespace Step

variable {keep : Bool} (h : Step v s r keep)
include h

theorem lower (hx : First v r x a b) {g : Grade} (hg : pureG g = true)
    (hn : g ≠ Grade.plain 0) :
    First v r (x*(primary h.ns).atG g) 0 (if keep = true ∧ g = Grade.plain 1 then a else 0) := by
  obtain ⟨d,p,q⟩ := g
  obtain ⟨rfl,rfl,hd⟩ : p = 0 ∧ q = 0 ∧ 0 ≤ d := of_decide_eq_true hg
  rw [show (Grade.mk d 0 0) = Grade.plain d from rfl,Scales.plain,
    First,map_zero,sub_zero]
  change At v (x*s^d/r) _
  have hx' := hx.first h.sr h.nr
  rw [mul_div_assoc]
  by_cases he : d = 1
  · subst d
    rw [zpow_one]
    convert hx'.mul h.rate using 1
    split_ifs <;> simp_all
  · rw [ite_eq_right (by simp [Grade.plain,he]),At.zero]
    have hpos : 0 < (d-1).toNat := by
      have : d ≠ 0 := fun h₀ => hn (by rw [h₀]; rfl)
      omega
    have hh : v.small (s^(d-1).toNat) := by
      simpa only [mul_zero] using! Higher.pow h.ss v.law hpos
    have eq : s^d/r = s^(d-1).toNat * (s/r) := by
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ h.ns,zpow_one]
      have hs := h.ns
      field_simp
    rw [eq]
    exact mul_sm (hh.mul h.rate.reg) hx'.reg

def window : Window where
  l := primary h.ns
  allow := pureG
  keep := keep
  rel := First v r
  fixed := First.fixed v r
  add := First.add
  mul a b := a.mul h.sr h.nr b
  unique a := a.unique h.sr h.nr
  lower hh hg hn := h.lower hh hg hn

end Step

def S (u : Curve) := u.x⁻¹

namespace Tuned

variable {j : ℂ} {w : Sample u v} (e : Tuned w j)
include e

theorem nx : u.x ≠ 0 := (mul_ne_zero_iff.mp (e.xt.unit one_ne_zero).1).1
theorem ns : S u ≠ 0 := inv_ne_zero e.nx

theorem ratio : At v (S u / w.t) 1 := by
  convert e.xt.inv one_ne_zero using 1
  · rw [S,mul_inv,div_eq_mul_inv]
  · rw [inv_one]

theorem os : v.o (S u) = w.θ := w.toChart.scale e.ratio e.ns one_ne_zero
theorem ss : v.small (S u) := Or.inr (by rw [e.os]; exact w.pos)
theorem qs : v.small (component u j / S u) := by
  convert e.low.mul e.xt.reg using 1
  have ht := w.nt
  rw [S,div_inv_eq_mul]
  field_simp

theorem ys : At v (u.Y*S u) (-j) := by
  have yt : At v (u.Y*w.t) (-j) := by
    convert (At.fixed v j).mul ((At.zero.mpr e.qt).sub e.pt) using 1
    · rw [component_id u e.js]
      ring
    · ring
  convert yt.mul e.ratio using 1
  · have ht := w.nt
    field_simp
  · ring

theorem ds : At v ((derivative ℂ (S u)-c (-1))/S u) (2*j*u.n*(w.k⁻¹)^2) := by
  have hs := reg_scale w.drift_reg e.ss
  have h := At.neg (hs.add (e.ys.mul w.slope_at))
  convert h using 1
  · have hn := e.nx
    rw [S,derivative_inv hn,Sample.ric,map_neg,map_one]
    field_simp
    ring
  · rw [inv_pow]
    ring

end Tuned

theorem s_mem (u : Curve) : S u ∈ u.E := inv_mem u.state.2.2.2.1

end

end QS.ClockCurve.Curve.UnitPlace
