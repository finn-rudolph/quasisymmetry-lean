module

public import QS.Lib.ClockOrdinaryPoleSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A potential first fractional coefficient between m and m + 1.
The omitted integer part can be an arbitrary polynomial, so the same
two-entry window works at every height. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole.Series

open ActiveClock TaylorField IntermediateField LaurentSeries

noncomputable section

structure Gap (u : Curve) (w : Place) where
  site : OrdinaryPole u w
  m : ℕ
  e : Ser
  alg : e ∈ u.E
  nz : e ≠ 0
  above : w.small (e / q u ^ m)
  below : w.small (q u ^ (m+1) / e)

namespace Gap

variable {u : Curve} {w : Place} (f : Gap u w)

def order := -rate u w f.e
def speed := -(f.order:ℂ)

theorem little : w.small f.e := by
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (q_ne u))] using
    f.above.mul (w.reg.pow_mem (q_small f.site).regular f.m)

theorem bounds : (f.m:ℚ) < f.order ∧ f.order < f.m+1 := by
  have ha := f.above.resolve_left (div_ne_zero f.nz (pow_ne_zero _ (q_ne u)))
  have hb := f.below.resolve_left (div_ne_zero (pow_ne_zero _ (q_ne u)) f.nz)
  rw [w.law.div f.nz (pow_ne_zero _ (q_ne u)),w.law.pow (q_ne u),q,w.law.inv u.nk] at ha
  rw [w.law.div (pow_ne_zero _ (q_ne u)) f.nz,w.law.pow (q_ne u),q,w.law.inv u.nk] at hb
  push_cast at hb
  rw [order,rate,← neg_div,lt_div_iff_of_neg f.site.pole,div_lt_iff_of_neg f.site.pole]
  constructor <;> linarith

theorem off (j : ℕ) : f.order ≠ j := by
  intro he
  have hb := f.bounds
  rw [he] at hb
  have h₁ : f.m < j := by exact_mod_cast hb.1
  have h₂ : j < f.m+1 := by exact_mod_cast hb.2
  omega

theorem log : w.small (derivative ℂ f.e/f.e/u.P-c f.speed) := by
  rw [speed,order,Rat.cast_neg,neg_neg]
  exact f.site.log f.alg f.nz

def Has (x : Ser) (a b : ℂ) :=
  w.small (x-c a) ∧ ∃ p : Polynomial ℂ, w.small ((x-ev u p)/f.e-c b)

theorem const (a : ℂ) : f.Has (c a) a 0 :=
  ⟨Or.inl (sub_self _), Polynomial.C a, Or.inl (by simp [ev_C])⟩

theorem phase : f.Has (q u) 0 0 :=
  ⟨by simpa only [map_zero,sub_zero] using q_small f.site, Polynomial.X, Or.inl (by simp [ev_X])⟩

variable {f} {x y : Ser} {a b d r : ℂ}

theorem Has.reg (h : f.Has x a b) : x ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem h.1.regular (w.const a)

theorem Has.coeffs (h : f.Has 0 a b) : a = 0 ∧ b = 0 := by
  obtain ⟨ha,p,hp⟩ := h
  rw [zero_sub,← map_neg] at ha
  refine ⟨neg_eq_zero.mp ha.const_zero,?_⟩
  have hh := w.reg.add_mem hp.regular (w.const b)
  rw [sub_add_cancel] at hh
  have he : w.small (ev u (-p)/q u^f.m) := by
    convert f.above.mul hh using 1
    rw [map_neg,zero_sub]
    have hn := f.nz
    field_simp
  obtain ⟨s,hs⟩ := order_dvd f.site he
  have hl := f.below.mul (ev_reg f.site s)
  rw [div_mul_eq_mul_div,← ev_X,← map_pow,← map_mul,← hs,map_neg,← zero_sub] at hl
  have hz := hl.sub hp
  rw [sub_sub_cancel] at hz
  exact hz.const_zero

theorem Has.add (h : f.Has x a b) (g : f.Has y d r) : f.Has (x+y) (a+d) (b+r) := by
  obtain ⟨hx,p,hp⟩ := h
  obtain ⟨hy,s,hs⟩ := g
  refine ⟨?_,p+s,?_⟩
  · convert hx.add hy using 1
    rw [map_add]
    ring
  · convert hp.add hs using 1
    rw [map_add,map_add]
    ring

theorem Has.mul (h : f.Has x a b) (g : f.Has y d r) : f.Has (x*y) (a*d) (a*r+b*d) := by
  have hreg := g.reg
  obtain ⟨hx,p,hp⟩ := h
  obtain ⟨hy,s,hs⟩ := g
  refine ⟨?_,p*s,?_⟩
  · convert (hx.mul hreg).add (hy.mul (w.const a)) using 1
    rw [map_mul]
    ring
  · have hh := w.reg.add_mem hp.regular (w.const b)
    rw [sub_add_cancel] at hh
    have hl := hx.sub (f.little.mul hh)
    rw [mul_div_cancel₀ _ f.nz] at hl
    convert (((hp.mul hreg).add (hs.mul (ev_reg f.site p))).add (hy.mul (w.const b))).add
      (hl.mul (w.const r)) using 1
    simp only [map_mul,map_add]
    ring

theorem Has.unique (h : f.Has x a b) (g : f.Has x a d) : b = d := by
  have hh := h.add ((f.const (-1)).mul g)
  simp only [map_neg,map_one,neg_one_mul,add_neg_cancel] at hh
  rw [show x + -1*x = 0 by ring] at hh
  apply sub_eq_zero.mp
  convert hh.coeffs.2 using 1
  ring

theorem Has.D (h : f.Has x a b) (hx : x ∈ u.E) : f.Has (derivative ℂ x / u.P) 0 (f.speed*b) := by
  have hr := h.reg
  obtain ⟨_,p,hp⟩ := h
  refine ⟨by rw [map_zero,sub_zero]; exact f.site.D_small hx hr,flow p,?_⟩
  have he := w.reg.add_mem hp.regular (w.const b)
  rw [sub_add_cancel] at he
  have hd := f.site.D_small (div_mem (sub_mem hx (ev_mem p)) f.alg) he
  convert (hd.add (f.log.mul he)).add (hp.mul (w.const f.speed)) using 1
  rw [div_eq_mul_inv (x-ev u p),derivative_mul,map_sub,ev_D,derivative_inv f.nz,map_mul]
  have hn := f.nz
  have hn' := nP u
  field_simp
  ring

end Gap

end

end QS.ClockCurve.Curve.OrdinaryPole.Series
