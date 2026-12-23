module

public import QS.Lib.ClockCurveExclusionEuler
public import QS.Lib.ParticularAlgClock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A coefficient strictly between orders zero and two, off the
integer lattice. The unknown multiple of 1/k is deliberately hidden.
This makes the same first-variation test work on both sides of 1. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

/-- An exact eigenfunction at the possible intermediate resonance.
Its square is in the original field. -/
def eta (u : Curve) := ParticularAlg.wave u.s (-3*u.d.profiles.n/2)

theorem eta_sq (u : Curve) : u.eta^2 = (u.z⁻¹)^3 := by
  change ParticularAlg.wave u.s (-3*u.d.profiles.n/2) ^ 2 = ((ParticularAlg.wave u.s u.d.profiles.n)⁻¹)^3
  rw [← ParticularAlg.wave_neg,← ParticularAlg.wave_nat,← ParticularAlg.wave_nat]
  congr 1
  push_cast
  ring

theorem eta_mem (u : Curve) : u.eta ∈ u.E := by
  apply u.mem_E.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [u.eta_sq]
  exact algebraic_of_mem (pow_mem (inv_mem (mem_adjoin_simple_self _ _)) _)

theorem eta_ne (u : Curve) : u.eta ≠ 0 := taylorLaurent_clock_ne_zero _

theorem eta_order {u : Curve} (w : EndPlace u) : 2*w.o u.eta = -3*w.o u.z := by
  have hh := congrArg w.o u.eta_sq
  rw [w.law.pow u.eta_ne,w.law.pow (inv_ne_zero u.nz),w.law.inv u.nz] at hh
  push_cast at hh
  linarith

structure Fraction {u : Curve} (w : EndPlace u) where
  pole : w.o u.k < 0
  e : Ser
  alg : e ∈ u.E
  nz : e ≠ 0
  pos : 0 < w.o e
  off : w.o e ≠ -w.o u.k
  bound : w.o e < -(2*w.o u.k)

namespace Fraction

variable {u : Curve} {w : EndPlace u} (f : Fraction w)

def hidden := if -w.o u.k < w.o u.eta ∧ w.o u.eta < w.o f.e then u.eta else 0

theorem skip_mem : f.hidden ∈ u.E := by
  unfold hidden
  split
  · exact u.eta_mem
  exact zero_mem _

theorem skip_order (hn : f.hidden ≠ 0) :
    -w.o u.k < w.o f.hidden ∧ w.o f.hidden < w.o f.e := by
  by_cases hh : -w.o u.k < w.o u.eta ∧ w.o u.eta < w.o f.e
  · rw [hidden,ite_eq_left hh]
    exact hh
  rw [hidden,ite_eq_right hh] at hn
  exact (hn rfl).elim

theorem skip_small : w.small (f.hidden*u.k) := by
  by_cases hn : f.hidden = 0
  · exact Or.inl (by rw [hn,zero_mul])
  right
  rw [w.law.mul _ _ hn u.nk]
  linarith [(f.skip_order hn).1]

theorem D_skip : derivative ℂ f.hidden =
    c (Complex.I*((-3*u.d.profiles.n/2:ℝ):ℂ))*f.hidden := by
  unfold hidden
  split
  · exact derivative_taylorLaurent_clock _
  rw [map_zero,mul_zero]

def Has (x : Ser) (a d : ℂ) :=
  ∃ b j : ℂ, w.small ((x-c a-c b/u.k-c j*f.hidden)/f.e-c d)

theorem raw {x : Ser} {a d b : ℂ} (h : w.small ((x-c a-c b/u.k)/f.e-c d)) :
    f.Has x a d := ⟨b,0,by rwa [map_zero,zero_mul,sub_zero]⟩

theorem little : w.small f.e := Or.inr f.pos

theorem short : w.small (u.k⁻¹^2/f.e) := by
  right
  rw [w.law.div (pow_ne_zero 2 (inv_ne_zero u.nk)) f.nz,w.law.pow (inv_ne_zero u.nk),
    w.law.inv u.nk]
  norm_num
  linarith [f.bound]

theorem const (a : ℂ) : f.Has (c a) a 0 := by
  refine f.raw (b := 0) (Or.inl ?_)
  simp only [sub_self,map_zero,zero_div]

variable {f} {x y : Ser} {a b d r : ℂ}

theorem Has.first (h : f.Has x a d) : w.small (x-c a) := by
  obtain ⟨l,j,hl⟩ := h
  have hm := w.reg.add_mem hl.regular (w.const d)
  rw [sub_add_cancel] at hm
  have hs := (w.small_inv f.pole).mul (w.reg.add_mem (w.const l)
    (w.reg.mul_mem (w.const j) f.skip_small.regular))
  convert (f.little.mul hm).add hs using 1
  rw [mul_div_cancel₀ _ f.nz]
  have hk := u.nk
  field_simp
  ring

theorem Has.reg (h : f.Has x a d) : x ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem h.first.regular (w.const a)

theorem Has.coeffs (h : f.Has 0 a d) : a = 0 ∧ d = 0 := by
  have ha := h.first
  rw [zero_sub,← map_neg] at ha
  have ha' := neg_eq_zero.mp ha.const_zero
  refine ⟨ha',?_⟩
  obtain ⟨l,j,hl⟩ := h
  rw [ha',map_zero,sub_self,zero_sub] at hl
  by_contra hd
  obtain ⟨hn,ho⟩ := hl.unit hd
  have h₁ : -(c l/u.k)-c j*f.hidden ≠ 0 := by intro hh; rw [hh,zero_div] at hn; contradiction
  rw [w.law.div h₁ f.nz] at ho
  by_cases hh : l = 0
  · rw [hh,map_zero,zero_div,neg_zero,zero_sub] at h₁ ho
    have hx := neg_ne_zero.mp h₁
    have hs := right_ne_zero_of_mul hx
    rw [w.law.neg hx,w.law.mul _ _ (left_ne_zero_of_mul hx) hs,
      w.ord_c (left_ne_zero_of_mul hx)] at ho
    linarith [(f.skip_order hs).2]
  have hm : w.small ((-(c l/u.k)-c j*f.hidden)*u.k-c (-l)) := by
    convert f.skip_small.mul (w.const (-j)) using 1
    rw [map_neg,map_neg]
    have hk := u.nk
    field_simp
    ring
  have he := (hm.unit (neg_ne_zero.mpr hh)).2
  rw [w.law.mul _ _ h₁ u.nk] at he
  exact f.off (by linarith)

theorem Has.add (h : f.Has x a d) (g : f.Has y b r) : f.Has (x+y) (a+b) (d+r) := by
  obtain ⟨l,j,hl⟩ := h
  obtain ⟨m,k,hm⟩ := g
  refine ⟨l+m,j+k,?_⟩
  convert hl.add hm using 1
  simp only [map_add]
  ring

theorem Has.lower (h : f.Has x a d) : w.small ((x-c a)/u.k/f.e) := by
  obtain ⟨l,j,hl⟩ := h
  have he := w.reg.add_mem hl.regular (w.const d)
  rw [sub_add_cancel] at he
  convert ((w.small_inv f.pole).mul he).add (f.short.mul (w.reg.add_mem (w.const l)
    (w.reg.mul_mem (w.const j) f.skip_small.regular))) using 1
  have hk := u.nk
  have hn := f.nz
  field_simp
  ring

theorem Has.mul (h : f.Has x a d) (g : f.Has y b r) :
    f.Has (x*y) (a*b) (a*r+d*b) := by
  have hy₀ := g.first
  have hy := g.reg
  have hlow := g.lower
  obtain ⟨l,j,hl⟩ := h
  obtain ⟨m,k,hm⟩ := g
  refine ⟨l*b+a*m,j*b+a*k,?_⟩
  have hh := hlow.mul (w.reg.add_mem (w.const l)
    (w.reg.mul_mem (w.const j) f.skip_small.regular))
  convert (((hl.mul hy).add (hm.mul (w.const a))).add hh).add (hy₀.mul (w.const d)) using 1
  simp only [map_mul,map_add]
  have hk := u.nk
  have hn := f.nz
  field_simp
  ring

theorem Has.step (h : f.Has x a d) : f.Has (x*u.k⁻¹) 0 0 := by
  have hi : f.Has u.k⁻¹ 0 0 := by
    refine f.raw (b := 1) (Or.inl ?_)
    simp only [map_zero,sub_zero,map_one,one_div,sub_self,zero_div]
  simpa only [mul_zero,add_zero] using h.mul hi

end Fraction

end

end QS.ClockCurve.Curve
