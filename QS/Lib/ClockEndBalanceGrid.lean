module

public import QS.Lib.ClockEndBalanceValues
public import QS.Lib.ClockCurveExclusionWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first nonintegral term up to power three in H=1/k.
Keep the unknown integral terms in the relation itself, so all
arithmetic on a row needs only the value and the variation. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock LaurentSeries IntermediateField

noncomputable section

structure Grid {u : Curve} (w : EndPlace u) where
  pole : w.o u.k < 0
  e : Ser
  alg : e ∈ u.E
  nz : e ≠ 0
  pos : 0 < w.o e
  skip : w.o e ≠ -w.o u.k
  skip₂ : w.o e ≠ -2*w.o u.k
  last : w.o e < -3*w.o u.k

namespace Grid

variable {u : Curve} {w : EndPlace u} (f : Grid w)

def Has (x : Ser) (a b : ℂ) :=
  ∃ d j : ℂ, ∃ y : Ser, AtValue w y b ∧ x = c a + c d*u.k⁻¹ + c j*u.k⁻¹^2 + f.e*y

include f in
theorem inv : AtValue w u.k⁻¹ 0 := by
  rw [AtValue,map_zero,sub_zero]
  exact w.small_inv f.pole

theorem third : AtValue w (u.k⁻¹^3/f.e) 0 := by
  rw [AtValue,map_zero,sub_zero]
  refine Or.inr ?_
  rw [w.law.div (pow_ne_zero 3 (inv_ne_zero u.nk)) f.nz,w.law.pow (inv_ne_zero u.nk),
    w.law.inv u.nk,Nat.cast_ofNat]
  linarith [f.last]

include f in
theorem base (a d j : ℂ) : AtValue w (c a + c d*u.k⁻¹ + c j*u.k⁻¹^2) a := by
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    ((AtValue.fixed w a).add ((AtValue.fixed w d).mul f.inv)).add ((AtValue.fixed w j).mul (f.inv.pow 2))

theorem const (a : ℂ) : f.Has (c a) a 0 := by
  exact ⟨0,0,0,by simpa using AtValue.fixed w 0,by simp⟩

theorem ratio {x : Ser} {a b : ℂ} (h : AtValue w ((x-c a)/f.e) b) : f.Has x a b := by
  refine ⟨0,0,_,h,?_⟩
  simp only [map_zero,zero_mul,add_zero,mul_div_cancel₀ _ f.nz,add_sub_cancel]

theorem lift {x : Ser} {b : ℂ} (h : AtValue w (x/f.e) b) : f.Has x 0 b :=
  f.ratio (by rwa [map_zero,sub_zero])

variable {f} {x y : Ser} {a b d r : ℂ}

theorem Has.val (h : f.Has x a b) : AtValue w x a := by
  obtain ⟨l,m,z,hz,rfl⟩ := h
  have he : AtValue w f.e 0 := by rw [AtValue,map_zero,sub_zero]; exact Or.inr f.pos
  simpa only [zero_mul,add_zero] using (f.base a l m).add (he.mul hz)

theorem Has.add (h : f.Has x a b) (g : f.Has y d r) : f.Has (x+y) (a+d) (b+r) := by
  obtain ⟨l,m,z,hz,rfl⟩ := h
  obtain ⟨l',m',z',hz',rfl⟩ := g
  exact ⟨l+l',m+m',_,hz.add hz',by simp only [map_add]; ring⟩

theorem Has.mul (h : f.Has x a b) (g : f.Has y d r) : f.Has (x*y) (a*d) (a*r+b*d) := by
  have hy := g.val
  obtain ⟨l,m,z,hz,rfl⟩ := h
  obtain ⟨l',m',z',hz',rfl⟩ := g
  have hc := f.third.mul ((AtValue.fixed w (m*l'+l*m')).add
    ((AtValue.fixed w (m*m')).mul f.inv))
  have hh := (((f.base a l m).mul hz').add (hz.mul hy)).add hc
  rw [zero_mul,add_zero] at hh
  refine ⟨l*d+a*l',m*d+l*l'+a*m',_,hh,?_⟩
  simp only [map_add,map_mul]
  have he := f.nz
  field_simp
  ring

theorem Has.step (h : f.Has x a b) : f.Has (x*u.k⁻¹) 0 0 := by
  obtain ⟨l,m,z,hz,rfl⟩ := h
  have hh := (f.third.mul (AtValue.fixed w m)).add (hz.mul f.inv)
  rw [mul_zero,zero_mul,zero_add] at hh
  refine ⟨a,l,_,hh,?_⟩
  rw [map_zero]
  have he := f.nz
  have hk := u.nk
  field_simp
  ring

theorem Has.coeffs (h : f.Has 0 a b) : a = 0 ∧ b = 0 := by
  have ha := h.val.unique (by simpa using AtValue.fixed w 0)
  subst a
  refine ⟨rfl,?_⟩
  obtain ⟨l,m,z,hz,h⟩ := h
  by_contra hb
  obtain ⟨hn,ho⟩ := Place.small.unit hz hb
  rw [map_zero,zero_add] at h
  have ne := mul_ne_zero f.nz hn
  have hu := w.law.mul _ _ f.nz hn
  rw [ho,add_zero] at hu
  by_cases hl : l = 0
  · rw [hl,map_zero,zero_mul,zero_add] at h
    have hm : c m ≠ 0 := by intro hm; rw [hm,zero_mul,zero_add] at h; exact ne h.symm
    rw [eq_neg_of_add_eq_zero_right h.symm,w.law.neg (mul_ne_zero hm (pow_ne_zero 2 (inv_ne_zero u.nk))),
      w.law.mul _ _ hm (pow_ne_zero _ (inv_ne_zero u.nk)),w.ord_c hm,w.law.pow (inv_ne_zero u.nk),
      w.law.inv u.nk,Nat.cast_ofNat] at hu
    exact f.skip₂ (by linarith)
  have hh := (AtValue.fixed w l).add ((AtValue.fixed w m).mul f.inv)
  rw [mul_zero,add_zero] at hh
  obtain ⟨h₁,h₂⟩ := Place.small.unit hh hl
  rw [show c l*u.k⁻¹ + c m*u.k⁻¹^2 = (c l+c m*u.k⁻¹)*u.k⁻¹ by ring] at h
  rw [eq_neg_of_add_eq_zero_right h.symm,w.law.neg (mul_ne_zero h₁ (inv_ne_zero u.nk)),
    w.law.mul _ _ h₁ (inv_ne_zero u.nk),h₂,zero_add,w.law.inv u.nk] at hu
  exact f.skip hu.symm

def window (f : Grid w) : Slice.Window u where
  base := w
  keep := false
  rel := f.Has
  const := f.const
  add := Has.add
  mul _ h g := h.mul g
  step _ h := h.step
  coeffs _ h := h.coeffs

end Grid

end

end QS.ClockCurve.Curve
