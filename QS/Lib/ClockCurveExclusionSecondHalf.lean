module

public import QS.Lib.ClockCurveExclusionHalfTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The next fractional correction after 3/2. Remove a multiple of
the exact eigenfunction eta from all three residuals, then repeat the
same indicial test. This is why the window can hide one eigenfunction
in addition to the unknown coefficient of 1/k. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Fraction w} {r L t : ℂ}

theorem Fraction.eta_eq (hs : f.order = 3/2) : w.o f.e = w.o u.eta := by
  rw [Fraction.order,EndPlace.index,← neg_div,div_eq_iff w.pole.ne] at hs
  linarith [eta_order w]

theorem Fraction.ratio (hs : f.order = 3/2) : ∃ j : ℂ, w.small (f.e/u.eta-c j) := by
  have hr : f.e/u.eta ∈ w.reg :=
    Or.inr (by rw [w.law.div f.nz u.eta_ne,Fraction.eta_eq hs,sub_self])
  exact w.residue (u.mem_E.mp (div_mem f.alg u.eta_mem)) hr u.nz w.pole.ne

namespace Residual

variable (z : Residual w)

def cut (hk : -w.o u.k < w.o u.eta) (a : ℂ) : Residual w where
  x := z.x-c a*u.eta
  a := z.a
  b := z.b
  alg := sub_mem z.alg (mul_mem (C_mem _ _) u.eta_mem)
  jet := by
    unfold Jet
    have he : w.small (u.eta*u.k) := by
      right
      rw [w.law.mul _ _ u.eta_ne u.nk]
      linarith
    convert (show w.small ((z.x-c z.a)*u.k-c z.b) from z.jet).sub
      (he.mul (w.const a)) using 1
    ring

variable (hk : -w.o u.k < w.o u.eta)
include hk

theorem drop {a j : ℂ} (h : f.Has z.x z.a a) (hs : f.order = 3/2)
    (hj : w.small (f.e/u.eta-c j)) : w.small ((z.cut hk (a*j)).err/u.eta) := by
  have hf := h.actual hs (by rw [Fraction.eta_eq hs]; exact hk) z.jet
  have hh : f.e/u.eta ∈ w.reg := by
    simpa only [sub_add_cancel] using w.reg.add_mem hj.regular (w.const j)
  convert (hf.mul hh).add (hj.mul (w.const a)) using 1
  simp only [err,cut,map_mul]
  have hn := f.nz
  have hm := u.eta_ne
  have hu := u.nk
  field_simp
  ring

theorem restore {a d : ℂ} (h : f.Has (z.cut hk a).x z.a d) (he : w.o u.eta < w.o f.e) :
    f.Has z.x z.a d := by
  obtain ⟨l,j,hl⟩ := h
  refine ⟨l,j+a,?_⟩
  convert hl using 1
  have hq : f.hidden = u.eta := by rw [Fraction.hidden, ite_eq_left ⟨hk,he⟩]
  simp only [hq,cut,map_add]
  ring

omit hk in
theorem later (h : w.small (z.err/u.eta)) (ha : f.Has z.x z.a 1) : w.o u.eta < w.o f.e := by
  by_contra! hn
  have hm : u.eta/f.e ∈ w.reg := Or.inr (by
    rw [w.law.div u.eta_ne f.nz]
    exact sub_nonneg.mpr hn)
  have h₀ : f.Has z.x z.a 0 := by
    apply f.raw (b := z.b)
    rw [map_zero,sub_zero]
    convert h.mul hm using 1
    rw [err]
    have hh := u.eta_ne
    have hz := f.nz
    field_simp
  exact one_ne_zero (ha.unique h₀)

end Residual

end

end QS.ClockCurve.Curve

end

public section

namespace QS.ClockCurve.Curve.Expansion

open ActiveClock TaylorField LaurentSeries

variable {u : Curve} {w : EndPlace u} {r L t : ℂ} (h : Expansion w r L t)
include h

theorem remain (ht : t ≠ 0) (hr : r ≠ 0) (hk : -w.o u.k < w.o u.eta)
    (a b d : ℂ)
    (hp : w.small ((h.pErr.cut hk a).err/u.eta))
    (hy : w.small ((h.yErr.cut hk b).err/u.eta))
    (hz : w.small (((h.zErr ht hr).cut hk d).err/u.eta)) :
    (h.pErr.cut hk a).done ∧ (h.yErr.cut hk b).done ∧ ((h.zErr ht hr).cut hk d).done := by
  by_contra hn
  obtain ⟨f,A,B,D,h₀,h₁,h₂,h₃,h₄⟩ :=
    (h.pErr.cut hk a).first (h.yErr.cut hk b) ((h.zErr ht hr).cut hk d) h.hk hn
  have he : w.o u.eta < w.o f.e := by
    rcases h₄ with rfl | rfl | rfl
    · exact (h.pErr.cut hk a).later hp h₁
    · exact (h.yErr.cut hk b).later hy h₂
    exact ((h.zErr ht hr).cut hk d).later hz h₃
  have hx : f.Has u.P (Complex.I*u.n) A := h.pErr.restore hk (a := a) h₁ he
  have hy' : f.Has (u.Y/u.k) t B := h.yErr.restore hk (a := b) h₂ he
  have hz' : f.Has (u.z/u.k) (-u.n/(t*r)) D := (h.zErr ht hr).restore hk (a := d) h₃ he
  have hko := h.eq_ord ht hr
  obtain ⟨hq,hm⟩ := f.system h.spin hko (f.tilt h) hx hy' hz'
  have hne : ¬(A = 0 ∧ B = 0) := by
    rintro ⟨ha,hb⟩
    have hd := hx.z_zero hz' hko ha
    simp only [ha,hb,hd,zero_ne_one,or_self] at h₄
  have hs : 1 < f.order := by
    rw [Fraction.order,EndPlace.index,← hko,← neg_div,lt_div_iff_of_neg h.hk]
    linarith
  have hd : det (t^2) f.order = 0 := by
    by_contra h'
    exact hne (hq.invert u.nn h')
  have hh := (minor_root hs (f.bounds hko).2.2 hd (hq.third hm u.nn ht hne)).1
  exact he.ne (Fraction.eta_eq hh).symm

theorem sum_bound (ht : t ≠ 0) (hr : r ≠ 0) (hn : ¬ IntegralTop w r L) :
    u.H (-1) 0 - u.Principal (-1) 0 r L ∈ w.reg := by
  obtain ⟨f,a,b,d,h₀,hp,hy,hz,hm,hne,hs,hs',hq,hM⟩ := h.failure ht hr hn
  obtain ⟨he,hg⟩ := minor_root hs hs' hq hM
  have hc := hp.z_constraint hz
  rw [Fraction.speed,he] at hc
  rw [he] at hm
  push_cast at hc hm
  have hv := half_coeff u.nn ht hr (h.spin.trans hg) hm hc
  obtain ⟨j,hj⟩ := Fraction.ratio he
  have hk := h₀.trans_eq (Fraction.eta_eq he)
  obtain ⟨_,h₁,h₂⟩ := h.remain ht hr hk (a*j) (b*j) (d*j)
    (h.pErr.drop hk hp he hj) (h.yErr.drop hk hy he hj) ((h.zErr ht hr).drop hk hz he hj)
  have hh := w.reg.add_mem (h.sum_linear ht hr) (w.reg.add_mem
    (w.reg.mul_mem (w.const (2*(t^2+1)*u.n*(t*r))) h₂)
    (w.reg.mul_mem (w.const (2*u.n^2*t)) h₁))
  have hx := congrArg c hv
  rw [map_add,map_mul c _ d,map_mul c _ b,map_zero] at hx
  convert hh using 1
  simp only [Residual.err,Residual.cut,zErr,yErr,map_mul c d,map_mul c b]
  linear_combination c j*u.eta*u.k^2*hx

end QS.ClockCurve.Curve.Expansion
