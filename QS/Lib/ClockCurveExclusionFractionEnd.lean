module

public import QS.Lib.ClockCurveExclusionMinorRoot
public import QS.Lib.ClockCurveExclusionMinorCode
public import QS.Lib.ClockCurveExclusionFractionRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! M at any noninteger order below two. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift.Frac.Args

open ActiveClock Form

variable (v : Args) {w : EndPlace v.z.u} {f : Fraction w}

theorem extra (ht : v.z.t^2 = v.z.u.g) (hs : v.z.L = f.order)
    (hi : Input f.window v.env source (jetVars v.z.u.d v.z.u.s))
    (hq : Response v.z.u.n v.z.t v.p v.y f.order) :
    ThirdResponse v.z.u.n v.z.t v.p v.y f.order := by
  have hu : U.val v.env = 4*v.z.t^2+1 := by
    simp only [U,g,Form.sq,val]
    push_cast
    change 4*(v.z.t*v.z.t)+1 = _
    ring
  have hv : V.val v.env = v.z.t*(4*f.order-6) := by
    simp only [V,val]
    push_cast
    change v.z.t*(4*v.z.L + -6) = _
    rw [hs]
    ring
  have hX : X.val v.env = (232*(f.order:ℂ)-852)*v.z.t^4+
      (64*f.order-184)*v.z.t^2+2 := by
    simp only [X,sum,g,Form.sq,val]
    push_cast
    change (232*v.z.L + -852)*(v.z.t*v.z.t*(v.z.t*v.z.t))+
      ((64*v.z.L + -184)*(v.z.t*v.z.t)+2) = _
    rw [hs]
    ring
  have hY : Y.val v.env = v.z.t*((248*(f.order:ℂ)^2-1280*f.order+1324)*v.z.t^2-
      6*(f.order:ℂ)^2+22*f.order-44) := by
    simp only [Y,sum,g,Form.sq,val]
    push_cast
    change v.z.t*((248*(v.z.L*v.z.L)+(-1280*v.z.L+1324))*(v.z.t*v.z.t)+
      (-6*(v.z.L*v.z.L)+(22*v.z.L + -44))) = _
    rw [hs]
    ring
  have he := v.checked ht hi m v.z.u.four_rows.1.m
  have hn : n.val v.env = v.z.u.n := rfl
  have hj : J.val v.env = Complex.I := rfl
  have ha : a.val v.env = v.p := rfl
  have hb : b.val v.env = v.y := rfl
  simp only [Frac.third,prod,lin,val,hu,hv,hX,hY,hn,hj,ha,hb] at he
  push_cast at he
  unfold ThirdResponse
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-6:ℂ) ≠ 0) v.z.u.nn)
  linear_combination he + 18*v.z.u.n*(Lift.D.val v.env)*hq.1

end QS.ClockCurve.Curve.Slice.Lift.Frac.Args

end

/-! The indicial test for the first fractional term. -/

public section

namespace QS.ClockCurve.Curve

open Slice.Lift

variable {u : Curve} {w : EndPlace u} {t r L : ℂ}

theorem Fraction.system (f : Fraction w) {a b d : ℂ} (ht : t^2 = u.g)
    (hk : w.o u.k = w.o u.z)
    (hx : f.Has u.x (-Complex.I*u.n) 0)
    (hp : f.Has u.P (Complex.I*u.n) a)
    (hy : f.Has (u.Y/u.k) t b)
    (hz : f.Has (u.z/u.k) (-u.n/(t*r)) d) :
    Response u.n t a b f.order ∧ ThirdResponse u.n t a b f.order := by
  obtain ⟨a₁,ha,ha'⟩ := hz.modes hk (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  obtain ⟨a₂,hb,hb'⟩ := hz.modes hk (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  obtain ⟨a₃,he,_⟩ := hz.modes hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)
  obtain ⟨a₄,hf,_⟩ := hz.modes hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)
  let z : Frac.Args := ⟨⟨u,t,f.order,r,a₁,a₂,a₃,a₄⟩,a,b⟩
  have hi := Frac.Args.input (v := z) (f := f) rfl hx hp hy ha ha' hb hb' he hf
  have h := z.rows (f := f) ht rfl hk hi
  exact ⟨h,z.extra (f := f) ht rfl hi h⟩

theorem Expansion.failure (h : Expansion w r L t) (ht : t ≠ 0) (hr : r ≠ 0)
    (hn : ¬ IntegralTop w r L) :
    ∃ (f : Fraction w) (a b d : ℂ), -w.o u.k < w.o f.e ∧
      f.Has u.P (Complex.I*u.n) a ∧ f.Has (u.Y/u.k) t b ∧
      f.Has (u.z/u.k) (-u.n/(t*r)) d ∧ ThirdResponse u.n t a b f.order ∧
      ¬(a = 0 ∧ b = 0) ∧ 1 < f.order ∧ f.order < 2 ∧ det u.g f.order = 0 ∧ detM u.g f.order = 0 := by
  have hk := h.eq_ord ht hr
  have hd : ¬ (h.pErr.done ∧ h.yErr.done ∧ (h.zErr ht hr).done) :=
    fun e => hn (h.integral ht hr e.2.2 e.2.1)
  obtain ⟨f,a,b,d,h₀,hp,hy,hz,h₁⟩ :=
    h.pErr.first h.yErr (h.zErr ht hr) h.hk hd
  have hs : 1 < f.order := by
    rw [Fraction.order,EndPlace.index,← hk,← neg_div,lt_div_iff_of_neg h.hk]
    linarith
  have hz' : f.Has (u.z/u.k) (-u.n/(t*r)) d := hz
  have hp' : f.Has u.P (Complex.I*u.n) a := hp
  have hy' : f.Has (u.Y/u.k) t b := hy
  obtain ⟨he,hm⟩ := f.system h.spin hk (f.tilt h) hp' hy' hz'
  have hne : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨ha,hb⟩
    have hd' := hp'.z_zero hz' hk ha
    simp only [ha,hb,hd',zero_ne_one,or_self] at h₁
  refine ⟨f,a,b,d,h₀,hp',hy',hz',hm,hne,hs,(f.bounds hk).2.2,?_,?_⟩
  · rw [← h.spin]
    by_contra hd
    exact hne (he.invert u.nn hd)
  · rw [← h.spin]
    exact he.third hm u.nn ht hne

theorem Expansion.obstructed (h : Expansion w r L t) (ht : t ≠ 0) (hr : r ≠ 0)
    (hn : ¬ IntegralTop w r L) :
    ∃ s : ℚ, 1 < s ∧ s < 2 ∧ det u.g s = 0 ∧ detM u.g s = 0 := by
  obtain ⟨f,_,_,_,_,_,_,_,_,_,h'⟩ := h.failure ht hr hn
  exact ⟨f.order,h'⟩

theorem Expansion.principal (h : Expansion w r L t) (ht : t ≠ 0) (hr : r ≠ 0)
    (hi : NoFraction u.g) : IntegralTop w r L := by
  by_contra hn
  obtain ⟨s,h₁,h₂,he,_⟩ := h.obstructed ht hr hn
  exact hi s h₁ h₂ he

end QS.ClockCurve.Curve
