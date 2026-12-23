module

public import QS.Proofs.FlatFrontierFixedRemainder
import Mathlib.Tactic.Ring

/-! Retain only the principal terms of Xy and Xd. By applying one angular derivative at a time to
the four equations and Ph, one controls the fields and their first transverse derivatives at
the cost of one angular derivative of sigma and X sigma. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

variable {ε L : ℝ} {w : Fields} {P : Budget} {A : Set ℝ}

/-- c = −ℓ/scaleT, f = ℓ qY and g is the pressure forcing.
All along the active set the couplings and errors retain their jets. -/
structure Sharp (H : System ε L P A w) (c f g : Field) : Prop where
  rc : SmoothPeriod ε L c
  rf : SmoothPeriod ε L f
  rg : SmoothPeriod ε L g
  nc : ∀ y : Plane, y.1 ∈ Icc 0 ε → c y ≠ 0
  rel : Near f (-c * H.Q)
  normalY : ∀ {U : Field → Prop}, Accepts ε L P U →
    U w.y → U w.d → U w.u → U w.h → U (chartX w.y - c * dm w.d)
  normalD : ∀ {U : Field → Prop}, Accepts ε L P U →
    U w.y → U w.d → U w.u → U (chartX w.d - f * w.s)
  feed : Error (cut P A) (H.H*w.u)
  pressure : Error (cut P A) (dm w.h - H.b*w.h - g*w.s)

structure Controlled (w : Fields) (U : Field → Prop) : Prop where
  y : U w.y
  d : U w.d
  u : U w.u
  h : U w.h
  Xy : U (chartX w.y)
  Xd : U (chartX w.d)
  Xu : U (chartX w.u)
  Xh : U (chartX w.h)

namespace Sharp

variable {H : System ε L P A w} {c f g : Field} (S : Sharp H c f g)
    {U : Field → Prop}
include S

theorem mh (hu : Accepts ε L (cut P A) U) (hs : U w.s) :
    U (dm w.h - H.b*w.h) := by
  have hr := ((md.regular H.width H.h).sub (H.rb.mul H.h)).sub (S.rg.mul H.s.1)
  exact hu.toLinear.restore (hu.error hr S.pressure) (hu.mul S.rg hs)

theorem pressureX : Est (loss (loss (cut P A))) (chartX w.h) := by
  have he : Est (loss (cut P A)) (chartX (dm w.h-H.b*w.h)) := by
    have hu := allowsX H.width H.length (P := cut P A) Est.lose
    have hs : extend (Basic ε L (loss (cut P A))) chartX w.s :=
      ⟨⟨H.s.1,H.s.2.lose.cut A⟩,H.xs.1,H.xs.2.cut A⟩
    have hr := ((md.regular H.width H.h).sub (H.rb.mul H.h)).sub (S.rg.mul H.s.1)
    exact (hu.toLinear.restore (hu.error hr S.pressure) (hu.mul S.rg hs)).2.2
  apply Est.transport H.width H.length H.rb (xd.regular H.width H.h) H.shearH
  refine (he.add ((H.source.1.2.cut A).mul (xd.regular H.width H.rb)
    H.width H.length)).replace ?_
  filter_upwards [xd.sub H.width (md.regular H.width H.h) (H.rb.mul H.h),
    xd.mul H.width H.rb H.h,xd.comm md H.width H.h] with ψ h₂ h₃ h₄
  intro m
  simp only [Pi.add_apply,Pi.sub_apply,h₂ m,h₃ m,h₄ m]
  ring

theorem advance (hu : Accepts ε L (cut P A) U) (v : Controlled w U)
    (hs : extend U dm w.s) (hx : U (chartX w.s)) : Controlled w (extend U dm) := by
  have r := hu.toLinear
  have ht := hu.uncut
  have hX := ht.X H.width
  have hy : extend U chartX w.y := ⟨v.y,v.Xy⟩
  have hd : extend U chartX w.d := ⟨v.d,v.Xd⟩
  have hv : extend U chartX w.u := ⟨v.u,v.Xu⟩
  have hσ : extend U chartX w.s := ⟨hs.1,hx⟩
  have ty := H.mY hX hy hd hσ hv
  have tv := H.mU hX hy hd hσ hv
  have th := (hu.X H.width).toLinear.restore (S.mh (hu.X H.width) hσ)
    ((hu.X H.width).mul H.rb ⟨v.h,v.Xh⟩)
  have td := r.unscale H.width S.rc S.nc (md.regular H.width H.d.1)
    (r.solve v.Xy (S.normalY ht v.y v.d v.u v.h))
  have yd : extend U dm w.y := ⟨v.y,ty.1⟩
  have dd : extend U dm w.d := ⟨v.d,td⟩
  have ud : extend U dm w.u := ⟨v.u,tv.1⟩
  exact ⟨yd,dd,ud,⟨v.h,th.1⟩,⟨v.Xy,r.commute xd md H.width H.y.1 ty.2⟩,
    H.normalD (ht.M H.width) yd dd ud hs,
    ⟨v.Xu,r.commute xd md H.width H.u tv.2⟩,
    ⟨v.Xh,r.commute xd md H.width H.h th.2⟩⟩

end Sharp
end QS.FlatFixed
