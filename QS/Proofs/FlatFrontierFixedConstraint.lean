module

public import QS.Proofs.FlatFrontierFixedSharp
import Mathlib.Tactic.Ring

/-! The principal part of the fixed-frequency constraint. Commuting
M X² y = X² M y leaves X²σ + c² M²σ up to a controlled remainder. All
lower terms are obtained by linear closure, without listing the expanded
coefficients of the six-variable homogeneous matrix. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

noncomputable def constraint (c s : Field) :=
  chartX (chartX s) + c * (c * dm (dm s))

namespace Sharp

variable {ε L : ℝ} {w : Fields} {P : Budget} {A : Set ℝ}
    {H : System ε L P A w} {c f g : Field} (S : Sharp H c f g)
    {U : Field → Prop} (hu : Accepts ε L (cut P A) U)
include S hu

theorem principalY (v : Controlled w U) (hs : U w.s) :
    U (chartX (chartX w.y) - c*(f*dm w.s)) := by
  have ht := hu.uncut
  have r := hu.toLinear
  have h₁ := S.normalY (ht.X H.width) ⟨v.y,v.Xy⟩ ⟨v.d,v.Xd⟩ ⟨v.u,v.Xu⟩ ⟨v.h,v.Xh⟩
  have hmd := r.unscale H.width S.rc S.nc (md.regular H.width H.d.1) (r.solve v.Xy h₁.1)
  have hy := xd.regular H.width H.y.1
  have h₂ := r.pivotD xd H.width S.rc hy hmd h₁
  have h₃ := r.pivotComm xd md H.width S.rc H.d.1 h₂ (xd.regular H.width hy)
  have h₄ := S.normalD (ht.M H.width) ⟨v.y,H.mY ht v.y v.d hs v.u⟩ ⟨v.d,hmd⟩
    ⟨v.u,H.mU ht v.y v.d hs v.u⟩
  have h₅ := r.pivotD md H.width S.rf (xd.regular H.width H.d.1) hs h₄
  exact r.move S.rc h₃ h₅

theorem principalM (v : Controlled w (extend U dm)) (hs : extend U dm w.s) :
    U (chartX (chartX (dm w.y)) - (c*f)*dm (dm w.s)) := by
  have r := hu.toLinear
  have h₁ := S.principalY (hu.M H.width) v hs
  rw [← mul_assoc] at h₁
  have hy := xd.regular H.width (xd.regular H.width H.y.1)
  have h₂ := r.pivotD md H.width (S.rc.mul S.rf) hy hs.2 h₁
  have he := (xd.comm md H.width H.y.1).x.trans
    (xd.comm md H.width (xd.regular H.width H.y.1))
  have hr := xd.regular H.width (xd.regular H.width (md.regular H.width H.y.1))
  have hs' := md.regular H.width (md.regular H.width H.s.1)
  refine r.replace h₂ (hr.sub ((S.rc.mul S.rf).mul hs')) ?_
  filter_upwards [he] with ψ Hψ
  intro m
  rw [Pi.sub_apply,Pi.sub_apply,Hψ m]

theorem principalX (v : Controlled w U) (hs : extend U dm w.s) (hx : U (chartX w.s)) :
    U (chartX (chartX (dm w.y)) - H.Q * chartX (chartX w.s)) := by
  have r := hu.toLinear
  have h₁ := S.principalY hu v hs.1
  have hyy := r.restore h₁ (r.mul S.rc (r.mul S.rf hs.2))
  have hdd := H.normalD (hu.uncut.X H.width) ⟨v.y,v.Xy⟩ ⟨v.d,v.Xd⟩ ⟨v.u,v.Xu⟩ ⟨hs.1,hx⟩
  have hX := hu.X H.width
  have hXX := hX.X H.width
  have h₂ := H.tangY hXX.uncut ⟨⟨v.y,v.Xy⟩,v.Xy,hyy⟩ ⟨⟨v.d,v.Xd⟩,hdd⟩
  have h₃ := hXX.toLinear.restore h₂ (hXX.error (H.rH.mul H.u) S.feed)
  have h₄ := hX.toLinear.pivotD xd H.width H.rQ (md.regular H.width H.y.1) ⟨hs.1,hx⟩ h₃
  exact r.pivotD xd H.width H.rQ (xd.regular H.width (md.regular H.width H.y.1)) hx h₄

theorem constrain (v : Controlled w (extend U dm)) (hs : extend U dm w.s) (hx : U (chartX w.s)) :
    U (constraint c w.s) := by
  have h₁ := S.principalM hu v hs
  have h₂ := S.principalX hu ⟨v.y.1,v.d.1,v.u.1,v.h.1,v.Xy.1,v.Xd.1,v.Xu.1,v.Xh.1⟩ hs hx
  have hr : SmoothPeriod ε L (constraint c w.s) :=
    (xd.regular H.width (xd.regular H.width H.s.1)).add (S.rc.mul
      (S.rc.mul (md.regular H.width (md.regular H.width H.s.1))))
  apply hu.toLinear.unscale H.width H.rQ H.nQ hr
  refine hu.replace (hu.sub h₁ h₂) (H.rQ.mul hr) ?_
  filter_upwards [S.rel] with ψ he
  intro m
  simp only [constraint,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,he m,Pi.neg_apply]
  ring

end Sharp
end QS.FlatFixed
