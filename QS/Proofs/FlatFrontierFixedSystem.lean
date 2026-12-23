module

public import QS.Proofs.FlatFrontierFixedCalculus
import Mathlib.Tactic.Ring

/-! Linear estimates on a meridian. The rows are stated by their action
on classes stable under multiplication by smooth coefficients. This allows
using the same row for the function and its first two meridional derivatives. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar

def cut (P : Budget) (A : Set ℝ) : Budget := fun ψ K => P ψ K ∧ ψ ∈ A

variable {P R : Budget} {A : Set ℝ} {a f g : Field} {ε L : ℝ}

theorem Est.cut (h : Est P f) (A : Set ℝ) : Est (cut P A) f :=
  h.mono (Eventually.of_forall fun _ _ hK => ⟨_,le_rfl,hK.1⟩)

theorem Est.glue (h : Est (FlatFixed.cut P A) f) (h' : Est (FlatFixed.cut P Aᶜ) f) : Est P f := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,h'] with ψ h₁ h₂
  intro K hK m
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ‖f (ψ,m)‖ ≤ a*K) :
      ‖f (ψ,m)‖ ≤ (a+b)*K := h.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hb.le) (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) ha))
  by_cases hm : ψ ∈ A
  · exact aux hC hD (h₁ K ⟨hK,hm⟩ m)
  · rw [add_comm]
    exact aux hD hC (h₂ K ⟨hK,hm⟩ m)

theorem allows (hε : 0 < ε) (hL : 0 < L)
    (hr : ∀ {f}, Est P f → Est R f) : Accepts ε L P (Basic ε L R) :=
  ⟨basic hε hL R,fun hf he => ⟨hf,hr he.val⟩⟩

theorem allowsM (hε : 0 < ε) (hL : 0 < L)
    (hr : ∀ {f}, Est P f → Est R f) : Accepts ε L P (extend (Basic ε L R) dm) :=
  (allows hε hL hr).M hε

theorem allowsMM (hε : 0 < ε) (hL : 0 < L)
    (hr : ∀ {f}, Est P f → Est R f) : Accepts ε L P (extend (extend (Basic ε L R) dm) dm) :=
  (allowsM hε hL hr).M hε

theorem allowsX (hε : 0 < ε) (hL : 0 < L)
    (hr : ∀ {f}, Est P f → Est R f) : Accepts ε L P (extend (Basic ε L R) chartX) :=
  (allows hε hL hr).X hε

/-- Fixed frequency fields. Here `p` denotes the amplitude Pe and `s` is the
pulled-back sigma. The source h is also pulled back. -/
structure Fields where
  y : Field
  d : Field
  e : Field
  p : Field
  s : Field
  u : Field
  h : Field

/-- The linear information needed from the strain rows and the pressure transport
equation. The first equation for y singles out two terms, the sigma pivot
and the multiple of H, for the mixed derivative. -/
structure System (ε L : ℝ) (P : Budget) (A : Set ℝ) (w : Fields) where
  width : 0 < ε
  length : 0 < L
  y : Basic ε L P w.y
  d : Basic ε L P w.d
  e : Basic ε L P w.e
  p : Basic ε L P w.p
  s : Basic ε L P w.s
  u : SmoothPeriod ε L w.u
  h : SmoothPeriod ε L w.h
  a : Field
  b : Field
  Q : Field
  H : Field
  ra : SmoothPeriod ε L a
  rb : SmoothPeriod ε L b
  rQ : SmoothPeriod ε L Q
  rH : SmoothPeriod ε L H
  nQ : ∀ z : Plane, z.1 ∈ Icc 0 ε → Q z ≠ 0
  shearU : CircuitShear L a
  shearH : CircuitShear L b
  pressure : Est P (dm w.h - b*w.h)
  tangU : ∀ {U : Field → Prop}, Accepts ε L P U →
    U w.y → U w.d → U w.s → U (dm w.u - a*w.u)
  tangY : ∀ {U : Field → Prop}, Accepts ε L P U →
    U w.y → U w.d → U (dm w.y - Q*w.s - H*w.u)
  normalY : ∀ {U : Field → Prop}, Accepts ε L P U →
    U w.y → U w.d → U w.e → U w.u → U w.h → U (chartX w.y)
  normalD : ∀ {U : Field → Prop}, Accepts ε L P U →
    U w.y → U w.d → U w.u → U w.s → U (chartX w.d)
  chainD : ∀ {U : Field → Prop}, Linear ε L U → U w.d → (U (dm w.d) ↔ U w.e)
  chainE : ∀ {U : Field → Prop}, Linear ε L U → U w.e → (U (dm w.e) ↔ U w.p)
  active : Est (cut P A) (chartX (H*w.u))
  inactive : Est (cut P Aᶜ) (chartX w.s)

namespace System

variable {w : Fields} (h : System ε L P A w)
include h

theorem mU {U : Field → Prop} (hu : Accepts ε L P U)
    (hy : U w.y) (hd : U w.d) (hs : U w.s) (hv : U w.u) : U (dm w.u) := by
  simpa only [sub_add_cancel] using hu.add (h.tangU hu hy hd hs) (hu.mul h.ra hv)

theorem mY {U : Field → Prop} (hu : Accepts ε L P U)
    (hy : U w.y) (hd : U w.d) (hs : U w.s) (hv : U w.u) : U (dm w.y) := by
  simpa only [sub_add_cancel] using
    hu.add (hu.add (h.tangY hu hy hd) (hu.mul h.rH hv)) (hu.mul h.rQ hs)

theorem v : Basic ε L (loss P) w.u :=
  ⟨h.u,Est.transport h.width h.length h.ra h.u h.shearU
    (h.tangU (allows h.width h.length id) h.y h.d h.s).2⟩

theorem source : extend (Basic ε L (loss P)) dm w.h := by
  have hu := basic h.width h.length (loss P)
  have hh : Basic ε L (loss P) w.h :=
    ⟨h.h, Est.transport h.width h.length h.rb h.h h.shearH h.pressure⟩
  have h₀ : Basic ε L (loss P) (dm w.h - h.b*w.h) :=
    ⟨(md.regular h.width h.h).sub (h.rb.mul h.h), h.pressure.lose⟩
  exact ⟨hh,by simpa only [sub_add_cancel] using hu.add h₀ (hu.mul h.rb hh)⟩

theorem first :
    extend (Basic ε L (loss P)) dm w.y ∧ extend (Basic ε L (loss P)) dm w.d ∧
    extend (Basic ε L (loss P)) dm w.e ∧ extend (Basic ε L (loss P)) dm w.u := by
  have hu := allows h.width h.length (P := P) Est.lose
  have l {f} (hf : Basic ε L P f) : Basic ε L (loss P) f := ⟨hf.1,hf.2.lose⟩
  exact ⟨⟨l h.y,h.mY hu (l h.y) (l h.d) (l h.s) h.v⟩,
    ⟨l h.d,(h.chainD hu.toLinear (l h.d)).mpr (l h.e)⟩,
    ⟨l h.e,(h.chainE hu.toLinear (l h.e)).mpr (l h.p)⟩,
    h.v,h.mU hu (l h.y) (l h.d) (l h.s) h.v⟩

theorem xy : extend (Basic ε L (loss P)) dm (chartX w.y) := by
  obtain ⟨hy,hd,he,hv⟩ := h.first
  exact h.normalY (allowsM h.width h.length Est.lose) hy hd he hv h.source

theorem xd' : Basic ε L (loss P) (chartX w.d) := by
  obtain ⟨hy,hd,-,hv⟩ := h.first
  exact h.normalD (allows h.width h.length Est.lose) hy.1 hd.1 hv.1 ⟨h.s.1,h.s.2.lose⟩

theorem xs_active : Est (cut (loss P) A) (chartX w.s) := by
  let R := cut (loss P) A
  have hu := allowsX h.width h.length (P := P) (R := R) (fun hf => hf.lose.cut A)
  have act {f} (hf : Basic ε L (loss P) f) : Basic ε L R f := ⟨hf.1,hf.2.cut A⟩
  obtain ⟨hy,hd,-,-⟩ := h.first
  have h₁ := h.tangY hu ⟨act hy.1, act h.xy.1⟩ ⟨act hd.1,act h.xd'⟩
  have h₂ : extend (Basic ε L R) chartX (h.H*w.u) :=
    ⟨act ((basic h.width h.length (loss P)).mul h.rH h.v),
      xd.regular h.width (h.rH.mul h.u),h.active.lose⟩
  have h₃ : extend (Basic ε L R) chartX (dm w.y) :=
    ⟨act hy.2,(basic h.width h.length R).replace (act h.xy.2)
      (xd.regular h.width hy.2.1) (xd.comm md h.width h.y.1)⟩
  have h₄ : extend (Basic ε L R) chartX (h.Q*w.s) := by
    simpa only [sub_add_cancel,sub_sub_cancel] using hu.sub h₃ (hu.add h₁ h₂)
  have hr := hu.mul (h.rQ.inv h.nQ) h₄
  have hx := hu.replace hr h.s.1 (by
    filter_upwards [Ioc_mem_nhdsGT h.width] with ψ hψ
    intro m
    simp only [Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_left₀
      (h.nQ (ψ,m) ⟨hψ.1.le,hψ.2⟩)])
  exact hx.2.2

theorem xs : Basic ε L (loss P) (chartX w.s) :=
  ⟨xd.regular h.width h.s.1, h.xs_active.glue h.inactive.lose⟩

/-- Another circuit inverse after differentiating the u equation. Its two
powers of loss fit the differentiated constraint when b²ψ ≥ 1. -/
theorem xu : Est (loss (loss P)) (chartX w.u) := by
  have hu := allowsX h.width h.length (P := P) Est.lose
  obtain ⟨hy,hd,-,-⟩ := h.first
  have h₁ := (h.tangU hu ⟨hy.1,h.xy.1⟩ ⟨hd.1,h.xd'⟩ ⟨⟨h.s.1,h.s.2.lose⟩,h.xs⟩).2.2
  apply Est.transport h.width h.length h.ra (xd.regular h.width h.u) h.shearU
  refine (h₁.add (h.v.2.mul (xd.regular h.width h.ra) h.width h.length)).replace ?_
  filter_upwards [xd.sub h.width (md.regular h.width h.u) (h.ra.mul h.u),
    xd.mul h.width h.ra h.u, xd.comm md h.width h.u] with ψ h₂ h₃ h₄
  intro m
  simp only [Pi.add_apply,Pi.sub_apply,h₂ m,h₃ m,h₄ m]
  ring

/-- With two angular derivatives of sigma in hand the remaining transverse
estimates follow by differentiating Xd twice in the meridional direction. -/
theorem finish (h₁ : Est (loss P) (dm w.s)) (h₂ : Est (loss P) (dm (dm w.s))) :
    Est (loss P) (chartX w.e) ∧ Est (loss P) (chartX w.p) := by
  let B := Basic ε L (loss P)
  let M := extend B dm
  have hb : Linear ε L B := basic h.width h.length _
  have hu : Accepts ε L P M := allowsM h.width h.length Est.lose
  have hm := hu.toLinear
  have hx := hm.extend xd h.width
  have hx' := hb.extend xd h.width
  have hs : extend M dm w.s :=
    ⟨⟨⟨h.s.1,h.s.2.lose⟩,md.regular h.width h.s.1,h₁⟩,
      ⟨md.regular h.width h.s.1,h₁⟩,md.regular h.width (md.regular h.width h.s.1),h₂⟩
  obtain ⟨hy,hd,he,hv⟩ := h.first
  have hd' := (h.chainD hm hd).mpr he
  have hxd : extend M dm (chartX w.d) :=
    h.normalD (allowsMM h.width h.length Est.lose)
      ⟨hy,h.mY hu hy hd hs.1 hv⟩ ⟨hd,hd'⟩ ⟨hv,h.mU hu hy hd hs.1 hv⟩ hs
  have hxe : extend M chartX w.e :=
    (h.chainD hx ⟨hd,hxd.1⟩).mp ⟨hd',hm.replace hxd.2
      (xd.regular h.width (hm.reg hd')) (xd.comm md h.width h.d.1)⟩
  have hxp : extend B chartX w.p :=
    (h.chainE hx' ⟨he.1,hxe.2.1⟩).mp ⟨he.2,hb.replace hxe.2.2
      (xd.regular h.width he.2.1) (xd.comm md h.width h.e.1)⟩
  exact ⟨hxe.2.1.2,hxp.2.2⟩

end System
end QS.FlatFixed
