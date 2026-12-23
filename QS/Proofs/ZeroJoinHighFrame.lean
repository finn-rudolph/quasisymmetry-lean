module

public import QS.Proofs.ZeroJoinHighLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The algebraic frame from the physical reference. P on normalized modes
is T plus the pitch times i n. The derivative X acts on the pitch as well. -/

@[expose] public section

namespace QS.Meridian.High

open Set

section
variable {R : Type} [CommRing R]

def advect (T : R →+ R) (l w : R) : R →+ R where
  toFun x := T x + w*(l^2*x)
  map_zero' := by simp
  map_add' := by intro x y; rw [map_add]; ring

theorem advect_apply (T : R →+ R) (l w x : R) : advect T l w x = T x + w*(l^2*x) := rfl

theorem advect_prod (T : R →+ R) (ht : ∀ c x, T (c*x) = T c*x+c*T x)
    (l w c x : R) : advect T l w (c*x) = T c*x + c*(advect T l w x) := by
  simp only [advect_apply,ht]
  ring

theorem advect_comm (a : Scale R) (T X : R →+ R) (κ m w : R)
    (ht : ∀ c x, T (c*x) = T c*x+c*T x) (hx : ∀ c x, X (c*x) = X c*x+c*X x)
    (hxt : ∀ x, X (T x) = T (X x)+κ*T x)
    (hw : X w = m+κ*w) (hxL : X a.l = 0) (hxH : X a.h = 0) (htH : T a.h = 0)
    (x : R) :
    X (a.h*advect T a.l w x) * (a.h*a.h) = a.h*advect T a.l w (a.h*(a.h*X x)) +
      a.h*(a.h*(κ*(a.h*advect T a.l w x))) + a.h*(m*x) := by
  have he : a.h * a.l = 1 := a.hl
  simp only [advect_apply,pow_two,hx,ht,map_add,hw,hxt,hxL,hxH,htH]
  have h : a.h^3*a.l^2 = a.h := by
    calc _ = a.h*(a.h*a.l)^2 := by ring
      _ = _ := by rw [he]; ring
  linear_combination m*x*h

end

noncomputable section
namespace Plane

variable {b : Plane} {g : Data b.Q} {w : b.Q}

theorem Pair.ids (h : b.Pair g (terms b.f)) : g.Identities b.T := by
  have hb := b.reg
  constructor
  · apply (h.c.mul h.ci).eq .one
    intro x hx
    simp only [terms,Pi.mul_apply,Pi.neg_apply,Pi.one_apply,neg_mul_neg,← mul_assoc]
    exact hb.ell_mul_b_rho hx
  · apply (h.c.T.add h.jd).eq .zero
    intro x hx
    change fderiv ℝ (-b.f.ℓ) x (b.f.T x) + b.f.ℓ x*b.f.q x = 0
    rw [fderiv_neg,neg_apply,hb.T_ell hx]
    ring
  · apply ((h.α.mul h.δ).sub h.δ.T).eq (h.c.mul h.H)
    intro x hx
    simp only [Pi.sub_apply,Pi.mul_apply,Tδ hb hx]
    simp only [terms,Pi.neg_apply,Pi.mul_apply,Pi.sub_apply]
    ring
  · apply h.pu.eq (h.A.mul h.bar)
    intro x _
    simp only [terms,Pi.mul_apply,η,pitch_eq]
    ring

theorem Pair.ta (h : b.Pair g (terms b.f)) : b.T g.A = 0 :=
  h.A.T.eq .zero (fun _ hx => b.reg.TA hx)

theorem Pair.XT (h : b.Pair g (terms b.f)) (u : b.Q) :
    b.X (b.T u) = b.T (b.X u) + g.κ*b.T u := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  apply (show b.Rep (b.X (b.T (b.proj v)))
    (b.atPoint (b.meter.D.d true (b.meter.D.d false v))) from ⟨_,rfl,fun _ _ _ => rfl⟩).unique
  have h₁ : b.Rep (b.T (b.X (b.proj v))) (b.atPoint (b.meter.D.d false (b.meter.D.d true v))) :=
    ⟨_,rfl,fun _ _ _ => rfl⟩
  have h₂ : b.Rep (b.T (b.proj v)) (b.atPoint (b.meter.D.d false v)) :=
    ⟨_,rfl,fun _ _ _ => rfl⟩
  refine (h₁.add (h.κ.rep.mul h₂)).congr ?_
  intro j x hx
  exact (by simpa only [terms,Pi.mul_apply,Complex.ofReal_mul] using (b.d_comm v j hx).symm)

theorem Pair.xw (h : b.Pair g (terms b.f)) (hw : b.Coeff w b.f.pitch) :
    b.X w = g.m+g.κ*w := by
  apply hw.X.eq (h.m.add (h.κ.mul hw))
  intro x _
  change along b.f.X b.f.pitch x = b.f.m x+b.f.ℓ x*b.f.k x*b.f.pitch x
  rw [Meridian.m,sub_add_cancel]
  rfl

def Pair.frame (h : b.Pair g (terms b.f)) (hw : b.Coeff w b.f.pitch)
    (t : b.meter.Parameter) : Frame t.scale g where
  T := b.T
  P := advect b.T t.scale.l w
  prod := advect_prod _ (b.meter.dq.prod false) _ _
  tc := Meter.closed t false
  th := Meter.dh t false
  tl := Meter.dl t false
  X := b.X
  Xprod := b.meter.dq.prod true
  xc := Meter.closed t true
  xh := Meter.dh t true
  comm := advect_comm t.scale _ _ _ _ _ (b.meter.dq.prod false) (b.meter.dq.prod true)
    h.XT (h.xw hw) (Meter.dl t true) (Meter.dh t true) (Meter.dh t false)
  id := h.ids
  b := h.bounded t

end Plane
end
end QS.Meridian.High
