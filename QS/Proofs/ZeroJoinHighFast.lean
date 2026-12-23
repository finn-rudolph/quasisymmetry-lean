module

public import QS.Proofs.ZeroJoinHighTransport
public import QS.Lib.AngularDetDefs
import Mathlib.Tactic.Ring

/-! Fast block of the high-frequency system. A single differentiated observation on d,u
and the vanishing of its next three scaled transports suffice. The only
determinant needed here is the binary Krylov quadratic form. -/

@[expose] public section

namespace QS.Meridian.High.Scale.Transport

variable {A : Type} [CommRing A] {a : Scale A} (p : a.Transport)

/-- Leading part of h times transport on a generator or a bounded combination. -/
structure Lead (z : List A) (x y : A) : Prop where
  b : a.B z x
  val : a.B z y
  eq : a.Low z (a.h*p.P x - y)

variable {p} {x y u v c : A} {z : List A}

theorem Lead.mul (e : p.Lead z x y) (hc : c ∈ a.C) :
    p.Lead z (c*x) (c*y) :=
  ⟨e.b.mul hc,e.val.mul hc,p.leading _ e.b hc e.eq⟩

theorem Lead.add (e : p.Lead z x y) (f : p.Lead z u v) :
    p.Lead z (x+u) (y+v) :=
  ⟨e.b.add f.b,e.val.add f.val,by
    rw [map_add,mul_add,add_sub_add_comm]; exact e.eq.add f.eq⟩

theorem Lead.step (e : p.Lead z x y) (h : p.Stable z) (hx : a.Low z x) :
    a.Low z y := by
  simpa only [sub_sub_cancel] using (h.step hx).sub e.eq

theorem Lead.stop (e : p.Lead z x y) (hy : a.Low z y) : a.B z (p.P x) :=
  Low.unscale (by simpa only [sub_add_cancel] using e.eq.add hy)

theorem Lead.stable (e : p.Lead z x y) : a.B z (a.h*p.P x) := by
  simpa only [sub_add_cancel] using e.eq.b.add e.val

theorem Lead.slow (hx : a.B z x) (h : a.B z (p.P x)) : p.Lead z x 0 :=
  ⟨hx,.zero,by simpa only [sub_zero] using h.low⟩

open AngularDet

/-- Solve a pair of homogeneous equations at leading order. -/
theorem pivot {b d : A} (hx : x ∈ a.C) (hy : y ∈ a.C)
    (hu : u ∈ a.C) (hv : v ∈ a.C) (hd : a.good (x*v-y*u))
    (h₁ : a.Low z (x*b+y*d)) (h₂ : a.Low z (u*b+v*d)) :
    a.Low z b ∧ a.Low z d := by
  constructor
  · apply Low.cancel hd
    rw [show (x*v-y*u)*b = v*(x*b+y*d)-y*(u*b+v*d) by ring]
    exact (h₁.mul hv).sub (h₂.mul hy)
  · apply Low.cancel hd
    rw [show (x*v-y*u)*d = x*(u*b+v*d)-u*(x*b+y*d) by ring]
    exact (h₂.mul hx).sub (h₁.mul hu)

/-- The transport of the differentiated observation first detects e and B y.
Its next two iterates and the binary determinant force both to be lower order.
The shift by one is enough because the slow observation is used separately. -/
theorem fast {β γ B J Y D U E S R : A} (h : p.Stable z)
    (hy : p.Lead z Y (β*D+γ*U)) (hd : p.Lead z D E) (hu : p.Lead z U (B*Y))
    (he : p.Lead z E (J*U+γ*B*D+S))
    (hs : a.B z S) (hps : a.B z (p.P S)) (hr : a.B z (p.P R))
    (hb₀ : a.good B) (hb : B ∈ a.C) (hβ : β ∈ a.C) (hγ : γ ∈ a.C) (hj : J ∈ a.C)
    (hx : x ∈ a.C) (hv : v ∈ a.C) (hq : a.good (krylovQuad β B J x v))
    (hc : a.Low z (x*D+v*U+R)) :
    a.B z (p.P Y) ∧ a.B z (p.P D) ∧ a.B z (p.P U) ∧ a.B z (p.P E) := by
  have h₁ : a.Low z (x*E+v*(B*Y)) := by
    have h₀ := (h.step hc).sub (((hd.mul hx).add (hu.mul hv)).eq.add hr.low)
    rwa [map_add,mul_add,add_sub_add_right_eq_sub,sub_sub_cancel] at h₀
  have h₂ := ((he.mul hx).add ((hy.mul hb).mul hv)).step h h₁
  have hg := a.C.mul_mem hγ hb
  have h₃ := (((((hu.mul hj).add (hd.mul hg)).add (Lead.slow hs hps)).mul hx).add
    ((((hd.mul hβ).add (hu.mul hγ)).mul hb).mul hv)).step h h₂
  have hl : a.Low z (v*B*β*E+x*J*(B*Y)) := by
    convert h₃.sub (h₁.mul hg) using 1
    ring
  have hdet : a.good (x*(x*J)-v*(v*B*β)) := by
    rw [show x*(x*J)-v*(v*B*β) = krylovQuad β B J x v by unfold krylovQuad; ring]
    exact hq
  obtain ⟨hE,hY⟩ := pivot hx hv (a.C.mul_mem (a.C.mul_mem hv hb) hβ)
    (a.C.mul_mem hx hj) hdet h₁ hl
  have hB := (hy.mul hb).step h hY
  have hye := he.step h hE
  exact ⟨hy.stop (Low.cancel hb₀ hB),hd.stop hE,hu.stop hY,he.stop hye⟩

end QS.Meridian.High.Scale.Transport
