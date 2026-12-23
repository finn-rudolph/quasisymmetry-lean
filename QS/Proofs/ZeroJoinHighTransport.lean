module

public import QS.Proofs.ZeroJoinHighSpan
import Mathlib.Tactic.Ring

/-! Passing from the scaled angular transport to ordinary transport.
All span arguments allow a multiplier with an arbitrary finite nonzero jet. -/

@[expose] public section

namespace QS.Meridian.High.Scale

variable {A : Type} [CommRing A] (a : Scale A)

/-- P is the transport equation on a mode, T its action on a coefficient. -/
structure Transport where
  T : A →+ A
  P : A →+ A
  prod : ∀ c x, P (c*x) = T c*x + c*P x
  tc : ∀ {c}, c ∈ a.C → T c ∈ a.C
  th : T a.h = 0
  tl : T a.l = 0

namespace Transport

variable {a} (p : a.Transport) {x y c : A} {z : List A}

def Stable (z : List A) : Prop := ∀ ⦃x⦄, a.B z x → a.B z (a.h*p.P x)
def Slow (z : List A) : Prop := ∀ ⦃x⦄, a.B z x → a.B z (p.P x)

theorem stable (hz : ∀ x ∈ z, a.B z (a.h*p.P x)) : p.Stable z := by
  intro x hx
  obtain ⟨c,hc,h⟩ := hx
  have aux : ∀ u, a.Span z u → a.B z (a.h*p.P u) := by
    intro u hu
    induction hu with
    | mem h => exact hz _ h
    | zero => rw [map_zero, mul_zero]; exact .zero
    | add _ _ h k => rw [map_add,mul_add]; exact h.add k
    | @mul b v hb hv h =>
      rw [p.prod,mul_add,mul_left_comm a.h b]
      exact ((hv.b.mul (p.tc hb)).mul a.hc).add (h.mul hb)
  have hb := aux _ h
  have hx : a.B z x := ⟨_,hc,h⟩
  rw [p.prod,mul_add,mul_left_comm a.h c] at hb
  apply B.cancel hc
  simpa only [add_sub_cancel_left] using hb.sub ((hx.mul (p.tc (a.coeff hc))).mul a.hc)

theorem slow (hz : ∀ x ∈ z, a.B z (p.P x)) : p.Slow z := by
  intro x hx
  obtain ⟨c,hc,h⟩ := hx
  have aux : ∀ u, a.Span z u → a.B z (p.P u) := by
    intro u hu
    induction hu with
    | mem h => exact hz _ h
    | zero => rw [map_zero]; exact .zero
    | add _ _ h k => rw [map_add]; exact h.add k
    | mul hb hv h => rw [p.prod]; exact (hv.b.mul (p.tc hb)).add (h.mul hb)
  have hb := aux _ h
  have hx : a.B z x := ⟨_,hc,h⟩
  rw [p.prod] at hb
  apply B.cancel hc
  simpa only [add_sub_cancel_left] using hb.sub (hx.mul (p.tc (a.coeff hc)))

theorem Stable.step {p : a.Transport} (h : p.Stable z) (hx : a.Low z x) :
    a.Low z (a.h*p.P x) := by
  have h' := h hx
  rw [p.prod,p.tl,zero_mul,zero_add,mul_left_comm] at h'
  exact h'

theorem Slow.step {p : a.Transport} (h : p.Slow z) (hx : a.Low z x) :
    a.Low z (p.P x) := by
  have h' := h hx
  rw [p.prod,p.tl,zero_mul,zero_add] at h'
  exact h'

theorem leading (x : A) (hx : a.B z x) (hc : c ∈ a.C)
    (he : a.Low z (a.h*p.P x - y)) :
    a.Low z (a.h*p.P (c*x) - c*y) := by
  rw [p.prod,mul_add,mul_left_comm a.h c,add_sub_assoc,← mul_sub]
  exact (hx.mul (p.tc hc)).low.add (he.mul hc)

end Transport

theorem Low.unscale {a : Scale A} {z : List A} {x : A} (hx : a.Low z (a.h*x)) :
    a.B z x := by
  unfold Low at hx
  rwa [← mul_assoc, mul_comm a.l, a.hl, one_mul] at hx

end QS.Meridian.High.Scale
