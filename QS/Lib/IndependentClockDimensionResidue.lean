module

public import QS.Lib.IndependentClockDimensionEvaluation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Conversion of the four polynomial expansions into the compact
differential equations over the disk. -/

public section

namespace QS.IndependentClock.Pole.Formula

open ActiveClock.Polar ActiveClock.Packed Direction

variable {R : Type*} [CommRing R] {e : R} {y : ℕ → R}

private theorem eliminate {ic f F G cl cs a b L B U l₁ b₁ u₁ : R}
    (hi : ic*(12*f) = 1)
    (hL : ∃ P u, L = e*P ∧ 2*L = e*l₁+e^2*u)
    (hB : ∃ u, 2*B = e*b₁+e^2*u) (hU : ∃ u, 2*U = e*u₁+e^2*u)
    (hM : ∃ u, 0 = f*(48*F+2*cl*L+48*L^2+48*b*B+48*a*U)+
      e*(f*(12*G-cl*l₁-24*b*b₁-24*a*u₁+L*cs))+e^2*u) :
    ∃ w, 4*F+e*G+e^2*w = 0 := by
  obtain ⟨P,v,hP,hv⟩ := hL
  obtain ⟨w,hw⟩ := hB
  obtain ⟨s,hs⟩ := hU
  obtain ⟨u,hu⟩ := hM
  refine ⟨ic*(f*(cl*v+48*P^2+24*b*w+24*a*s+P*cs)+u),?_⟩
  rw [hP] at hu hv
  linear_combination -ic*hu-(4*F+e*G)*hi-ic*f*cl*hv-24*ic*f*b*hw-24*ic*f*a*hs

namespace Input

variable (h : Input e y)
include h

theorem residual :
    ∃ u v w, 4*Direction.quartic (y 12) (y 40) (y 41) (y 42+2*y 41)+
      e*(row (y 12) (y 41) 0 0 0 (y 4) ((y 1)^2*y 2) (y 35)+y 40*u+(y 42+2*y 41)*v)+
        e^2*w = 0 := by
  have h₀ := verified h.one m_top
  have h₁ := verified h.one m_next
  rw [Nat.cast_one,one_mul,top_val] at h₀
  rw [Nat.cast_one,one_mul,next_val] at h₁
  have hm := h.scalar
  unfold Expansion at hm
  change ∃ u, 0 = val y (layer M 6)+e*val y (layer M 5)+e^2*u at hm
  rw [h₀,h₁] at hm
  refine ⟨value y remA,value y remL,?_⟩
  rw [← main_val,← corr_val]
  exact eliminate h.unit_val h.radial_val h.angular_val h.deriv_val hm

theorem da {D : Derivation ℤ R R} (ha : D (y 40) = y 44-3*y 40^2+y 12*y 41*y 40) :
    ∃ u, 2*D (y 40) = 2*y 40*(2-3*y 40+y 12*y 41)+
      e*((y 40+1)*y 4+(3*y 12+y 41)*(y 1^2*y 2))+e^2*u := by
  obtain ⟨_,u,_,hu⟩ := h.radial_val
  simp [l₀,l₁,t,a,b,x,n,value] at hu
  exact ⟨u,by rw [ha]; linear_combination hu⟩

theorem dl {D : Derivation ℤ R R} (hb : D (y 41) = y 42+(y 12*y 41-y 40)*y 41)
    (hs : D (y 42) = y 45+(-6*y 40+2*y 12*y 41)*y 42) :
    ∃ u, 2*D (y 42+2*y 41) = 2*(-6*y 40+2*y 12*y 41)*(y 42+2*y 41)+
    e*((-13*y 12*y 40-12*y 40*y 41+y 41-5*(y 42+2*y 41))*y 4+
      (26-10*y 12^2-9*y 12*y 41-2*y 40^2-21*y 40-4*y 41^2)*(y 1^2*y 2))+e^2*u := by
  obtain ⟨u,hu⟩ := h.angular_val
  simp [b₀,b₁,t,a,b,s,x,n,add,mul,value] at hu
  have hd : D 2 = 0 := by simpa using D.map_natCast 2
  refine ⟨u,?_⟩
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hs,hb,hd]
  linear_combination hu

theorem compact {D : Derivation ℤ R R} (he : D e = (y 12*y 41-y 40)*e)
    (ht : D (y 12) = (1+y 12^2)*y 41)
    (ha : D (y 40) = y 44-3*y 40^2+y 12*y 41*y 40)
    (hb : D (y 41) = y 42+(y 12*y 41-y 40)*y 41)
    (hs : D (y 42) = y 45+(-6*y 40+2*y 12*y 41)*y 42)
    (hx : ∃ u, D (y 4) = 2*y 12*(y 1^2*y 2)+e*u)
    (hn : ∃ u, D (y 1^2*y 2) = -2*(y 1^2*y 2)+e*u)
    (hi : D (y 35) = 0) :
    Compact D e (y 12) (y 40) (y 41) (y 42+2*y 41) (y 4) (y 1^2*y 2) (y 35) :=
  ⟨he,ht,by rw [hb]; ring,h.da ha,h.dl hb hs,hx,hn,hi,h.residual⟩

end Input
end QS.IndependentClock.Pole.Formula
