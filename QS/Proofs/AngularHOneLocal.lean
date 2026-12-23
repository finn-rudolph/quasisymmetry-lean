module

public import QS.Proofs.AngularHOneCompare
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reductions to the tilt curve common to both signed charts. -/

@[expose] public section

namespace QS.AngularHOne.Frame

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : Frame A) (D : Derivation ℂ A A) (r : Profile)

theorem move {R : A}
    (hx : D p.x = (p.x-p.L)*p.x-2*p.z r*p.t-p.c*p.c*R) :
    p.proj (D p.x) = p.proj ((p.x-p.L)*p.x-2*p.z r) := by
  have hc : p.proj (p.z r*(p.t-1)) = 0 := by
    apply p.kill
    · exact p.small.mul_mem_left _ (p.small.mul_mem_left _ p.small_c)
    rw [map_sub,map_one,p.red_t,sub_self]
  rw [hx,map_sub,map_mul _ (p.c*p.c),p.cc,zero_mul,sub_zero]
  simp only [map_sub,map_mul,map_one,map_ofNat] at hc ⊢
  linear_combination -2*hc

theorem velocity (hx : p.proj (D p.x) = p.proj ((p.x-p.L)*p.x-2*p.z r)) :
    p.reduce (D p.x) = (p.reduce p.x + 2)*p.reduce p.x := by
  rw [p.forget hx]
  simp only [z,map_sub,map_mul,map_ofNat,p.red_c,p.red_L]
  ring

theorem pressureRate {W R : A}
    (h : D W = (4-2*p.a-4*p.L-p.x)*W-p.c*p.c*R) :
    p.proj (D W) = p.proj ((4-2*p.a-4*p.L-p.x)*W) := by
  rw [h,map_sub,map_mul _ (p.c*p.c),p.cc,zero_mul,sub_zero]

end
end QS.AngularHOne.Frame
