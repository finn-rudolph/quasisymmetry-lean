module

public import QS.Lib.IndependentClockDimensionFirstOrder
public import QS.Lib.IndependentClockDimensionResidue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Extract the two differential rows and the constraint before
division by the normal scale. All remainders stay in the test subring. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Double

open Direction

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}

structure Raw (R : Subring K) (D : Derivation ℤ K K) (r t b a l X N I : K) : Prop where
  da : ∃ u ∈ R, 2*D a = 2*a*(2-3*a+t*b)+r*((a+1)*X+(3*t+b)*N)+r^2*u
  dl : ∃ u ∈ R, 2*D l = 2*(-6*a+2*t*b)*l+
    r*((-13*t*a-12*a*b+b-5*l)*X+(26-10*t^2-9*t*b-2*a^2-21*a-4*b^2)*N)+r^2*u
  eqn : ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, 4*quartic t a b l+
    r*(row t b 0 0 0 X N I+a*u+l*v)+r^2*w = 0

open Formula in
theorem raw {r : R} {y : ℕ → R} (h : Input r y)
    (ha : D (y 40).val = (y 44).val-3*(y 40).val^2+(y 12).val*(y 41).val*(y 40).val)
    (hb : D (y 41).val = (y 42).val+((y 12).val*(y 41).val-(y 40).val)*(y 41).val)
    (hs : D (y 42).val = (y 45).val+(-6*(y 40).val+2*(y 12).val*(y 41).val)*(y 42).val) :
    Raw R D r.val (y 12).val (y 41).val (y 40).val ((y 42).val+2*(y 41).val)
      (y 4).val ((y 1).val^2*(y 2).val) (y 35).val := by
  constructor
  · obtain ⟨_,u,_,hu⟩ := h.radial_val
    simp [l₀,l₁,t,a,b,x,n,value] at hu
    have hv := congrArg R.subtype hu
    simp only [map_add,map_sub,map_mul,map_ofNat,map_pow,map_one] at hv
    simp only [show ∀ z : R, R.subtype z = z.val from fun _ => rfl] at hv
    refine ⟨u,u.property,?_⟩
    rw [ha]
    linear_combination hv
  · obtain ⟨u,hu⟩ := h.angular_val
    simp [b₀,b₁,t,a,b,s,x,n,add,mul,value] at hu
    have hv := congrArg R.subtype hu
    simp only [map_add,map_sub,map_mul,map_ofNat,map_pow,map_neg] at hv
    simp only [show ∀ z : R, R.subtype z = z.val from fun _ => rfl] at hv
    have hd : D 2 = 0 := by simpa using D.map_natCast 2
    refine ⟨u,u.property,?_⟩
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hs,hb,hd]
    linear_combination hv
  obtain ⟨u,v,w,hw⟩ := h.residual
  refine ⟨u,u.property,v,v.property,w,w.property,?_⟩
  unfold quartic constant coeff linear row at hw ⊢
  have hv := congrArg R.subtype hw
  simp only [map_add,map_sub,map_mul,map_ofNat,map_pow,map_zero,map_neg] at hv
  exact hv

namespace Raw

variable {r t b A L C X E n i : K} (hr : r ≠ 0)
  (h : Raw R D r t b (r*A) (r*L) X (E*n) (E*i))
  (m : Inside R t b r A L C X E n i)

include h m

theorem radial :
    ∃ u ∈ R, 2*D (r*A) = r*(2*(2+t*b)*A+X+(3*t+b)*(E*n)+r*u) := by
  obtain ⟨v,hv,hv'⟩ := h.da
  refine ⟨-6*A^2+A*X+v,?_,by linear_combination hv'⟩
  obtain ⟨_,_,_,ha,_,_,hx,_,_,_⟩ := m
  repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem |
    apply ofNat_mem | apply pow_mem

theorem angular :
    ∃ u ∈ R, 2*D (r*L) = r*(4*t*b*L+b*X+(26-10*t^2-9*t*b-4*b^2)*(E*n)+r*u) := by
  obtain ⟨v,hv,hv'⟩ := h.dl
  refine ⟨-12*A*L+(-13*t*A-12*A*b-5*L)*X+(-2*r*A^2-21*A)*(E*n)+v,?_,
    by linear_combination hv'⟩
  obtain ⟨ht,hb,h₁,ha,hl,_,hx,he,hn,_⟩ := m
  repeat' first | assumption | apply R.add_mem | apply R.sub_mem | apply R.mul_mem |
    apply R.neg_mem | apply ofNat_mem | apply pow_mem

include hr in
theorem constraint (hc : angle t b = r*C) :
    ∃ u ∈ R, row t b A L C X (E*n) (E*i)+r*u = 0 := by
  obtain ⟨u,hu,v,hv,w,hw,h₁⟩ := h.eqn
  refine ⟨A^2*(-4*(r*A)+16*(r*A)^2+64*t^2+44*t*b)+28*A*t*L+4*L^2+
    (A*u+L*v)+w,?_,?_⟩
  · obtain ⟨ht,hb,h₂,ha,hl,_,_,_,_,_⟩ := m
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem |
      apply ofNat_mem | apply pow_mem
  apply mul_left_cancel₀ hr
  rw [Compact.split,hc] at h₁
  unfold row at h₁ ⊢
  linear_combination h₁

end Raw
end QS.IndependentClock.Pole.Double
