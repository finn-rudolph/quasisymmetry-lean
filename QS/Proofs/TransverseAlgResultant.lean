module

public import QS.Proofs.TransverseInvConic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Eliminate the signed rotation by one differentiation of the C comparison. Here a = 4G/K and u
= -j (d-3) K X²/(4p) in the residue field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

variable {E : F → F} {a b c d u : F}

theorem quartic (h : IsRealDeriv E) (ha : E a = 0) (hb : E b = 0) (hc : E c = 0)
    (hd : E d = 0)
    (e : 128*u^4 + a*u^3 + b*u^2 + c*u + d = 0) : E u = 0 := by
  by_contra n
  have m₁ := congrArg E e
  simp only [h.add,h.mul,h.cube,h.sq,show E (u^4) = 4*u^3*E u by
    have q := h.pow u 3; norm_num at q; exact q,h.ofNat,ha,hb,hc,hd,h.zero] at m₁
  have e₁ : 512*u^3 + 3*a*u^2 + 2*b*u + c = 0 := by
    apply mul_right_cancel₀ n
    linear_combination m₁
  have m₂ := congrArg E e₁
  simp only [h.add,h.mul,h.cube,h.sq,h.ofNat,ha,hb,hc,h.zero] at m₂
  have e₂ : 1536*u^2 + 6*a*u + 2*b = 0 := by
    apply mul_right_cancel₀ n
    linear_combination m₂
  have m₃ := congrArg E e₂
  simp only [h.add,h.mul,h.sq,h.ofNat,ha,hb,h.zero] at m₃
  have e₃ : 3072*u + 6*a = 0 := by
    apply mul_right_cancel₀ n
    linear_combination m₃
  have m₄ := congrArg E e₃
  simp only [h.add,h.mul,h.ofNat,ha,h.zero] at m₄
  apply n
  linear_combination m₄/3072

def test (a d u : F) :=
  (2*d-1)*(d+u)*(4*d+2*u-1)+2*a*u*(a+1-4*d-2*u)

def second (a d u : F) :=
  (2*d+4*u+1)*a^2 + (-4*d^2+8*d*u+2*d+8*u^2)*a
    -12*d^3-20*d^2*u+8*d^2-8*d*u^2+12*d*u-d+4*u^2-u

def last (d u : F) :=
  128*u^4 + (544*d-48)*u^3 + (800*d^2-80*d-16)*u^2 +
  (448*d^3+16*d^2-48*d+4)*u + (64*d^4+32*d^3-12*d^2-4*d+1)

/-- Sylvester determinant for two quadratics having a common root. -/
theorem res {A B C D P Q : F} (h : A*a^2+B*a+C = 0) (g : D*a^2+P*a+Q = 0) :
    (A*Q-C*D)^2-(A*P-B*D)*(B*Q-C*P) = 0 := by
  have f : A*Q-C*D = -(A*P-B*D)*a := by linear_combination A*g-D*h
  have s : B*Q-C*P = (A*P-B*D)*a^2 := by linear_combination B*g-P*h
  rw [f,s]
  ring

set_option maxHeartbeats 900000 in -- factor the determinant as a polynomial identity
theorem eliminate (f : test a d u = 0) (g : second a d u = 0) :
    (d+u)^2*(2*d-1)^2*last d u = 0 := by
  have p : 2*u*a^2 + (2*u*(1-4*d-2*u))*a + (2*d-1)*(d+u)*(4*d+2*u-1) = 0 := by
    unfold test at f
    linear_combination f
  have q : (2*d+4*u+1)*a^2 + (-4*d^2+8*d*u+2*d+8*u^2)*a +
      (-12*d^3-20*d^2*u+8*d^2-8*d*u^2+12*d*u-d+4*u^2-u) = 0 := by
    unfold second at g
    linear_combination g
  unfold last
  linear_combination res p q

theorem slope (h : IsRealDeriv E) (ha : E a = -2*(a+1)) (na : E a ≠ 0)
    (za : a ≠ 0) (hd : E d = 0) (hu : a * E u = 4*u*(a+d+u))
    (f : test a d u = 0) : u = 0 := by
  by_contra n
  have nu : E u ≠ 0 := by
    intro e
    rw [e,mul_zero] at hu
    have k := (mul_eq_zero.mp hu.symm).resolve_left (mul_ne_zero (by norm_num) n)
    have t := congrArg E k
    rw [h.add,h.add,hd,e,h.zero,add_zero,add_zero] at t
    exact na t
  have ndu : d+u ≠ 0 := by
    intro e
    have t := congrArg E e
    rw [h.add,hd,zero_add,h.zero] at t
    exact nu t
  have nd : 2*d-1 ≠ 0 := by
    intro e
    have t : a+1-4*d-2*u = 0 := by
      unfold test at f
      rw [e,zero_mul,zero_mul,zero_add] at f
      exact (mul_eq_zero.mp f).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero za) n)
    have r : a = 1+2*u := by linear_combination t + 2*e
    have v : E u = 6*u := by
      apply mul_left_cancel₀ za
      linear_combination hu - 2*u*r + 2*u*e
    have eq := congrArg E r
    simp only [h.add,h.one,h.mul,h.ofNat,ha,v] at eq
    have l : 4*u+1 = 0 := by linear_combination -eq/4 - r/2
    have s := congrArg E l
    simp only [h.add,h.one,h.mul,h.ofNat,h.zero] at s
    exact nu (by linear_combination s/4)
  have g : second a d u = 0 := by
    have w := congrArg E f
    simp only [test,h.mul,h.add,h.sub,h.zero,h.one,h.ofNat,ha,hd] at w
    apply mul_left_cancel₀ (show -4*u ≠ 0 from mul_ne_zero (by norm_num) n)
    unfold second
    linear_combination a*w -
      ((2*d-1)*(6*d+4*u-1)+2*a*(a+1-4*d-4*u))*hu
  have l := (mul_eq_zero.mp (eliminate f g)).resolve_left
    (mul_ne_zero (pow_ne_zero _ ndu) (pow_ne_zero _ nd))
  unfold last at l
  refine nu (quartic h ?_ ?_ ?_ ?_ l)
  all_goals
    simp only [h.add,h.sub,h.mul,h.sq,h.cube,show E (d^4) = 4*d^3*E d by
      have q := h.pow d 3; norm_num at q; exact q,h.ofNat,h.one,hd]
    ring

end Joint

end

end QS.RankTransverse.V
