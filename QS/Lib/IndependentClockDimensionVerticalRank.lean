module

public import QS.Lib.IndependentClockDimensionVerticalMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differentiate the linear part of the quartic three times.
In products with a normal coefficient the derivatives of b and s
can be replaced by s+2b and 0 respectively. -/

@[expose] public section

namespace QS.IndependentClock.Vertical

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {b s x u v : R}

structure Linear (D : Derivation ℤ R R) (b s x u v : R) : Prop where
  dx : D x = 2*x
  du : D u = 3*u-b*v
  dv : D v = 3*v+b*u
  ds : 2*D s = (-12*b-7*s)*x+(-20*b-12*s)*u+4*b^2*v
  bx : D b*x = (s+2*b)*x
  bu : D b*u = (s+2*b)*u
  bv : D b*v = (s+2*b)*v
  sx : D s*x = 0
  su : D s*u = 0
  sv : D s*v = 0
  row : s^2+4+(-4-4*b^2-b*s)*x+(-1+b^2-b*s)*u+(11*b+7*s+b^3)*v = 0

namespace Linear

private theorem num (D : Derivation ℤ R R) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n) = 0 := D.map_natCast n

variable (p : Linear D b s x u v)
include p

theorem first : f b s*x+g b s*u+h b s*v = 0 := by
  have he := congrArg D p.row
  simp only [map_add,map_sub,map_neg,map_zero,Derivation.map_one_eq_zero,
    Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.reduceSub,pow_one,num D 4,num D 11,num D 7,p.dx,p.du,p.dv] at he
  unfold f g h
  linear_combination he-s*p.ds-(-8*b-s)*p.bx+b*p.sx-(2*b-s)*p.bu+b*p.su-
    (11+3*b^2)*p.bv-7*p.sv

theorem propagate {a c d a' c' d' : R}
    (he : a*x+c*u+d*v = 0)
    (ha : D a*x = a'*(s+2*b)*x) (hc : D c*u = c'*(s+2*b)*u)
    (hd : D d*v = d'*(s+2*b)*v) :
    (a'*(s+2*b)+2*a)*x+(c'*(s+2*b)+3*c+b*d)*u+(d'*(s+2*b)+3*d-b*c)*v = 0 := by
  have hh := congrArg D he
  simp only [map_add,map_zero,Derivation.leibniz,smul_eq_mul,p.dx,p.du,p.dv] at hh
  linear_combination hh-ha-hc-hd

theorem second : f₂ b s*x+g₂ b s*u+h₂ b s*v = 0 := by
  apply p.propagate p.first
  · unfold f df
    simp only [map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,num D 8,num D 24]
    linear_combination (-48*b-24*s)*p.bx+(-24*b-16*s)*p.sx
  · unfold g dg
    simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,
      num D 18,num D 16,num D 3,num D 13]
    linear_combination (4*b^3+36*b-16*s)*p.bu+(-16*b-26*s)*p.su
  unfold h dh
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    num D 32,num D 56,num D 8]
  linear_combination (56+16*s*b+24*b^2)*p.bv+(32+8*b^2)*p.sv

theorem third : f₃ b s*x+g₃ b s*u+h₃ b s*v = 0 := by
  apply p.propagate p.second
  · unfold f₂ df₂ f df
    simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,
      num D 2,num D 8,num D 24,num D 48]
    linear_combination (4*(-48*b-24*s)-48*(s+2*b))*p.bx+
      (-24*(s+2*b)+(-48*b-24*s)+2*(-24*b-16*s))*p.sx
  · unfold g₂ dg₂ g dg h dh
    simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,
      num D 2,num D 3,num D 4,num D 8,num D 13,num D 16,num D 18,num D 32,num D 36,num D 56]
    linear_combination
      (5*(4*b^3+36*b-16*s)+(12*b^2+36)*(s+2*b)+(32*s+56*b+8*s*b^2+8*b^3)+
        b*(56+16*s*b+24*b^2))*p.bu+
      (-16*(s+2*b)+(4*b^3+36*b-16*s)+3*(-16*b-26*s)+b*(32+8*b^2))*p.su
  unfold h₂ dh₂ h dh g dg
  simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    num D 2,num D 3,num D 8,num D 13,num D 16,num D 18,num D 24,num D 32,num D 56]
  linear_combination
    (5*(56+16*s*b+24*b^2)+(16*s+48*b)*(s+2*b)-(b^4+18*b^2-16*b*s-3-13*s^2)-
      b*(4*b^3+36*b-16*s))*p.bv+
    (16*b*(s+2*b)+(56+16*s*b+24*b^2)+3*(32+8*b^2)-b*(-16*b-26*s))*p.sv

theorem vanish (hu : IsUnit (minor b s)) : x = 0 ∧ u = 0 ∧ v = 0 :=
  invert hu p.first p.second p.third

end Linear
end QS.IndependentClock.Vertical
