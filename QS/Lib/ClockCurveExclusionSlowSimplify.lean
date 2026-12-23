module

public import QS.Lib.ClockCurveExclusionSlowCubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Clear the remaining L denominators with the two small
identities J and N. -/

public section

namespace QS.ClockCurve.Low

variable {F : Type*} [Field F] [CharZero F]

private theorem reduced (K H n x p dp Y dY I pp d f E G G₁ G₂ : F)
    (he : x*p + H*n*Y = H*E) :
    grouped K H n x p dp Y dY I pp (5-d) (3/2) f E G G₁ G₂ =
    d*f-12*n^2*K+(2-4*d)*n*Y-6*E+2*K*dp-2*pp+
    4*(n*I)-8*H*(n*I)*G-2*(n*I)^2+4*H*E*I^2+
    (2*n^2+8*H^2*n^2-4*H*E-8*H*n*Y)*G+
    (-2*x-8*p)*G₁+4*G₂+4*H*n*(dp*Y-p*dY) := by
  unfold grouped
  linear_combination (4*I^2-4*G)*he

omit [CharZero F] in
private theorem high (n a Z L P X q T E G Gp Gpp r C U N J : F)
    (hn : n^2 = -9*a) (ha : a ≠ 0) (hl : L ≠ 0) (hz : Z^2 = q)
    (hN : N*L^2 = T*C - P*q*U) (hJ : J*L = 8*(a^2-T)*G + 4*a^2*N) :
    ((2*n^2+8*(a/L)^2*n^2-4*(a/L)*(-9*E)-8*(a/L)*n*(n*T/(a*L)))*(-9/a*G)+
    (-2*(n*(X*Z)/L)-8*(n*P*Z/L))*(-9/a*n*r*Z*Gp)+4*(81*r^2*Gpp)+
    4*(a/L)*n*((-9*a*C/L^2)*(n*T/(a*L))-(n*P*Z/L)*(-9*Z*U/L^2)))*L =
    81*(2*G*L+J-4*E*G-(2*X+8*P)*r*q*Gp+4*r^2*Gpp*L) := by
  field_simp
  ring_nf
  simp only [hn,hz]
  linear_combination -81*a*L^2*hJ - 324*a^3*hN

omit [CharZero F] in
private theorem basic (n a L T E G C pp d f I W : F)
    (hn : n^2 = -9*a) (ha : a ≠ 0) (hl : L ≠ 0) (hw : n*I = W) :
    (d*(n^2*(f/a))-12*n^2*(L/a)+(2-4*d)*n*(n*T/(a*L))-6*(-9*E)+
      2*(L/a)*(-9*a*C/L^2)-2*pp+
      4*(n*I)-8*(a/L)*(n*I)*(-9/a*G)-2*(n*I)^2+4*(a/L)*(-9*E)*I^2)*L =
    (-9)*(d*f-12*L)*L+(2-4*d)*(-9)*T-6*(-9)*E*L+2*(-9)*C-2*pp*L+
      4*W*L-8*(-9)*W*G+(-2*L+4*E)*W^2 := by
  subst W
  field_simp
  ring_nf
  simp only [hn]
  ring

theorem simplify (n a Z m v d t I : F)
    (hn : n^2 = -9*a) (ha : a ≠ 0) (hl : L m v t ≠ 0) (hz : Z^2 = q m t)
    (hw : n*I = W v d) (hA : a^2 = A m v) :
    grouped (L m v t/a) (L m v t/a)⁻¹ n (n*(X v t*Z)/L m v t) (n*P v t*Z/L m v t)
      (-9*a*C m v t/L m v t^2) (n*T m v t/(a*L m v t))
      (-9*Z*U m v t/L m v t^2) I (pp v d) (5-d) (3/2) (n^2*(f m v t/a))
      (-9*E m v t) (-9/a*G m v t) (-9/a*n*r*Z*Gp m v t) (81*r^2*Gpp m v t) *
      L m v t = cubic m v d t := by
  have hj := J_eq m v t
  rw [← hA] at hj
  have he :
      n*(X v t*Z)/L m v t*(n*P v t*Z/L m v t)+a/L m v t*n*(n*T m v t/(a*L m v t)) =
      a/L m v t*(-9*E m v t) := by
    field_simp
    ring_nf
    simp only [hn,hz]
    linear_combination 9*a*E_eq m v t
  rw [inv_div,reduced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he]
  have h := high n a Z (L m v t) (P v t) (X v t) (q m t) (T m v t) (E m v t) (G m v t)
    (Gp m v t) (Gpp m v t) r (C m v t) (U m v t) (N m v t) (J m v t)
    hn ha hl hz (N_eq m v t) hj
  have hb := basic n a (L m v t) (T m v t) (E m v t) (G m v t) (C m v t)
    (pp v d) d (f m v t) I (W v d) hn ha hl hw
  unfold cubic
  linear_combination hb + h

end QS.ClockCurve.Low
