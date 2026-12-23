module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differential tests at the isolated spin point. We work over a
field of *moving* leading terms. An autonomous algebraic relation on
a ratio makes it stationary. Thus one elimination in each comparison
suffices, with no table of iterated Lie derivatives. -/

@[expose] public section

namespace QS.Spin

open Polynomial

noncomputable section

variable {R K : Type} [Field R] [CharZero R] [Field K] [CharZero K] [Algebra R K]
  {D : Derivation R K K} {x u a z p l m : K}

omit [CharZero K] in
private theorem fixed (D : Derivation R K K) (f : R[X]) (hf : f.eval 0 ≠ 0)
    {r : K} (hr : aeval r f = 0) : D r = 0 := by
  have t : IsAlgebraic R r := ⟨f,fun e => hf (by rw [e,eval_zero]),hr⟩
  have hs := PerfectField.separable_of_irreducible (minpoly.irreducible t.isIntegral)
  have he := D.map_aeval (minpoly R r) r
  rw [minpoly.aeval,map_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (hs.aeval_derivative_ne_zero (minpoly.aeval R r))

omit [CharZero R] [CharZero K] in
private theorem num (D : Derivation R K K) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n : K)) = 0 := D.map_natCast n

omit [CharZero R] [CharZero K] in
private theorem sq (D : Derivation R K K) (a : K) :
    D (a^2) = 2*a*D a := by rw [pow_two,D.leibniz,smul_eq_mul]; ring

/-- After division by X, the derivative of the angular constraint
is linear in U. Differentiate once more, then clear the linear
coefficient to obtain a nonzero polynomial in A. -/
private theorem freezeA
    (ha : 20*D a = 12*a^2+40*a*u-29*a+10*u-15)
    (hu : 40*D u = 320*a^2-136*a*u-130*a+160*u^2-100*u-105)
    (e : (1040*a+330)*u = 1456*a^2+1517*a+395) : D a = 0 := by
  have t := congrArg D e
  simp only [map_add, D.leibniz, sq, smul_eq_mul, num, mul_zero, add_zero] at t
  have r : 2*(1040*u-2912*a-1517)*(12*a^2+40*a*u-29*a+10*u-15) +
      (1040*a+330)*(320*a^2-136*a*u-130*a+160*u^2-100*u-105) = 0 := by
    linear_combination 40*t - 2*(1040*u-2912*a-1517)*ha - (1040*a+330)*hu
  apply fixed D (1421828096*X^5 + 1212214016*X^4 + 245871392*X^3 -
    12083812*X^2 + 1446500*X + 1714025) (by norm_num)
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
  linear_combination (1040*a+330)^2/200*r -
    (1297920*a^2*u - 169312*a^2 + 794560*a*u - 81912*a + 121440*u - 10631)*e

private theorem stationary
    (ha : 12*a^2+40*a*u-29*a+10*u-15 = 0)
    (hu : 320*a^2-136*a*u-130*a+160*u^2-100*u-105 = 0)
    (hz : (13*a+5)*(10+31*a-10*u) = 0) : False := by
  rcases mul_eq_zero.mp hz with e|e
  · have ea : a = -5/13 := by linear_combination e/13
    rw [ea] at ha hu
    have eu : u = -5/13 := by linear_combination -13/70*ha
    rw [eu] at hu
    norm_num at hu
  have eu : u = 1+31*a/10 := by linear_combination -e/10
  rw [eu] at ha hu
  have ea : a = 265/934 := by linear_combination (359*ha-34*hu)/934
  rw [ea] at ha
  norm_num at ha

private theorem normalizedX
    (ha : 20*D a = 12*a^2+40*a*u-29*a+10*u-15)
    (hu : 40*D u = 320*a^2-136*a*u-130*a+160*u^2-100*u-105)
    (hz : 5*D z = (10-10*u+31*a)*z)
    (hf : 10*z = -(5+13*a)) : False := by
  have g := congrArg D hf
  simp only [map_neg,map_add,D.leibniz,smul_eq_mul,num,mul_zero,add_zero,zero_add] at g
  have e : (1040*a+330)*u = 1456*a^2+1517*a+395 := by
    linear_combination 20*g - 40*hz - 13*ha - 4*(10-10*u+31*a)*hf
  have h₀ := freezeA ha hu e
  have h₁ : D z = 0 := by rw [h₀] at g; linear_combination g/10
  have hc : 1040*a+330 ≠ 0 := by
    intro he
    have t : a = -33/104 := by linear_combination he/1040
    rw [t] at e
    norm_num at e
  have t := congrArg D e
  simp only [map_add,D.leibniz,smul_eq_mul,sq,num,h₀,mul_zero,add_zero] at t
  have h₂ := (mul_eq_zero.mp t).resolve_left hc
  rw [h₀] at ha
  rw [h₁] at hz
  rw [h₂] at hu
  apply stationary (a := a) (u := u)
  · linear_combination -ha
  · linear_combination -hu
  · linear_combination 10*hz + (10+31*a-10*u)*hf

/-- First comparison. Here z is scaled like x². -/
theorem first_test (hx : D x = x^2-x*a+2*z)
    (hu : 16*D u = -42*x^2-40*x*u-52*x*a+64*u^2-112*u*a+128*a^2)
    (ha : 2*D a = x*u+x*a+4*u*a-6*a^2+3*z)
    (hz : D z = (2*x-2*u-a)*z) (e : 5*x^2+13*x*a+10*z = 0) :
    x = 0 ∧ z = 0 := by
  by_cases hn : x = 0
  · rw [hn] at e
    exact ⟨hn,by linear_combination e/10⟩
  have ht : 5*D x = -18*x*a := by linear_combination 5*hx + e
  exfalso
  apply normalizedX (D := x⁻¹ • D) (a := a/x) (u := u/x) (z := z/x^2)
  · rw [smul_apply,D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    field_simp
    linear_combination 10*x*ha - 4*a*ht + 3*x*e
  · rw [smul_apply,D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    field_simp
    linear_combination 5*x/2*hu - 8*u*ht
  · rw [smul_apply,D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,sq]
    field_simp
    linear_combination 5*x*hz - 2*z*ht
  field_simp
  linear_combination e

omit [CharZero R] [CharZero K] in
private theorem pow (D : Derivation R K K) (a : K) (n : ℕ) :
    D (a^n) = (n:K)*a^(n-1)*D a := by
  rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]

def fourth {S : Type} [CommRing S] (u a : S) :=
  480*u^4-1680*u^3*a+3548*u^2*a^2-3529*u*a^3+1688*a^4

omit [CharZero R] in
/-- When A vanishes, divide the derivation by U. The four constant
rates are 0, 2, −2 and 16 after replacing P by P + L/4. -/
private theorem zeroA (hl : D l = 0) (hp : 2*D p = 4*p+l) (hz : D z = -2*z)
    (hm : D m = 16*m) (hf : 5*l+13*p+10*z = 960*m) :
    l = 0 ∧ p = 0 ∧ z = 0 ∧ m = 0 := by
  have g : 13*(4*p+l)-40*z = 30720*m := by
    have e := congrArg D hf
    simp only [map_add,D.leibniz,smul_eq_mul,num,hl,hz,hm] at e
    linear_combination 2*e - 13*hp
  have h : 13*(4*p+l)+40*z = 245760*m := by
    have e := congrArg D g
    simp only [map_add,map_sub,D.leibniz,smul_eq_mul,num,hl,hz,hm] at e
    linear_combination e/2 - 13*hp
  have j : 13*(4*p+l)-40*z = 1966080*m := by
    have e := congrArg D h
    simp only [map_add,D.leibniz,smul_eq_mul,num,hl,hz,hm] at e
    linear_combination e/2 - 13*hp
  have m₀ : m = 0 := by linear_combination (g-j)/1935360
  rw [m₀] at g h hf
  have z₀ : z = 0 := by linear_combination (h-g)/80
  rw [z₀] at g hf
  have l₀ : l = 0 := by linear_combination (4*hf-g)/7
  exact ⟨l₀,by linear_combination (g-13*l₀)/52,z₀,m₀⟩

private def fifth {S : Type} [CommRing S] (t : S) :=
  1680*t^5-7920*t^4+21110*t^3-31330*t^2+27311*t-10434

/-- With A and M both nonzero, eliminate Z/(M A⁴) between the
constraint and its derivative. No division by 5 U/A − 7 is needed. -/
private theorem nonzeroM (hu : D u = 2*u^2-4*u+8) (hz : D z = (11-10*u)*z)
    (hf : (5*u-7)*z+fifth u = 0) : False := by
  have e := congrArg D hf
  simp only [fifth,map_add,map_sub,D.leibniz,pow,smul_eq_mul,num,hu,hz,map_zero] at e
  norm_num at e
  have hu₀ : D u = 0 := by
    apply fixed D (151200*X^7 - 1095600*X^6 + 4019780*X^5 - 9167250*X^4 +
      13647230*X^3 - 13180159*X^2 + 7472185*X - 1915474) (by norm_num)
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
    unfold fifth at hf
    linear_combination (5*u-7)*e - (5*(2*u^2-4*u+8)+(5*u-7)*(11-10*u))*hf
  rw [hu₀] at hu
  have hc : 5*u-7 ≠ 0 := by
    intro he
    have he' : u = 7/5 := by linear_combination he/5
    rw [he'] at hu
    norm_num at hu
  have t := congrArg D hf
  simp only [fifth,map_add,map_sub,D.leibniz,pow,smul_eq_mul,num,hu₀,map_zero,
    mul_zero,add_zero,sub_zero] at t
  have zn := (mul_eq_zero.mp t).resolve_left hc
  rw [hz] at zn
  rcases mul_eq_zero.mp zn with e|e
  · have he : u = 11/10 := by linear_combination -e/10
    rw [he] at hu
    norm_num at hu
  rw [e,mul_zero,zero_add] at hf
  unfold fifth at hf
  have he : u = 234/1131 := by
    linear_combination (hf + (840*u^3-2280*u^2+2635*u-1275)*hu)/1131
  rw [he] at hu
  norm_num at hu

/-- Divide by A and absorb A⁴ into M. -/
private theorem nonzeroA (hu : D u = 2*u^2-4*u+8)
    (hp : D p = (2*u-4)*p+2*z) (hz : D z = -(2*u+1)*z)
    (hm : D m = 4*(2*u-3)*m) (hf : 13*p+10*z = 2*m*fourth u 1) :
    p = 0 ∧ z = 0 ∧ m = 0 := by
  have e := congrArg D hf
  simp only [fourth,map_add,map_sub,D.leibniz,pow,smul_eq_mul,num,hu,hp,hz,hm,
    D.map_one_eq_zero] at e
  norm_num at e
  have g : (5*u-7)*z+fifth u*m = 0 := by
    unfold fifth
    unfold fourth at hf
    linear_combination ((2*u-4)*hf-e)/8
  by_cases hn : m = 0
  · rw [hn,mul_zero,add_zero] at g
    have zn : z = 0 := by
      rcases mul_eq_zero.mp g with e|e
      · have he : u = 7/5 := by linear_combination e/5
        rw [he,D.leibniz_div_const _ _ (num D 5),num D,smul_zero] at hu
        norm_num at hu
      exact e
    rw [zn,hn] at hf
    exact ⟨by linear_combination hf/13,zn,hn⟩
  exfalso
  apply nonzeroM hu (z := z/m)
  · rw [D.leibniz_div,hz,hm]
    simp only [smul_eq_mul]
    field_simp
    ring
  field_simp
  linear_combination g

/-- Second comparison, now with coordinates at a common scale for
x², xa, z and the fourth power of the first scale. The product l*a
vanishes since x vanished in the first system. -/
theorem second_test (hn : u ≠ 0 ∨ a ≠ 0)
    (hu : D u = 4*u^2-7*u*a+8*a^2) (ha : D a = 2*u*a-3*a^2)
    (hl : D l = -2*a*l) (hp : 2*D p = 2*(2*u-4*a)*p+4*a*z+u*l)
    (hz : D z = -(2*u+a)*z) (hm : D m = 0)
    (hc : l*a = 0) (hf : 5*l+13*p+10*z = 2*m*fourth u a) :
    l = 0 ∧ p = 0 ∧ z = 0 ∧ m = 0 := by
  by_cases ha₀ : a = 0
  · subst a
    have h := hn.resolve_right (by simp)
    obtain ⟨el,ep,ez,em⟩ := zeroA (D := u⁻¹ • D) (l := l) (p := p) (z := z) (m := m*u^4)
      (by rw [smul_apply,hl]; simp)
      (by rw [smul_apply,smul_eq_mul]; field_simp; linear_combination hp)
      (by rw [smul_apply,hz,smul_eq_mul]; field_simp; ring)
      (by rw [smul_apply,D.leibniz,pow,hu,hm]; simp only [smul_eq_mul]; norm_num; field_simp; ring)
      (by unfold fourth at hf; linear_combination hf)
    exact ⟨el,ep,ez,(mul_eq_zero.mp em).resolve_right (pow_ne_zero _ h)⟩
  have el := (mul_eq_zero.mp hc).resolve_right ha₀
  subst l
  obtain ⟨ep,ez,em⟩ := nonzeroA (D := a⁻¹ • D) (u := u/a) (p := p) (z := z) (m := m*a^4)
    (by rw [smul_apply,D.leibniz_div,hu,ha]; simp only [smul_eq_mul]; field_simp; ring)
    (by rw [smul_apply,smul_eq_mul]; field_simp; linear_combination hp/2)
    (by rw [smul_apply,hz,smul_eq_mul]; field_simp)
    (by rw [smul_apply,D.leibniz,pow,ha,hm]; simp only [smul_eq_mul]; norm_num; field_simp)
    (by unfold fourth at hf ⊢; field_simp; linear_combination hf)
  exact ⟨rfl,ep,ez,(mul_eq_zero.mp em).resolve_right (pow_ne_zero _ ha₀)⟩

omit [CharZero R] [CharZero K] in
/-- The pure fourth-degree defect in the second comparison.
Substitute the two differential pivots only after passing to
the first system and proving X = Z = 0 there. -/
theorem defect {b s : K} (hu : D u = 4*u^2-7*u*a+8*a^2)
    (ha : D a = 2*u*a-3*a^2) (hb : D u = -b) (hs : D b = s-a*b) :
    -20*a*b*u-4*s*u+4*b^2-12*a*s-2*D s = 2*fourth u a := by
  have eb : b = -(4*u^2-7*u*a+8*a^2) := by linear_combination hb-hu
  have es : s = D b+a*b := by linear_combination -hs
  rw [eb] at es
  simp only [map_neg,map_add,map_sub,D.leibniz,sq,smul_eq_mul,num,hu,ha] at es
  rw [es,eb]
  simp only [fourth,map_neg,map_add,map_sub,D.leibniz,sq,smul_eq_mul,num,hu,ha,map_zero]
  ring

end
end QS.Spin
