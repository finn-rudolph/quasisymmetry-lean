module

public import QS.Proofs.AlgFastBranchMScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The normalized signed coordinates for the two highest bands.
The third radial and angular jets are retained until the final
specializations. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open PressurePlace MTest

noncomputable section

section Forms

variable {A : Type} [CommRing A]

def six (x t a b H N R O : A) :=
  let K := -336*a*(a^2-b^2) + a^2*(-144*x^2-464*x+1200) - b^2*(-144*x^2+40*x+144)
  let L := a*(H*(72*x-672)+48*R-180*x^3-308*x^2+568*x+576) - b*(N*(72*x+48)+48*O)
  let P := 48*(H^2-N^2)+H*(-180*x^2-32*x+240)
  let Q := -180*x^3+196*x^2+120*x-384
  let U := 2256*a^2+a*(-1056*x-3648)-1680*b^2+1488*H-252*x^2-984*x+384
  let V := b*(336*(a^2-b^2)+a*(504*x-480)+384*H-36*x^2-1128*x-864)+
    N*(336*a-144*x-768)
  K+L+P+Q+t*V-t^2*(U+96*b*t)

def four (t a b y H : A) :=
  let L := a-b*t
  36*y*(1-t^2)-84*L^2+420*L*(1-t^2)-36*(1-t^2)*H+216*(b-a*t)*t+48-432*t^2

end Forms

variable {w : Polar} {u : Signed w}

namespace Regular

variable (f : u.Regular)

def H : u.horizon := f.δ u.a₀+u.rate₀*u.a₀+u.a₀^2+u.b₀^2
def N (u : Signed w) := u.s₀+2*u.a₀*u.b₀
def R : u.horizon :=
  f.δ f.H+(3*u.rate₀+u.b₀*u.t₀)*f.H+u.b₀*N u
def O : u.horizon :=
  f.δ (N u)+(3*u.rate₀+u.b₀*u.t₀)*N u+u.b₀*f.H

def remainder := six u.x₀ u.t₀ u.a₀ u.b₀ f.H (N u) f.R f.O +
    u.y₀ * four u.t₀ u.a₀ u.b₀ u.y₀ f.H

theorem L_val (u : Signed w) : w.L = u.rate₀.val := by
  change _ = w.a-u.b*u.t
  rw [u.rate]; rfl

theorem H_val : f.H.val = w.H := by
  change w.D w.a+(w.a-u.b*u.t)*w.a+w.a^2+u.b^2 = w.H
  rw [w.da u.hp,u.rate,Polar.L,Polar.H,Signed.b,mul_pow,show (-u.J)^2 = -1 by rw [← u.sign]; ring]
  ring

theorem N_val (u : Signed w) : (N u).val = -u.J*w.N := by
  change u.s+2*w.a*u.b = _
  rw [Signed.s,Signed.b,Polar.N]
  ring

theorem R_val : f.R.val = w.R₃ := by
  change w.D f.H.val+(3*(w.a-u.b*u.t)+u.b*u.t)*f.H.val+u.b*(N u).val = _
  rw [f.H_val,N_val,u.rate,Signed.b,Polar.R₃,Polar.L]
  linear_combination w.B*w.N*u.sign

theorem O_val : f.O.val = -u.J*w.O₃ := by
  change w.D (N u).val+(3*(w.a-u.b*u.t)+u.b*u.t)*(N u).val+u.b*f.H.val = _
  rw [f.H_val,N_val,u.rate,Signed.b,Polar.O₃,Polar.L,w.D.leibniz,J,map_neg,w.D.map_algebraMap,
    neg_zero,smul_zero,add_zero,smul_eq_mul]
  ring

private theorem six_convert {A : Type} [CommRing A] (j z v a b H N R O : A)
    (hj : j^2 = -1) :
    six z (j*v) a (-j*b) H (-j*N) R (-j*O) =
      -336*a*(a^2+b^2) + a^2*(-144*z^2-464*z+1200) + b^2*(-144*z^2+40*z+144)+
      (a*(H*(72*z-672)+48*R-180*z^3-308*z^2+568*z+576)+b*(N*(72*z+48)+48*O))+
      (48*(H^2+N^2)+H*(-180*z^2-32*z+240))+
      (-180*z^3+196*z^2+120*z-384)+
      v*(b*(336*(a^2+b^2)+a*(504*z-480)+384*H-36*z^2-1128*z-864)+N*(336*a-144*z-768))+
      v^2*(2256*a^2+a*(-1056*z-3648)+1680*b^2+1488*H-252*z^2-984*z+384+96*b*v) := by
  unfold six
  simp only [mul_pow,neg_sq,hj,neg_one_mul]
  ring_nf
  rw [hj]
  ring

theorem six_val (d : ℕ → ℂ) :
    (six u.x₀ u.t₀ u.a₀ u.b₀ f.H (N u) f.R f.O).val = Formula.val (w.params d) sixth := by
  simp only [six,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_sub,Subalgebra.coe_pow,
    Subalgebra.coe_neg,f.H_val,N_val,f.R_val,f.O_val]
  change six w.x u.t w.a u.b w.H (-u.J*w.N) w.R₃ (-u.J*w.O₃) = _
  rw [Signed.t,Signed.b,six_convert _ _ _ _ _ _ _ _ _ u.sign]
  simp only [sixth,sc,MTest.sq,Formula.val,Polar.params]
  push_cast
  ring

theorem four_val (d : ℕ → ℂ) :
    w.c^4 * Symbols.Form.value (w.input d) rem4 =
      (four u.t₀ u.a₀ u.b₀ u.y₀ f.H).val := by
  let z := Symbols.Form.value (w.input d)
  have he : w.c^4*z rem4 =
      36*(w.c^2*w.k^2)*(w.c*w.p)^2-84*(w.c^2*LaurentSeries.derivative ℂ w.p)^2+
      420*(w.c^2*LaurentSeries.derivative ℂ w.p)*(w.c^2*z High.normF)-
      36*(w.c^4*z High.secondF)+216*(w.c^2*LaurentSeries.derivative ℂ w.T)*(w.c*w.p)*w.v+
      (w.c*w.p)^2*(48*(w.c*w.p)^2+432*w.v^2) := by
    simp only [z,rem4,Symbols.Form.value,Symbols.Form.scale,Symbols.Form.sq,
      Polar.input,Tilt.initial,Tilt.input,Polar.v]
    push_cast
    ring
  unfold z at he
  rw [he,w.cp u.hp,w.coefficient u.hp,w.p1 u.hp,w.t1 u.hp,w.norm_scaled u.hp d,
    (w.second_scaled u.hp d).1,Polar.mag,Polar.coef]
  simp only [four,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_sub,Subalgebra.coe_pow,f.H_val]
  change _ = four u.t w.a u.b w.Y w.H
  rw [four,u.rate,Polar.L,Polar.M,Signed.t,Signed.b,mul_pow,u.sign]
  linear_combination 216*w.v*(w.B+w.a*w.v)*u.sign

end Regular

end

end QS.ParticularAlg.Fast.Branch.Signed
