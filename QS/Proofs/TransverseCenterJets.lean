module

public import QS.Proofs.TransverseCenterReduce
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scale the second and third polar jets without choosing a square
root of K. These formulas identify the corrected row with mValue
on the boundary. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open Projective

noncomputable section

namespace M

variable {F : Type} [Field F]

theorem scale (x p t a b f h r o c : F) :
    c^4*leading x p t a b f h r o =
      leading (c*x) (c*p) (c*t) (c*a) (c*b) (c^2*f) (c^2*h) (c^3*r) (c^3*o) := by
  unfold leading; ring

theorem signed {j : F} (hj : j^2 = -1) (x v a b f h r o : F) :
    QS.ParticularAlg.Fast.Branch.Signed.six x (j*v) a (-j*b) f (-j*h) r (-j*o) =
      leading x 1 v a b f h r o := by
  unfold QS.ParticularAlg.Fast.Branch.Signed.six leading
  simp only [mul_pow,neg_sq,hj,neg_one_mul]
  ring_nf
  rw [hj]
  ring

theorem fourth {j : F} (hj : j^2 = -1) (v a b y f h : F) :
    QS.ParticularAlg.Fast.Branch.Signed.four (j*v) a (-j*b) y f =
      36*y*(1-(j*v)^2) + 12*(4+35*(a-v*b)+36*v^2-3*(f-v*h)+18*v*(b+v*a)-
        7*(a-v*b)^2+35*(a-v*b)*v^2-3*v*(h+v*f)) := by
  unfold QS.ParticularAlg.Fast.Branch.Signed.four
  rw [mul_pow,hj,show -j*b*(j*v) = v*b by linear_combination -b*v*hj]
  linear_combination -216*v*(b+v*a)*hj

end M

namespace Signed

variable [CharZero LField] {z : Jet LField} (u : Signed z)

theorem ac (z : Jet LField) : a z = c z*Projective.radial z := by rw [av,c,div_eq_inv_mul]
theorem tc : u.t = u.i*(c z*z.T) := by rw [t,c,div_eq_inv_mul]
theorem bc : u.b = -u.i*(c z*angular z) := by
  change -u.i*(angular z/z.p) = _; rw [c,div_eq_inv_mul]
theorem sc : u.s = -u.i*(c z^2*second z) := by
  change -u.i*(second z/z.p^2) = _; rw [c,div_eq_inv_mul,inv_pow]
theorem xc (z : Jet LField) : x z = c z*z.X := by rw [x,c,div_eq_inv_mul]

theorem Hval (h : Path z) : (u.chart.H (u.D h)).val = c z^2*radial₂ z := by
  change δ z (a z)+u.L*a z+a z^2+u.b^2 = _
  rw [u.da h,sub_add_cancel,ac,u.bc,mul_pow (-u.i),show (-u.i)^2 = -1 by rw [← u.square]; ring]
  rw [radial₂,div_eq_inv_mul,← inv_pow,c]
  ring

theorem Nval : u.chart.N.val = -u.i*(c z^2*angular₂ z) := by
  change u.s+2*a z*u.b = _
  rw [u.sc,ac,u.bc,angular₂]; ring

theorem d2 (h : Path z) (v : LField) :
    δ z (c z^2*v) = c z^3*z.D v-2*u.L*(c z^2*v) := by
  rw [pow_two,(δ z).leibniz,(δ z).leibniz,smul_eq_mul,smul_eq_mul,
    u.dc h,act h v,div_eq_inv_mul,c]
  ring

theorem dH (h : Path z) : z.D (radial₂ z) =
    z.D (z.D (Projective.radial z)) + 2*Projective.radial z*z.D (Projective.radial z) -
      2*angular z*second z := by
  rw [radial₂,h.der.sub,h.der.add,h.der.sq,h.der.sq,second]

theorem dN (h : Path z) : z.D (angular₂ z) =
    z.D (second z)+2*z.D (Projective.radial z)*angular z+2*Projective.radial z*second z := by
  rw [angular₂,h.der.add,h.der.mul,h.der.mul,h.der.ofNat]
  unfold second; ring

theorem Rval (h : Path z) : (u.chart.R (u.D h)).val = c z^3*radial₃ z := by
  change δ z (u.chart.H (u.D h)).val+
    (3*u.L+u.b*u.t)*(u.chart.H (u.D h)).val+u.b*u.chart.N.val = _
  rw [u.Hval h,u.Nval,u.d2 h,dH h,L,ac]
  rw [u.bc]
  simp only [radial₃,radial₂,angular₂]
  ring_nf
  rw [u.square]
  ring

theorem Oval (h : Path z) : (u.chart.O (u.D h)).val = -u.i*(c z^3*angular₃ z) := by
  change δ z u.chart.N.val+(3*u.L+u.b*u.t)*u.chart.N.val+u.b*(u.chart.H (u.D h)).val = _
  rw [u.Hval h,u.Nval,(δ z).leibniz,map_neg,show δ z u.i = 0 from (δ z).map_algebraMap _,
    neg_zero,smul_zero,add_zero,smul_eq_mul,u.d2 h,dN h,L,ac,u.bc]
  simp only [angular₃,radial₂,angular₂]
  ring

theorem six_val (h : Path z) :
    (QS.ParticularAlg.Fast.Branch.Signed.six u.chart.x u.chart.t u.chart.a u.chart.b
      (u.chart.H (u.D h)) u.chart.N (u.chart.R (u.D h)) (u.chart.O (u.D h))).val =
        c z^4*M.six z := by
  change QS.ParticularAlg.Fast.Branch.Signed.six (x z) u.t (a z) u.b (u.chart.H (u.D h)).val
    u.chart.N.val (u.chart.R (u.D h)).val (u.chart.O (u.D h)).val = _
  rw [u.Hval h,u.Nval,u.Rval h,u.Oval h,u.tc,u.bc,ac,xc,M.signed u.square,M.six,M.scale,u.cp]

theorem four_val (h : Path z) :
    (QS.ParticularAlg.Fast.Branch.Signed.four u.chart.t u.chart.a u.chart.b u.chart.y
      (u.chart.H (u.D h))).val = 36*y z*(1-u.t^2)+c z^4*M.four z := by
  change QS.ParticularAlg.Fast.Branch.Signed.four u.t (a z) u.b (y z)
    (u.chart.H (u.D h)).val = _
  rw [u.Hval h,u.tc,u.bc,ac,M.fourth u.square _ _ _ _ _ (c z^2*angular₂ z)]
  congr 1
  have scale : c z^4*M.four z = 12*(4*(c z*z.p)^4+35*(c z*z.p)^2*(c z^2*z.D z.p)+
      36*(c z*z.p)^2*(c z*z.T)^2-3*(c z*z.p)*(c z^3*z.D (z.D z.p))+
      18*(c z*z.p)*(c z*z.T)*(c z^2*z.D z.T) - 7*(c z^2*z.D z.p)^2+
      35*(c z^2*z.D z.p)*(c z*z.T)^2-3*(c z*z.T)*(c z^3*z.D (z.D z.T))) := by
    unfold M.four; ring
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  rw [scale,hp₂,ht₂,hp,ht,show c z^2*(z.p*Projective.radial z-z.T*angular z) =
      (c z*z.p)*(c z*Projective.radial z)-(c z*z.T)*(c z*angular z) by ring,
    show c z^2*(z.p*angular z+z.T*Projective.radial z) =
      (c z*z.p)*(c z*angular z)+(c z*z.T)*(c z*Projective.radial z) by ring,
    show c z^3*(z.p*radial₂ z-z.T*angular₂ z) =
      (c z*z.p)*(c z^2*radial₂ z)-(c z*z.T)*(c z^2*angular₂ z) by ring,
    show c z^3*(z.p*angular₂ z+z.T*radial₂ z) =
      (c z*z.p)*(c z^2*angular₂ z)+(c z*z.T)*(c z^2*radial₂ z) by ring,u.cp]
  ring

end Signed
end
end QS.RankTransverse.V.Fast.Angle

namespace QS.RankTransverse.V.Fast.Angle

open Projective

noncomputable section

namespace M

theorem shift_signed {F : Type} [Field F] {j : F} (hj : j^2 = -1)
    (e x v a b f h : F) :
    shift e x 1 (-(j*v)^2) (a-(-j*b)*(j*v)) ((j*v)*(-j*b-a*(j*v))) (f-(j*v)*(-j*h)) =
    shift e x 1 (v^2) (a-v*b) (v*(b+v*a)) (f-v*h) := by
  rw [mul_pow,hj,show -j*b*(j*v) = v*b by linear_combination -b*v*hj,
      show (j*v)*(-j*h) = v*h by linear_combination -v*h*hj,
      show (j*v)*(-j*b-a*(j*v)) = v*(b+v*a) by linear_combination -v*(b+v*a)*hj]
  ring

end M

namespace Signed

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def data (r : ℝ) : u.R := algebraMap ℂ u.R (r:ℂ)

theorem data_val (r : ℝ) : (u.data r).val = algebraMap ℝ LField r :=
  (QS.PressurePlace.mapR _).symm

def offset (h : Path z) :=
  M.shift (u.data z.c.e) u.chart.x 1 (-(u.chart.t^2)) u.chart.rate
    (u.chart.t*(u.chart.b-u.chart.a*u.chart.t)) (u.chart.H (u.D h)-u.chart.t*u.chart.N)

theorem offset_val (h : Path z) : (u.offset h).val = c z^4*M.cross z := by
  change M.shift (u.data z.c.e).val (x z) 1 (-(u.t^2)) (a z-u.b*u.t)
    (u.t*(u.b-a z*u.t)) ((u.chart.H (u.D h)).val-u.t*u.chart.N.val) = _
  rw [u.data_val,u.Hval h,u.Nval,u.tc,u.bc,ac,xc,M.shift_signed u.square]
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,_⟩ := components₂ h.toFlow h.spin
  rw [M.cross,hp₂,hp,ht,show c z^4*M.shift (algebraMap ℝ LField z.c.e) z.X z.p (z.T^2)
      (z.p*Projective.radial z-z.T*angular z) (z.T*(z.p*angular z+z.T*Projective.radial z))
      (z.p*radial₂ z-z.T*angular₂ z) =
    M.shift (algebraMap ℝ LField z.c.e) (c z*z.X) (c z*z.p) ((c z*z.T)^2)
      ((c z*z.p)*(c z*Projective.radial z)-(c z*z.T)*(c z*angular z))
      (c z*z.T*(c z*z.p*(c z*angular z)+c z*z.T*(c z*Projective.radial z)))
      (c z*z.p*(c z^2*radial₂ z)-c z*z.T*(c z^2*angular₂ z)) by unfold M.shift; ring,u.cp]
  ring

end Signed
end
end QS.RankTransverse.V.Fast.Angle
