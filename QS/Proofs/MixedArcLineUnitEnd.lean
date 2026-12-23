module

public import QS.Proofs.MixedArcLineUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The shear derivative would have order −4 while its right hand side has order at least −2. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux

namespace LineUnit

variable (p : LineUnit v I c w iw m f x y F B R)
include p

theorem shear :
    fa v.D c w m x y =
      x*v.D (v.D y)-y*v.D (v.D x)-2*x*v.D x*y+2*x^2*v.D y-w*x*y+w*v.D y/4-
        3*algebraMap ℝ K c.e*x/2 := by
  have he : fE w x y = x^2+y^2+w/4 := by simp only [fE,fG,map_inv₀,map_ofNat,div_eq_mul_inv]
  have h : v.D (fE w x y) = -(algebraMap ℝ K c.e*w*m)/2 := by
    have h0 := p.z.s.sys.arc.q
    simp only [fQ,map_mul,map_ofNat] at h0
    linear_combination h0/4
  simp only [he,v.hd.add,v.hd.sq,v.hd.div_ofNat,p.z.s.sys.arc.dw] at h
  simp only [fa,fS,he,fG,v.hd.add,v.hd.sub,v.hd.mul,v.hd.sq,v.hd.div_ofNat,
    p.z.s.sys.arc.dw,map_div₀,map_mul,map_ofNat]
  linear_combination 3*y*h


theorem dy : v.Small (v.D y) (-1) := by
  rw [p.z.s.dy,add_sub_right_comm]
  exact p.ratio.add ((p.hr.mul (p.z.unit.bound.pow 2)).small (by norm_num))

theorem phi : v.Bound (fφ c w iw m x y) (-2) := by
  have h := ((v.real (c.higher 2 2/2)).add
    ((((v.real (3*c.higher 1 3)).mul p.hm).mul (v.real (2:ℝ)⁻¹)).mono (by norm_num))).add
    (((v.real (3*c.higher 0 4)).mul (p.hm.pow 2)).mono (by norm_num))
  have h1 := ((p.z.hw.bound.mul h).mono (q := -2) (by norm_num)).add
    (((v.real (3*c.higher 0 4)).mul p.z.hiw.bound).mono (by norm_num))
  have h2 := (((((v.num 2).bound.mul p.z.hw.bound).mul p.hy.bound).mono (q := -2)
    (by norm_num)).add ((p.z.hw.bound.mul (v.real (2*c.I+c.P/2-1/2))).mono
    (by norm_num))).sub ((v.real (c.I^2)).mono (by norm_num))
  have h3 := ((p.z.unit.bound.pow 2).mono (q := -2) (by norm_num)).add
    ((p.hy.bound.pow 2).mono (by norm_num))
  exact h1.add ((((v.real c.e).mul (h2.add h3)).mul (v.real (4:ℝ)⁻¹)).mono (by norm_num))

theorem rem : v.Small (fa v.D c w m x y + y*v.D (v.D x)) (-3) := by
  have hd := p.step (p.z.s.field.deriv _ p.z.s.field.my) p.dy
  have hx := p.z.unit.bound
  have hy := p.hy.bound
  have hw := p.z.hw.bound
  have h1 := ((hx.mul hd.bound).small (q := -3) (by norm_num)).sub
    (((((v.num 2).bound.mul hx).mul p.dx).mul hy).small (by norm_num))
  have h2 := (h1.add ((((v.num 2).bound.mul (hx.pow 2)).mul p.dy.bound).small (by norm_num))).sub
    (((hw.mul hx).mul hy).small (by norm_num))
  have h3 := h2.add (((hw.mul p.dy.bound).div (v.num 4)).small (by norm_num))
  convert h3.sub (((((v.num 3).bound.mul (v.real c.e)).mul hx).div (v.num 2)).small
    (by norm_num)) using 1
  rw [p.shear]
  ring

theorem impossible : False := by
  have h := p.z.s.field
  have h1 := p.step (add_mem (h.mA c) (mul_mem h.my (h.deriv _ (h.deriv _ h.mx)))) p.rem
  rw [v.hd.add,v.hd.mul,p.z.s.sys.arc.da,show (-3:ℚ)-1 = -4 by norm_num] at h1
  have h2 := (h1.sub (p.phi.small (by norm_num))).sub
    ((p.dy.bound.mul p.jets.1.bound).small (by norm_num))
  have h3 : v.Small (y*v.D (v.D (v.D x))) (-4) := by
    convert h2 using 1
    ring
  exact (p.hy.mul p.jets.2).absurd (h3.mono (by norm_num))

end LineUnit

end
end QS.RankMixed.MixedArc
