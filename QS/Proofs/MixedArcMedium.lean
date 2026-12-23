module

public import QS.Proofs.MixedArcGeneric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Bounded x at w infinity. Normalize y² and the angular shear. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


structure Medium (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) : Prop where
  s : Generic v I c w iw m f x y F
  hx : v.Bound x 0
  hy : v.Bound y (-1/2)

namespace Medium

variable (q : Medium v I c w iw m f x y F)
include q

theorem dm : v.Small (v.D m-1) 0 := by
  rw [q.s.sys.arc.dm,add_sub_cancel_left]
  exact (((v.num 2).bound.mul q.hy).mul q.s.hiw.bound).small (by norm_num)

def p (q : Medium v I c w iw m f x y F) : Germ K where
  v := v
  F := F
  D := v.D
  hd := v.hd
  closed := q.s.field.deriv
  preserve := fun ma ha => (q.s.shift q.hx (by
    simpa using q.dm.bound.add v.one.bound) ma ha).mono (by linarith)

theorem rx : q.p.Reg x := ⟨q.s.field.mx,q.hx⟩
theorem rm : q.p.Reg m := ⟨q.s.field.mm,q.s.hm.bound⟩
theorem ry : q.p.Term (-1/2) y := ⟨q.s.field.my,q.hy⟩
theorem ru : q.p.Reg (iw*y^2) :=
  ⟨mul_mem q.s.miw (pow_mem q.s.field.my _),
    (q.s.hiw.bound.mul (q.hy.pow 2)).mono (by norm_num)⟩
theorem ri : q.p.Van iw := ⟨q.s.miw,q.s.hiw.bound.small (by norm_num)⟩

theorem du : v.Small (v.D (iw*y^2)-(-(x+algebraMap ℝ K c.e*m)/2-2*x*(iw*y^2))) 0 := by
  have hi : v.D iw = -2*x*iw := by
    rw [eq_inv_of_mul_eq_one_right q.s.sys.arc.inv,v.hd.inv q.s.sys.hw,q.s.sys.arc.dw]
    have := q.s.sys.hw
    field_simp
  have hn := norm_deriv v.hd q.s.sys.arc
  rw [v.hd.add,v.hd.sq,v.hd.sq] at hn
  have hh := ((((v.num 2).bound.neg.mul q.s.hiw.bound).mul q.hx).mul
    q.rx.deriv.bd).small (q := 0) (by norm_num)
  convert hh using 1
  rw [v.hd.mul,hi,v.hd.sq]
  simp only [p]
  linear_combination iw*hn - (x+algebraMap ℝ K c.e*m)/2*q.s.sys.arc.inv

theorem shear :
    fa v.D c w m x y =
      x*v.D (v.D y)-y*v.D (v.D x)-2*x*v.D x*y+2*x^2*v.D y-w*x*y+w*v.D y/4-
        3*algebraMap ℝ K c.e*x/2 := by
  have he : fE w x y = x^2+y^2+w/4 := by simp only [fE,fG,map_inv₀,map_ofNat,div_eq_mul_inv]
  have h : v.D (fE w x y) = -(algebraMap ℝ K c.e*w*m)/2 := by
    have h0 := q.s.sys.arc.q
    simp only [fQ,map_mul,map_ofNat] at h0
    linear_combination h0/4
  simp only [he,v.hd.add,v.hd.sq,v.hd.div_ofNat,q.s.sys.arc.dw] at h
  simp only [fa,fS,he,fG,v.hd.add,v.hd.sub,v.hd.mul,v.hd.sq,v.hd.div_ofNat,
    q.s.sys.arc.dw,map_div₀,map_mul,map_ofNat]
  linear_combination 3*y*h

end Medium

end
end QS.RankMixed.MixedArc
